import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type Scalar, type Sort, Unsupported } from "./values.ts";

export interface Fn {
  id: number;
  name: string;
  node: ts.FunctionDeclaration | ts.ArrowFunction | ts.FunctionExpression;
  file: ts.SourceFile;
  symbol: ts.Symbol;
  params: { name: string; symbol: ts.Symbol; sort: Sort }[];
  ret: Sort;
  requires: ts.Expression[];
  ensures: ts.ArrowFunction[];
  decreases?: ts.Expression;
  total: boolean;
  spec: boolean;
  trusted: boolean;
  body: ts.Statement[];
  /** From tsproof/std, which was proved when this package was built. Its contract is used, not re-proved. */
  library: boolean;
  /** Set when the signature or contract header is outside the subset. */
  error?: Unsupported;
}

export interface Project {
  program: ts.Program;
  checker: ts.TypeChecker;
  files: ts.SourceFile[];
  fns: Map<ts.Symbol, Fn>;
  tsErrors: ts.Diagnostic[];
  /** Contract calls that no verified function owns. Reported, so they cannot be silently skipped. */
  stray: ts.CallExpression[];
  unchecked: string[];
}

const HEADER = new Set(["requires", "ensures", "decreases", "total", "spec", "trusted"]);

export const collectFiles = (inputs: string[]): string[] => {
  const out: string[] = [];
  const visit = (p: string, explicit: boolean): void => {
    const stat = fs.statSync(p);
    if (stat.isDirectory()) {
      for (const e of fs.readdirSync(p).sort()) {
        if (e !== "node_modules" && !e.startsWith(".")) visit(path.join(p, e), false);
      }
    } else if (/\.(ts|tsx|mts|cts)$/.test(p) && !/\.d\.[mc]?ts$/.test(p)) out.push(path.resolve(p));
    else if (explicit) throw new Error(`${p}: only TypeScript files can be verified`);
  };
  for (const i of inputs) visit(i, true);
  return [...new Set(out.map((f) => fs.realpathSync(f)))];
};

export const compilerOptions = (from: string): ts.CompilerOptions => {
  const cfg = ts.findConfigFile(from, ts.sys.fileExists);
  let options: ts.CompilerOptions = {
    target: ts.ScriptTarget.ES2022,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
  };
  if (cfg) {
    const read = ts.readConfigFile(cfg, ts.sys.readFile);
    if (read.error) throw new Error(ts.flattenDiagnosticMessageText(read.error.messageText, "\n"));
    options = ts.parseJsonConfigFileContent(read.config, ts.sys, path.dirname(cfg)).options;
  }
  // The proofs rely on strict types, whatever the project config says.
  return {
    ...options, strict: true, strictNullChecks: true, noImplicitAny: true, noImplicitReturns: true,
    noEmit: true, skipLibCheck: true, allowImportingTsExtensions: true, rewriteRelativeImportExtensions: false,
    composite: false, incremental: false, declaration: false, declarationMap: false, emitDeclarationOnly: false,
    // Style rules. Fall-through in particular is modelled exactly, so it needs no ban.
    noFallthroughCasesInSwitch: false, noUnusedLocals: false, noUnusedParameters: false, rootDir: undefined, tsBuildInfoFile: undefined,
  };
};

const PACKAGE = path.join(import.meta.dirname, "..");
const STD = path.join(PACKAGE, "std") + path.sep;
const inStd = (file: string): boolean => path.resolve(file).startsWith(STD);

const contractFiles = new Map<string, boolean>();
const isContractFile = (file: string): boolean => {
  let known = contractFiles.get(file);
  if (known === undefined) {
    known = false;
    if (/^contracts\.(d\.)?ts$/.test(path.basename(file))) {
      const pkg = path.join(path.dirname(file), "..", "package.json");
      known = fs.existsSync(pkg) && JSON.parse(fs.readFileSync(pkg, "utf8")).name === "tsproof";
    }
    contractFiles.set(file, known);
  }
  return known;
};

export const resolveSymbol = (checker: ts.TypeChecker, node: ts.Node): ts.Symbol | undefined => {
  const s = checker.getSymbolAtLocation(node);
  return s && s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s;
};

/** Name of the tsproof contract function this node calls, decided by symbol and not by spelling. */
export const contractName = (checker: ts.TypeChecker, node: ts.Node): string | undefined => {
  if (!ts.isCallExpression(node)) return undefined;
  const callee = ts.isPropertyAccessExpression(node.expression) ? node.expression.name : node.expression;
  if (!ts.isIdentifier(callee)) return undefined;
  const s = resolveSymbol(checker, callee);
  const d = s?.declarations?.[0];
  return s && d && (ts.isVariableDeclaration(d) || ts.isFunctionDeclaration(d)) && isContractFile(d.getSourceFile().fileName) ? s.name : undefined;
};

export const sortOf = (checker: ts.TypeChecker, t: ts.TypeNode, depth = 0): Sort => {
  const bad = (why: string): never => {
    throw new Unsupported(t, `type '${t.getText()}' ${why}`);
  };
  if (depth > 8) bad("is recursive or too deeply nested");
  if (ts.isParenthesizedTypeNode(t)) return sortOf(checker, t.type, depth);
  switch (t.kind) {
    case ts.SyntaxKind.NumberKeyword: return { k: "number" };
    case ts.SyntaxKind.BooleanKeyword: return { k: "bool" };
    case ts.SyntaxKind.VoidKeyword: return { k: "void" };
  }
  const array = (e: ts.TypeNode): Sort => {
    const s = sortOf(checker, e, depth + 1);
    if (s.k !== "int" && s.k !== "number" && s.k !== "bool") bad("is not supported: arrays may hold int, number or boolean");
    return { k: "array", elem: s.k as Scalar };
  };
  if (ts.isArrayTypeNode(t)) return array(t.elementType);
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return sortOf(checker, t.type, depth + 1);
  const record = (name: string, members: ts.NodeArray<ts.TypeElement>): Sort => {
    const fields: [string, Sort][] = [];
    for (const m of members) {
      if (!ts.isPropertySignature(m) || !m.type || m.questionToken || !ts.isIdentifier(m.name)) {
        throw new Unsupported(m, `member '${m.getText()}' is not supported: use required, plainly named data fields`);
      }
      fields.push([m.name.text, sortOf(checker, m.type, depth + 1)]);
    }
    return { k: "record", name, fields: Object.fromEntries(fields) };
  };

  if (ts.isTypeLiteralNode(t)) return record("{…}", t.members);
  if (ts.isTypeReferenceNode(t)) {
    const sym = resolveSymbol(checker, t.typeName);
    const decl = sym?.declarations?.[0];
    if (!sym || !decl) return bad("cannot be resolved");
    const lib = /[\\/]lib\.[^\\/]*\.d\.ts$/.test(decl.getSourceFile().fileName);
    const arg = t.typeArguments?.[0];
    if (lib && arg && (sym.name === "Array" || sym.name === "ReadonlyArray")) return array(arg);
    if (lib && arg && sym.name === "Readonly") return sortOf(checker, arg, depth + 1);
    if (t.typeArguments) return bad("is generic, which is not supported");
    if (ts.isTypeAliasDeclaration(decl)) {
      if (sym.name === "int" && isContractFile(decl.getSourceFile().fileName)) return { k: "int" };
      const s = sortOf(checker, decl.type, depth + 1);
      return s.k === "record" ? { ...s, name: sym.name } : s;
    }
    if (ts.isInterfaceDeclaration(decl)) {
      if (decl.heritageClauses || sym.declarations!.length > 1) return bad("uses extends or declaration merging, which is not supported");
      return record(sym.name, decl.members);
    }
  }
  return bad("is not supported");
};

/** Where sources are read from, when that is not the working tree. */
export interface Sources { roots: string[]; read(file: string): string | undefined | null }

export const loadProject = (paths: string[], sources?: Sources): Project => {
  const roots = sources?.roots ?? collectFiles(paths);
  if (roots.length === 0) throw new Error("no TypeScript files found");
  const options = compilerOptions(path.dirname(roots[0]!));
  const host = ts.createCompilerHost(options, true);
  if (sources) {
    // `null` means the file does not exist there; `undefined` defers to the disk.
    const { readFile, fileExists } = host;
    host.readFile = (f) => { const t = sources.read(f); return t === undefined ? readFile(f) : t ?? undefined; };
    host.fileExists = (f) => { const t = sources.read(f); return t === undefined ? fileExists(f) : t !== null; };
    host.getSourceFile = (f, target) => { const t = host.readFile(f); return t === undefined ? undefined : ts.createSourceFile(f, t, target, true); };
  }
  // Users' compilers see plain declarations for tsproof/std. The verifier needs the contracts, so it reads the source.
  const cache = ts.createModuleResolutionCache(process.cwd(), (f) => f, options);
  host.resolveModuleNameLiterals = (names, from, redirect, opts, file) => names.map((n) => {
    const std = /^tsproof\/std(?:\/(int|array|sorted))?$/.exec(n.text);
    if (std) return { resolvedModule: { resolvedFileName: `${STD}${std[1] ?? "index"}.ts`, extension: ts.Extension.Ts, isExternalLibraryImport: false } };
    return ts.resolveModuleName(n.text, from, opts, host, cache, redirect, ts.getModeForUsageLocation(file, n, opts));
  });
  const program = ts.createProgram(roots, options, host);
  const checkingStd = roots.some(inStd);
  const isLibrary = (f: ts.SourceFile): boolean => !checkingStd && inStd(f.fileName);
  const checker = program.getTypeChecker();
  // Imported files are included: their contracts are used, so they must be proved too.
  const readable = program.getSourceFiles().filter(
    (f) => !f.isDeclarationFile && (inStd(f.fileName) || !program.isSourceFileFromExternalLibrary(f)) && !isContractFile(f.fileName),
  );
  const files = readable.filter((f) => !isLibrary(f));
  const tsErrors = ts.getPreEmitDiagnostics(program).filter((d) => d.category === ts.DiagnosticCategory.Error);
  const fns = new Map<ts.Symbol, Fn>();
  const stray: ts.CallExpression[] = [];
  const unchecked: string[] = [];
  let id = 0;

  for (const file of readable) {
    const owned = new Set<ts.Node>();
    const add = (node: Fn["node"], name: ts.Identifier): void => {
      const statements = node.body && ts.isBlock(node.body) ? node.body.statements : [];
      const headers: { name: string; call: ts.CallExpression }[] = [];
      for (const st of statements) {
        const c = ts.isExpressionStatement(st) ? contractName(checker, st.expression) : undefined;
        if (!c || !HEADER.has(c)) break;
        headers.push({ name: c, call: (st as ts.ExpressionStatement).expression as ts.CallExpression });
      }
      if (headers.length === 0) { if (!isLibrary(file)) unchecked.push(name.text); return; }
      owned.add(node);
      const symbol = checker.getSymbolAtLocation(name)!;
      const has = (n: string): boolean => headers.some((h) => h.name === n);
      const fn: Fn = {
        id: id++, name: name.text, node, file, symbol, params: [], ret: { k: "void" }, requires: [], ensures: [],
        total: has("total"), spec: has("spec"), trusted: has("trusted"), library: isLibrary(file), body: statements.slice(headers.length),
      };
      fns.set(symbol, fn);
      try {
        if (node.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) || node.asteriskToken) {
          throw new Unsupported(name, "async functions and generators are not supported");
        }
        if (node.typeParameters) throw new Unsupported(name, "generic functions are not supported");
        for (const p of node.parameters) {
          if (!ts.isIdentifier(p.name) || p.questionToken || p.initializer || p.dotDotDotToken || !p.type) {
            throw new Unsupported(p, "parameters must be plain, typed and required");
          }
          fn.params.push({ name: p.name.text, symbol: checker.getSymbolAtLocation(p.name)!, sort: sortOf(checker, p.type) });
        }
        if (!node.type) throw new Unsupported(name, "a verified function needs an explicit return type");
        fn.ret = sortOf(checker, node.type);
        for (const { name: h, call } of headers) {
          const arg = call.arguments[0];
          if (h === "requires") fn.requires.push(arg!);
          if (h === "decreases") {
            if (fn.decreases) throw new Unsupported(call, "only one decreases clause is allowed");
            fn.decreases = arg!;
          }
          if (h === "ensures") {
            if (!arg || !ts.isArrowFunction(arg) || ts.isBlock(arg.body) || arg.parameters.length > 1) {
              throw new Unsupported(call, "write ensures((result) => condition)");
            }
            fn.ensures.push(arg);
          }
        }
        if (fn.spec && (fn.trusted || fn.requires.length || fn.ensures.length)) {
          throw new Unsupported(name, "a spec function takes only spec() and decreases(...)");
        }
      } catch (e) {
        if (!(e instanceof Unsupported)) throw e;
        fn.error = e;
      }
    };

    for (const s of file.statements) {
      if (ts.isFunctionDeclaration(s) && s.name && s.body) add(s, s.name);
      else if (ts.isVariableStatement(s) && s.declarationList.flags & ts.NodeFlags.Const) {
        for (const d of s.declarationList.declarations) {
          const init = d.initializer;
          if (init && ts.isIdentifier(d.name) && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) add(init, d.name);
        }
      }
    }
    const scan = (n: ts.Node): void => {
      if (owned.has(n)) return;
      if (contractName(checker, n)) stray.push(n as ts.CallExpression);
      else ts.forEachChild(n, scan);
    };
    scan(file);
  }
  return { program, checker, files, fns, tsErrors, stray, unchecked };
};
