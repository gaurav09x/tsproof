# tsproof for VS Code

Shows `tsproof` results as you work:

- A line above each function with a contract says whether it is proved.
- Failed proofs appear as problems, with the values that break them.

It checks a file when you open it and each time you save. It uses the copy of tsproof installed in your project, so run `npm install --save-dev tsproof` first.

The extension is not on the Marketplace yet. To try it:

```sh
cd editors/vscode
npx @vscode/vsce package
code --install-extension tsproof-0.2.0.vsix
```

If checking doesn't start, set `tsproof.nodePath` to the full path of Node.js 22.18 or later, and look at the **tsproof** output panel.
