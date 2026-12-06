-- The language server, for `vim.lsp.enable("nagelfluh")`. What it pushes and answers beyond the
-- protocol is drawn by `plugin/nagelfluh.lua`.
return {
  cmd = { "nf-lsp" },
  filetypes = { "nagelfluh" },
  root_markers = { ".git" },
}
