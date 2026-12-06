-- Values in the buffer: what a file provides, below its `provide`, and what the expression
-- under the cursor is, below where it ends. The server pushes the first as `nagelfluh/provided`
-- and answers the second as `nagelfluh/preview`; both are rows of highlighted pieces.

local provided = vim.api.nvim_create_namespace("nagelfluh.provided")
local under_cursor = vim.api.nvim_create_namespace("nagelfluh.cursor")

-- Draws `answer` ({ line, rows }) as virtual lines in `namespace`, or clears them when there
-- is no answer.
local function draw(buffer, namespace, answer)
  vim.api.nvim_buf_clear_namespace(buffer, namespace, 0, -1)
  if answer == nil or answer == vim.NIL or answer.line == nil or answer.line == vim.NIL then
    return
  end
  local rows = vim.tbl_map(function(row)
    return vim.tbl_map(function(piece)
      local kind = piece[2]
      return { piece[1], kind ~= vim.NIL and kind ~= nil and "@lsp.type." .. kind or "Normal" }
    end, row)
  end, answer.rows)
  local line = math.min(answer.line, vim.api.nvim_buf_line_count(buffer) - 1)
  vim.api.nvim_buf_set_extmark(buffer, namespace, line, 0, { virt_lines = rows })
end

-- Asks what is under the cursor; an answer to an earlier question is dropped.
local asked = 0
local function ask(buffer)
  local client = vim.lsp.get_clients({ bufnr = buffer, name = "nagelfluh" })[1]
  if not client or vim.api.nvim_get_current_buf() ~= buffer then
    return
  end
  asked = asked + 1
  local question = asked
  local position = vim.lsp.util.make_position_params(0, client.offset_encoding)
  client:request("nagelfluh/preview", position, function(_, answer)
    if question == asked and vim.api.nvim_buf_is_valid(buffer) then
      draw(buffer, under_cursor, answer)
    end
  end, buffer)
end

vim.lsp.handlers["nagelfluh/provided"] = function(_, shown)
  local buffer = vim.uri_to_bufnr(shown.uri)
  if not vim.api.nvim_buf_is_loaded(buffer) then
    return
  end
  draw(buffer, provided, shown)
  -- The file was checked again, so what is under the cursor may have changed.
  if vim.api.nvim_get_current_buf() == buffer and vim.api.nvim_get_mode().mode == "n" then
    ask(buffer)
  end
end

vim.api.nvim_create_autocmd("LspAttach", {
  callback = function(event)
    local client = vim.lsp.get_client_by_id(event.data.client_id)
    if not client or client.name ~= "nagelfluh" then
      return
    end
    local buffer = event.buf
    local group = vim.api.nvim_create_augroup("nagelfluh.cursor." .. buffer, {})
    vim.api.nvim_create_autocmd("CursorMoved", {
      group = group,
      buffer = buffer,
      callback = function()
        ask(buffer)
      end,
    })
    vim.api.nvim_create_autocmd({ "InsertEnter", "BufLeave" }, {
      group = group,
      buffer = buffer,
      callback = function()
        asked = asked + 1
        vim.api.nvim_buf_clear_namespace(buffer, under_cursor, 0, -1)
      end,
    })
  end,
})
