#!/usr/bin/env bash
set -euo pipefail

project_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cache_root="${LEANSTRAL_CACHE_DIR:-$project_root/.leanstral-cache}"

mkdir -p "$cache_root/uv"
if [[ ! -w "$cache_root/uv" ]]; then
  echo "Leanstral cache is not writable: $cache_root/uv" >&2
  exit 1
fi

# Both this inline MCP server and Vibe's nested `uvx lean-lsp-mcp` inherit the
# same writable cache. This avoids lock failures under workspace sandboxes.
export UV_CACHE_DIR="$cache_root/uv"
export LEANSTRAL_UV_CACHE_DIR="$cache_root/uv"
export UV_NO_PROGRESS=1
export PYTHONUNBUFFERED=1

# Codex can give stdio MCP servers a narrower PATH than an interactive shell.
# Avoid nesting Vibe under uvx when the persistent uv-tool installation exists;
# Vibe itself launches another uvx process for lean-lsp-mcp.
default_vibe="$HOME/.local/bin/vibe"
if [[ -z "${LEANSTRAL_VIBE_EXECUTABLE:-}" && -x "$default_vibe" ]]; then
  export LEANSTRAL_VIBE_EXECUTABLE="$default_vibe"
fi

exec uv run --script "$project_root/scripts/leanstral_mcp.py" "$@"
