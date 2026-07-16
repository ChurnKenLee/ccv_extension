#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

export VIBE_HOME="${VIBE_HOME:-$repo_root/.vibe}"
mkdir -p "$VIBE_HOME"

if [[ $# -eq 0 ]]; then
  cat >&2 <<'USAGE'
Usage:
  bash scripts/ask-leanstral.sh "Lean proof task prompt"

Environment:
  VIBE_HOME              Defaults to <repo>/.vibe
  LEANSTRAL_MAX_TURNS    Defaults to 40

Before first use:
  VIBE_HOME=.vibe vibe --setup
  VIBE_HOME=.vibe vibe --agent lean
  # then run /leanstall inside Vibe

Provenance check:
  The top-level .vibe/config.toml may still show the default Vibe model.
  For Leanstral runs, verify .vibe/logs/session/<latest>/meta.json records
  the selected agent as "lean" with active_model "leanstral" and model
  "labs-leanstral-1-5".
USAGE
  exit 2
fi

exec vibe \
  --agent lean \
  --workdir "$repo_root" \
  --trust \
  --auto-approve \
  --max-turns "${LEANSTRAL_MAX_TURNS:-40}" \
  -p "$*"
