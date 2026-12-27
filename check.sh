#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 replay.py --audit-only
lake update
lake exe cache get
lake env python3 validate.py "$@"
