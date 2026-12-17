#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for file in check.py check29.py check_radial.py check_parity.py check_layers.py test_hull.py; do
  echo "$file"
  python3 -B "$file"
done
