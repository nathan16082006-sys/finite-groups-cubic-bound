#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
(cd coordination && python3 verify_seeds.py) > "$tmp/seeds.log"
diff -u coordination/seeds.log "$tmp/seeds.log"
(cd certificate && python3 verify_seed.py) > "$tmp/seed.log"
diff -u certificate/verify_seed.log "$tmp/seed.log"
(cd certificate && python3 verify_algebraic.py) > "$tmp/algebraic.log"
diff -u certificate/verify_algebraic.log "$tmp/algebraic.log"
echo "All three Python checks match the archived output."
