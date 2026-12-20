#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Style Lifts; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
  leanchecker-paranoid -v "$m"
done
mkdir -p extraChecks
cd extraChecks
printf '%s\n' Lifts.entries Lifts.products Style.minimal >roots.txt
leanexport Lifts Style -- $(cat roots.txt) >proof.ndjson
python3 ../check_export.py roots.txt
echo 'Additional proof replay PASS'
