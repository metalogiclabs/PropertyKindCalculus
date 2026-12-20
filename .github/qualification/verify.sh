#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
modules='PropertyKindCalculus.Tests.Core.TKConversion PropertyKindCalculus.Uncertainty.RobustConformance Bridge'
for m in $modules; do
    leanchecker -v "$m"
    leanchecker-paranoid -v "$m"
done
leanexport $modules -- $(cat roots.txt) >proof.ndjson
python3 check_export.py roots.txt
echo 'Independent proof replay passed and the damaged proof was rejected'
