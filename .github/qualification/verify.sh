#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
modules="PropertyKindCalculus.Conformance PropertyKindCalculus.Tests.Core.Conformance PropertyKindCalculus.Uncertainty.RobustConformance PropertyKindCalculus.Tests.Uncertainty.RobustConformance Bridge"
for m in $modules; do
  leanchecker -v "$m"
  leanchecker-paranoid -v "$m"
done
leanexport $modules -- $(cat roots.txt) >proof.ndjson
python3 check_export.py roots.txt
echo "All exported roots checked and damaged proof rejected"
