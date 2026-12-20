#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in PropertyKindCalculus.Conformance PropertyKindCalculus.Tests.Core.Conformance Bridge; do
  leanchecker -v "$m"
  leanchecker-paranoid -v "$m"
done
leanexport PropertyKindCalculus.Conformance PropertyKindCalculus.Tests.Core.Conformance Bridge -- $(cat roots.txt) >proof.ndjson
python3 check_export.py roots.txt
echo "All exported roots checked and damaged proof rejected"
