#!/usr/bin/env bash
set -euo pipefail
q="$(cd "$(dirname "$0")" && pwd)"
: "${AUDIT_SEED:?set a seed after the tool is fixed}"
export PYTHONHASHSEED=0
mkdir -p results
python3 "$q/check_repairs.py"
python3 "$q/oracle.py"
python3 "$q/rotations.py"
python3 "$q/emit.py"
python3 "$q/emit.py" . --thin
python3 "$q/finish.py"
python3 "$q/holdout.py"
python3 "$q/rotations.py" --holdout
sha256sum results/*.{json,csv,txt}
export LEAN_PATH="$PWD/results:$q:$LEAN_PATH"
flags=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${flags[@]}" -R "$q" -o "$q/Basis.olean" "$q/Basis.lean"
for m in Paired Thin Certificate; do
  lean "${flags[@]}" -R results -o "results/$m.olean" "results/$m.lean"
done
lean "${flags[@]}" -R "$q" -o "$q/Bridge.olean" "$q/Bridge.lean"
lean "${flags[@]}" -R "$q" --run "$q/Bridge.lean"
mods=(PropertyKindCalculus.Tests.Core.QuaternionAgreement PropertyKindCalculus.Tests.Core.TKConversion PropertyKindCalculus.Tests.Core.FrameAgreement PropertyKindCalculus.FrameQuaternion PropertyKindCalculus.Conformance PropertyKindCalculus.Uncertainty.RobustConformance Basis Paired Thin Certificate Bridge)
for m in "${mods[@]}"; do
  leanchecker -v "$m"
  leanchecker-paranoid -v "$m"
done
cd "$q"
leanexport "${mods[@]}" -- $(cat roots.txt) >proof.ndjson
python3 check_export.py roots.txt
echo 'PASS. Independent replay accepted the export and refused the damaged proof.'
