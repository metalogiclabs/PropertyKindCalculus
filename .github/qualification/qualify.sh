#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true --run Sweep.lean
python3 sweep.py
lean -DwarningAsError=true --run Grid.lean
python3 replay.py
lean -DwarningAsError=true -o Exact.olean Exact.lean
lean -DwarningAsError=true --run Fit.lean
g++ -O3 -std=c++17 screen.cpp -o screen
python3 data.py | ./screen >rivals.bin 2>screen.log
tail -1 screen.log
python3 verify.py
cp Exact.lean Standalone.lean
echo 'def main := certify' >>Standalone.lean
lean -DautoImplicit=false -DwarningAsError=true -c Standalone.c Standalone.lean
leanc -O3 -c Standalone.c -o Standalone.o
root=$(lean --print-prefix)
gcc Standalone.o -L "$root/lib/lean" -Wl,-rpath,"$root/lib/lean" -lleanshared -o exact
./exact
sha256sum rivals.bin grid.csv independent.csv sweep.csv
mkdir negative
cp rivals.bin negative/
printf '\000\000' | dd of=negative/rivals.bin bs=1 seek=0 conv=notrunc status=none
if (cd negative && ../exact) >negative.log 2>&1; then exit 1; fi
grep 'bad rival at 0' negative.log
echo "Invalid witness rejected"
