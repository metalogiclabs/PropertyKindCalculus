# NAIF Stage 1 evidence replay

This fork-only experiment combines #147 and #148 at d23db195 and 6f9bc85b on e357962f.
The first run is https://github.com/metalogiclabs/PropertyKindCalculus/actions/runs/50585122353.
The contracts and real jobs passed. The full blueprint job stopped at the review ledger
step fetching private Open-MBEE/prov.lean. No owner review or FACE approval is asserted.

From this directory with Python 3.12, PyYAML 6.0.3 and the pinned Lean bin directory on PATH,
run python3 case48.py ../.. to produce out/links.csv, out/face and the Lean inputs.
Install the generated case beside the original face directory under requirements/naif,
so the sibling domains import resolves. The 40 additional bindings are proposals.
Generate a fresh formulations file with the private face-eval before evaluating the case.
No copied or fabricated face-eval output is provided for those 40.

Use the first workflow's checkout to run the core and real jobs. The revision workflow runs
supplement.sh with REVISION_SEED set to its Git commit. The original 96 cases stay fixed.
It checks changes to cardinality, polarity and operand order in text and quantifier edits
in all eight upstream formulations. The extra Packed proof computes all 69,120 Boolean
outcomes from primitive relation valuations. Its two-scope predecessor used the same
restricted vocabulary reader. Here only the paired scope is used.

Neither interpreter is a general SBVR implementation. The controlled-English reader,
grounding, role mapping and correspondence of the typed predicates to the source remain
outside Lean. B and D are reference data types, with angle occurrences distinguished by
slot. No claim about production frame conversion, interpretation of new definitions,
continuous tolerances or FACE support follows from passing these contracts.

Selective.lean proves preservation under extensional equality on a fixed formula's reads.
Revision.lean adds equality of the original logical payload. Reuse has an exact least
input restoration under that policy. Truth may require fewer changes. The held-out trials
certify a minimum number of whole relation rollbacks within each offered action set,
using the finite passing masks as inputs. No optimality over arbitrary rewrites is claimed.

## Review the six views

The FACE README warns of exponential growth in propositional analysis. To preserve its
29-node size, use views of eight requirements each. Local IDs repeat across views.
Join on the source identifier, never on a slot alone. The first view keeps the eight
original bindings. No graph in the owner's source tree is modified.

In a clean copy of this directory, with the pinned Lean binaries on PATH, run

```sh
export LEAN_PATH="$PWD"
export REVISION_SEED=91bbe31ca815e0c9539b46f2c5f7de7fd87e909c
bash supplement.sh
bash certify.sh --structural-only
```

Where the native evaluator is available, use `bash certify.sh --face-eval /absolute/path/to/face-eval`
in place of the last command on fresh output. It requests the formulations in the disposable
copies only, checks the linked identifiers, statements, consistency and the native update check,
and leaves the raw evaluations for review. This path is untested on the fork. A native result
for a view would not prove the full assurance case. Top-level support is never inferred.

Bound.lean checks each minimum using the conjunction of all 48 grounded bit vectors.
The calculated reduction hint is proved by the kernel. No supplied list of passing repairs
is trusted. Views.lean proves the bijection between the serialized index and the 48 positions,
then equates the success test with checking every indexed result within bounds.
The proof starts at the generated expressions. The English translation, assignments to
primitive relations, trial offsets and the YAML reader still require independent review.
