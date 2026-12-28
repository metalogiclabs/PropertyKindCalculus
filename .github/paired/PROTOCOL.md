# Prospective paired receiver replication • NAIF coordinates

Freeze this protocol before collecting new data. Prior exploratory run 52366779153 and post-score run 52367166228 motivated the hypotheses. No original vectors, predictions or labels are training data. Keep the first draw and any failures. Distinguish an infrastructure repair on archived data from a new experiment. No optional stopping or parameter changes.

## Units and endpoints

Use the eight native CSPICE N0067 interfaces from .github/coordinate/world.py at b58bd26f103e1c7d93558b6798358ca270af51df, unchanged. Fresh secret permutation. One independent vector per open octant in lexicographic sign order, component magnitude uniform 0.125 to 8, plus doubled probes. Eight interfaces, 28 unordered pairs. One batch is the unit of classification. Compute both targets on the same eight undoubled vectors.

R: separate a pair iff its ordered numeric output triples differ in Euclidean norm by more than 1e-10 on at least one batch input.
P: separate a pair iff in at least one direction an encoder's output consumed unchanged by the other's decoder fails to reconstruct an input within Euclidean 1e-10 on at least one vector. Require all self round trips to pass. A native decoding exception fails the run.

64 fixed equal-cost Boolean questions. In each octant, output component 1, 2, 3 negative; component 2 greater than pi/2, pi; component 1, 2, 3 changes by more than 1e-9 on doubling. Zero-based ID 8*octant + position. No adaptive ordering. A suite separates a pair iff any selected answer differs.

## Primary and sensitivity claims

Primary: exact partitions, no unnecessary distinctions. The union of cuts must equal R or P. Hypotheses: R has 27 pairs and P 25, both minimum sizes are four, no common optimum. Compute all minimum suites, maximum overlap, fewest substitutions, and questions mandatory in every optimum. No prediction of two forced substitutions from two previously selected witnesses. Report whether any question ID is universally forced to enter or leave. Count distinct IDs even when two questions give the same cut.

Sensitivity: pure sufficiency. The union may include extra distinctions but must cover the target. Compute both minima and test if any common minimum exists. Do not infer exactness from sufficiency. Lean must certify lower and upper bounds for both readings on the observed finite table and settle whether a common optimum is possible. Proof of table extraction or of continuous CSPICE semantics is outside scope.

## Blindness and scoring

Draw on a separate runner. Give the learner only anonymous paired outputs and anonymous cross-reconstruction errors from calibration. No names, scoring key or holdout. Seal both predicted relations, menu cuts and selected suites by SHA256 on an isolated runner before drawing 128 fresh independent batches (1024 vectors). No retries on failed scores. Compare both predicted relations and all question cuts on every batch. Check all pair and self outcomes, and audit both directions with independent trigonometric formulas. Zero mismatches required for transfer. Report any failure separately from the mathematical test. Analysts know the domain, menu and prior exploratory results. No third-party blinding or claim about unrestricted real inputs.