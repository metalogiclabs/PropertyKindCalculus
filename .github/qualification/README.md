# How much does a quaternion reader have to demonstrate?

[Candidate](https://github.com/metalogiclabs/PropertyKindCalculus/commit/9f4398214c7d18b9fd70565298026e403d652a13) · [Fork workflow](https://github.com/metalogiclabs/PropertyKindCalculus/actions/runs/50574539931) · [48-rule ledger](ledger.csv)

The proposed upstream change is a Core test and a short explanation. It builds on main e357962fa29648ac0dd1b6776805586a9da84d5c. This directory holds the separate integration experiment. The two questions below count different things.

## Which observations identify the intended conversion?

#153 binds a conversion to the decoder supplied by each form. What forces that decoder? For the quaternion form, identify q and −q. Work in a closed set of eight rotations. A candidate decoder takes these eight sign classes to the eight rotations and preserves products. Choose the quarter turn about +Y and the half turn about +X as generators. Read one matrix entry at a time. This costs one observation per scalar.

* If distinct classes have distinct images, two readings suffice. No single input suffices even if the observer sees its entire matrix.
* With the product law alone, two readings can miss a reader that sends the quarter turn to a half turn and the half turn to the identity. A third reading resolves this. Seven explicit counterexamples cover all 5,184 ordered pairs of entries. The Lean lower bound quantifies over all pairs, independently of how the search chose them.
* The independent Python enumeration finds 36 product maps, 8 injective. The least numbers of scalar readings are 3 and 2. There are respectively 416 and 48 tied minimum suites. The probe locations need not be unique.
* #151 and #152 consume these tables directly. Of 72 possible scalar observations, the selectors choose 2 with injectivity and 3 without. At the respective minimum budgets, the greatest common additional half-width is 499 thousandths on each side with zero initial allowance. At 500 there is no sufficient suite of that size.
* Bridge.lean checks the product argument against #147's actual unit SPICE quaternion formula for any generated inputs. It uses #150's staged agreement theorem for the Euler case. In each case #153 supplies the link to the selected conversion. Lifts.lean clears the normalization factors in #147's homogeneous formula and checks both signs of each lift and every ordered pair of positive representatives in integer arithmetic.

The eight rotations form a noncommutative group. The generic agreement lemma works on any generated inputs. The counts above are specific to this measurement pool and reader class. No claim about all numerical readers follows.

## Which written obligations are independent?

Read the three chains under requirements/naif with the restricted interpreter. Reuse the #153 conversion search and check each original clause has an active instance and rejects a targeted negative control. This is separate from the following logical experiment.

For each rule, ask whether a model satisfies all the other clauses and violates just that one. Ground the actual text in two small finite relational scopes. The scopes deliberately do not assume all the numerical facts that the Lean definitions will supply. Both have two rotations. One permits two rotation matrices, the other one. The other extents and optional memberships are in ground.py. This variation matters. The second scope exposes a missing premise about unit length hidden by the first. The number of independent omissions found in each scope alone is 46 and 45, with 47 in their union.

Each countermodel is replayed with the Python evaluator. The solver supplies the primitive valuations. emit.py compiles the grounded Boolean operations into Lean, packing one valuation per bit. Lean checks outputs for 47 isolated witnesses and one positive control. Basis.lean proves a general least-restoration theorem. The generated Certificate.lean instantiates it on these rows for every subset of retained statements. The spelling-to-formula translation and generator are outside the proof. With distinct style constants the three style clauses also imply disjointness independently of domain size. Style.lean checks why the distinction is needed. Leave the explicit disjointness requirement in the review document.

Separately, rel.py follows connected predicates and shrinks sets of changes while all clauses hold. It found alternative facts for 29 of 37 queried relations in each scope. The ledger marks 41 sentences touching a relation that can vary. Such variation includes intended freedom, for example a frame name. It is not a count of defects. Only a downstream claim establishes whether an alternative matters.

## Withheld checks and evidence integrity

PLAN.md defines the challenge. Two post-freeze seeds each produced 48 masks of size 2–5 and 720 submasks. The seeds were 3470bb14de31b377f11f0eaf and dfb9429e000e272d73a5baeea961753c65077416. There were 94 different masks in 96 trials. The recursive search proposes a shortest hitting set of known violations, asks for another counterexample, then repeats. All 96 matched exhaustive scoring using the isolated witness rows. These are new combinations of known rules, not independent mission examples.

The separate held-out family consists of the 24 proper signed permutation matrices and 24 conjugated readers. Two entries suffice for this family, with 576 minimum pairs. CSPICE N0067 checked all 576 products with four sign choices, plus 256 signed comparisons on the training group and 30 frame checks. The maximum absolute entry difference was below 5e-16. The first cube replay stopped because the Python wrapper rejected strided arrays. Only the array layout was changed before replay. Before freezing, a development check exposed inconsistent subtype membership. The final search enforces membership guards and excludes inactive tuples. The preliminary counts are superseded.

The review ledger compares all 8 FACE node titles, statement copies and linked formulation statements against the source. It detects 8 single stale copies and accepts a key reorder. It records 26 R20 citations from #147 by text. The other 40 requirements are not asserted to be FACE nodes. No change to the FACE verdict, curator decisions or SBVR files is implied. The private face-eval and sbvr-check tools are outside this replay.

## Reproduction

The workflow uses Lean 4.36.0 including CaDiCaL and nanoda_bin, Python 3.12, NumPy 2.3.5, SpiceyPy 8.4.0 and PyYAML 6.0.3. Read pins.json and join.py for the exact sources. Every changed file of #151 must be identical in #152. Import lists are combined without changing individual modules. The resulting tree including the proposed change is 3ee6c95da1355d62bb5f7d8594528530d2a212e6.

The local results in complete.log and extra.log include expected failure messages from deliberately corrupted proofs. Only propext, Quot.sound and Classical.choice are permitted. The main export checks 31 theorem roots across 12,609 declarations. The supplementary export checks 3 roots across 1,775 declarations with overlapping dependencies. After run.sh, run extras.sh in the qualification directory with the combined build library on LEAN_PATH for that second replay. The supplemental files and local reports are separate from the initial workflow. See the linked workflow for its own status.
