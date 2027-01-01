# When does a reference change preserve an interval verdict?

Heath Sanchez · Metalogic Labs

This standalone Lean 4.37.1 package applies the [August behavioural congruence theorem](https://github.com/heathsanchez/Minimal-Sufficient-Interface/blob/2a08aa3c/lean/BehaviouralCongruence.lean) to [PKC #164](https://github.com/nasa-jpl/PropertyKindCalculus/issues/164) using the typed API from [#170](https://github.com/nasa-jpl/PropertyKindCalculus/pull/170). Both dependencies are fixed by commit in `lakefile.toml`. Run these commands in this directory with elan and Git installed.

```sh
lake build
lake env lean Reference.lean
lake env lean Dependency.lean
lake env leanchecker --fresh Reference
```

## The missing premise

Write a reading as (centre, gain, test). Changing the reference subtracts the same integer d from centre and test and leaves gain unchanged. Two readings represent the same case when their gains and their test-minus-centre differences agree. This relation is stable under every further shift. It is fixed before the choice of observation.

[Reference.lean](Reference.lean) proves `criterion` for **any** proposition-valued verdict. Every shift preserves the verdict if and only if the proposed relation is contained in behavioural equivalence. In one direction, any related pair is connected by the difference of its centres. Apply `greatest_invariant` to upgrade agreement now to agreement after every continuation. In the other direction, observe at the identity.

For PKC, `now` proves present agreement by expanding `LevelKind.mem_about` and using integer arithmetic. This is the domain-specific fact the August theorem needs. `repaired` uses maximality, `issue164` extracts shift invariance and `typed` gives the result for PKC quantities with distinct reference labels. The proof never invokes PKC's completed `about_ref_free` theorem.

## Why the paired experiment matters

`zero_only` holds for every verdict. In the historical centre-as-width calculation, centre 30 and test 50 give membership in [0,60]. Subtract 30 from both readings and test 20 lies outside [0,0]. The gain in the repaired query stays 30. The two test levels 50 and 30 agree under the defective verdict initially and disagree after the shift (`lost_future`).

The negative control models the old endpoint formula for the paper's example. It does not invoke the removed API. The proof concerns exact integer translations, excluding floating-point conversion and changes of scale. It supplies a retrospective derivation. Neither the original experiment nor the repair needed to import the August file.

Nicolas Rouquette proposed the explicit action and observation instantiation and developed the paired experiment with Heath Sanchez. AI-assisted implementation. The MIT licence covers this demonstration. Dependencies retain their respective terms.
