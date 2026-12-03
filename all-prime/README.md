# Lean certificate for every odd prime

The comparison target is `CoclassTwo.AllPrime.second_center_counterexample`. For each odd prime it constructs a finite, minimally two-generated group of order `p ^ (p + 3)` and class `p + 1`. The result verifies the original hypotheses and disproves the first inclusion. Mathlib's `lowerCentralSeries 2` is the classical third lower central subgroup.

[Challenge.lean](Challenge.lean) is the statement for independent comparison. Its placeholder is confined to that specification module. [Solution.lean](Solution.lean) proves the same declaration by instantiating the concrete-family result from [FamilyProof.lean](FamilyProof.lean). The Solution import graph excludes the Challenge. The concrete proof uses the action of `1 + J` on a length-`p + 1) Jordan chain and an order-`p` element in the cyclic factor. The neighboring modules compute the lower and upper central series, the rank, powers and the Frattini condition. `CyclicNorm.lean` is an independently built step toward formalizing the separate arbitrary-coclass classification.

Use Lean 4.36.0 and the committed dependency manifest. From this directory run

```sh
lake exe cache get
./verify.sh
```

No API credentials or paid model calls are used. The rebuild checks both the abstract existence theorem and the underlying concrete-family theorem. The independent Palomar receipt for the order-729 instance belongs to the earlier project in [../palomar](../palomar).
