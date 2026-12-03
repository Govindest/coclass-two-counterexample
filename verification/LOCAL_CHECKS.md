# Local verification

The original certificate rebuilt on December 2, 2026 against FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Lean reported the following dependencies for `OMA.disproof`.

```text
propext, Classical.choice, Quot.sound
```

The Python reconstruction reproduced the checked-in output byte for byte. The C++ search tool compiled with C++17. The Tectonic PDF build and source archive both completed. The archived JSON reports attest to the original proof's local LeftToSolve checks.

The certificate covers the order-729 witness. The manuscript establishes the family for all odd primes and gives a separate proof of the Frattini equality. External human mathematical review and priority are unconfirmed.

The nested Palomar project built locally with Lean 4.36.0 and pinned Mathlib. Its `OMA.disproof` independently reported the same three standard axioms.
