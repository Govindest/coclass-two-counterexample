# Local verification

The original certificate rebuilt on December 2, 2026 against FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Lean reported the following dependencies for `OMA.disproof`.

```text
propext, Classical.choice, Quot.sound
```

The Python reconstruction reproduced the checked-in output byte for byte. The C++ search tool compiled with C++17. The Tectonic PDF build and source archive both completed. The archived JSON reports attest to the original proof's local LeftToSolve checks.

The certificate covers the order-729 witness. The manuscript establishes the family for all odd primes and gives a separate proof of the Frattini equality. External human mathematical review and priority are unconfirmed.

The nested Palomar project built locally with Lean 4.36.0 and pinned Mathlib. Its `OMA.disproof` independently reported the same three standard axioms.

## v2.0.0 candidate

- [Clean local build](ALL_PRIME_LOCAL_BUILD.txt) records a fresh build of the new project and axiom audits of the existential theorem, the concrete family theorem, and the shorter-block cyclic norm. The sole intentional placeholder is in the separately compiled Comparator challenge specification.
- [Extension replay](COCLASS_EXTENSION_REPLAY.out) and [independent classification replay](ARBITRARY_COCLASS_AUDIT.out) passed. The latter checks both twists at 13 parameter triples and three exact kernel-reduction isomorphisms.
- [Earlier registry report](PALOMAR_ORDER729_MECHANICAL_REPORT.json) remains scoped to the immutable order-729 certificate. Its SHA-256 is `71c60fc50ae967291cbeb29b8b0e8032934cb0e7d279d8a690ffc8ba4385b499`.
- Sandboxed Comparator needs Linux namespaces. The local macOS attempt recorded this dependency, and the odd-prime registry replay awaits approved remote preflight. [Intake preparation](../submission/PALOMAR_ALL_PRIME.md)
