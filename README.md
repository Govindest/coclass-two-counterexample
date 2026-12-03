# The second center of a two-generator group of coclass two

Version 2 develops the complete Lean counterexample for every odd prime and the paper classification in arbitrary coclass. The classification applies to finite, nonabelian, minimally two-generated p-groups with a normal elementary abelian subgroup and cyclic quotient.

[Expanded manuscript](manuscript/expanded/coclass-two-expanded.pdf) · [Odd-prime Lean project](all-prime/) · [Release notes](RELEASE_NOTES.md) · [Reproducibility](REPRODUCIBILITY.md)

## Original order-729 project

For every odd prime \(p\), a unipotent action of \(C_{p^2}\) on \(\mathbb F_p^{p+1}\) gives a two-generator group of coclass two satisfying Ruscitti's hypotheses and violating the proposed inclusion of \(\Omega_1(Z_2(G))\) in \(\gamma_3(G)\). The witness is the \(p\)-th power of the cyclic generator. The separate Frattini equality holds under those hypotheses.

- [Manuscript PDF](manuscript/coclass-two.pdf) and [LaTeX source](manuscript/coclass-two.tex) provide the general odd-prime construction and both arguments.
- [Exact Lean certificate](certificate/CoclassDisproof.lean.txt) records the original order-729 proof byte for byte. The corresponding statement is reproduced with its credit. See [reproduction instructions](REPRODUCIBILITY.md).
- [Computational reconstruction](compute/coclass_replay.py) checks the order-729 group as matrices over the field of order three.
- [Literature and priority audit](LITERATURE_AUDIT.md), [AI contribution disclosure](AI_CONTRIBUTIONS.md), and [publication status](PUBLICATION_STATUS.md) record provenance and the limits of verification.

The Lean certificate refutes the formal conjunction using \(p=3\). The manuscript's all-prime argument and the affirmative Frattini result are informal proofs. This is a public research artifact. External human peer review and mathematical priority are unconfirmed.
