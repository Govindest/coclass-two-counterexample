# Lean plan for the arbitrary-coclass classification

## Checked starting point

[`CyclicNorm.lean`](../../all-prime/CyclicNorm.lean) proves the characteristic-p norm for a cyclic action of order p^r. It also proves that the norm vanishes for shorter nilpotent blocks. Both the local build and the axiom audit pass in the release's pinned environment. The earlier coclass-two modules already verify generators, series and the Frattini-centralizer condition for a split block of length p+1.

## Proof obligations for the full classification

1. **Normalize an arbitrary extension.** Start with a finite group, a normal elementary abelian subgroup V, a generator of the cyclic quotient and a lift a. Show that the derived subgroup is the image of J = a − 1 on V. Use the relation in the abelianization and the Frattini quotient to derive that V/(JV + span u) has dimension one, where u is the power of the lift. If u is outside JV, choose a functional that kills JV and sends u to 1. Its kernel gives the smaller normal factor and absorbs the extra trivial line into the cyclic lift. This proof avoids general Jordan normal form.
2. **Construct the one-block model.** From a lift of a basis of V/JV, obtain a basis by iterating J. Prove spanning by nilpotence and independence by applying an appropriate power of J to the lowest nonzero coefficient. Give the group law in carry coordinates or use the quotient of the split cover, and show that the carry coordinates are unique. Mathlib's `QuotientGroup.quotientKerEquivOfSurjective` and semidirect product maps provide the quotient interface. The cyclic-lift normal form still needs to be formalized.
3. **Classify abstract groups.** Show the class is the block length and the quotient has order p^r. At full block length, prove the norm image is the fixed line and use it to remove the twist by changing lifts. For shorter blocks, use the norm lemma above, then scalar normalization and an exponent invariant to separate the split and nonsplit groups. Prove every eligible group is equivalent to a model, and prove pairwise nonisomorphism before stating the count.
4. **Compute the characteristic subgroups.** Factor T^k − I as a power of J times a unit. Prove the conditions for centralizing the vector subgroup and the lift, first in the group and then modulo its center. Use the explicit Frattini subgroup to prove the filter and evaluate the p-torsion of the second center. Handle p=2 directly, including the nonsplit boundary case.

An appropriate final statement gives an if-and-only-if between eligibility at fixed p, class and coclass, and equivalence to one of the allowed models. The zero, one and two type assertions then follow from the distinctness lemmas. The independent replay supplies small regression examples for both branches of the kernel reduction and the full-length norm exception.

The completed release certificate proves the odd-prime counterexamples. The normalization of arbitrary input groups, the isomorphism classification, and the structural formulas above remain paper results. [Independent audit](ARBITRARY_COCLASS_AUDIT.md)
