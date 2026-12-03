# Independent audit of the arbitrary-coclass classification

**Verdict.** Theorem 4 holds as stated for every prime, including $p=2$. This review independently checks the mathematical argument and small models. It is an AI-assisted paper audit. The separate complete Lean certificate presently covers the coclass-two split family for odd primes.

## From an arbitrary elementary abelian kernel to a single block

Let $E$ be any elementary abelian normal subgroup with cyclic quotient of order $p^s$, $a$ a lift of a generator, $T$ the induced action, $J=T-I$, and $u=a^{p^s}$ expressed additively in $E$. Nonabelianness gives $s\ge1$ and a nonzero $J$. Also $Ju=0$ and $J^{p^s}=0$.

In the maximal elementary abelian quotient of $G$, the lift supplies one independent dimension because $G$ maps onto $C_{p^s}$, and the contribution of the kernel is $E/(JE+\langle u\rangle)$. One way to see the latter precisely is to first abelianize, killing the commutator subgroup $JE$, then reduce the additive relation $p^s a=u$ modulo $p$. The generator number two implies that this contribution has dimension one.

Consequently $J$ has one block when $u\in JE$, and two when $u\notin JE$. In the two-block case, at least one is trivial, since every fixed vector on a block of length at least two belongs to the image. At least one block is nontrivial because $G$ is nonabelian. Write $W$ for the nontrivial block. The projection of $u$ onto the trivial block is nonzero, so $E=W\oplus \langle u\rangle$. Then $\langle a\rangle$ has order $p^{s+1}$ and its intersection with $E$ is $\langle u\rangle$, making $G=W\rtimes\langle a\rangle$. This step changes the kernel used in the display. It is essential to the classification of the abstract group.

With the one-block kernel $V$, of dimension $d$, the lower central subgroups satisfy $\gamma_i(G)=J^{i-1}V$ for $i\ge2$, by taking successive commutators with $a$. Thus the class is $d$ and the cyclic factor has order $N=p^r$, where $r$ is the coclass. The condition $T^N=I$ is equivalent to $d\le N$.

## Existence and isomorphism classes

Identify $V$ with the additive group of $\mathbb F_p[t]/(t^d)$, with $J$ multiplication by $t$ and $u$ in the line $t^{d-1}V$. One can directly construct the model on pairs $(v,k)$ with $0\le k<N$. Its product is

$$
(v,k)(w,l)=(v+T^kw+\lfloor(k+l)/N\rfloor u,\ (k+l)\bmod N).
$$

Associativity follows from $T^N=I$, $Tu=u$, and the equality of the total carry obtained by either parenthesization of three nonnegative residues. The identity is $(0,0)$, and an inverse is obtained by solving the cyclic and then the vector coordinate. This checks existence independently of the presentation-through-quotient construction. Its order, class and generator number are $p^{d+r},d,2$, respectively. For generation, take $a$ and the constant polynomial $1$ in $V$. Their iterated commutators give the whole vector factor. All groups with the same normalized data have precisely these products in normal coordinates.

Here the norm of $T^k$ over $N$ terms is $(T^k-I)^{N-1}$, since $1+x+\cdots+x^{N-1}=(x-1)^{N-1}$ in characteristic $p$. For $d=N$, changing the lift to $va$ changes its defining power by $t^{N-1}v$, which ranges over the entire fixed line. Hence there is only one group, with a split presentation after the lift change. A lift in this full-length group can have order $p^{r+1}$ even in its split presentation. The distinction by group exponent is made only for $d<N$.

For $d<N$, the norm vanishes for every $k$ because $T^k-I$ is a multiple of $J$, including $k=0$. Hence $(va^k)^N=ku$ in $V$. If $u=0$, the exponent is $N$ since $a$ has order $N$; if $u\ne0$, the exponent is $pN$ since $a$ has order $pN$. The exponents distinguish abstract group isomorphism types, regardless of the chosen kernel. Scaling $V$ identifies all nonzero $u$. This gives exactly zero, one, or two isomorphism classes according as $d>N$, $d=N$, or $d<N$.

## Frattini and second centers

The Burnside basis theorem gives $\Phi(G)=\langle tV,a^p\rangle$ and $\Phi(G)\cap V=tV$. Define $q=p^j$, where $j$ is the smallest integer in $[1,r]$ with $p^j\ge d-1$. The basis of the center calculation is the identity

$$
(T^k-I)V=t^{p^{v_p(k)}}V \qquad (1\le k<N),
$$

which follows by factoring $(1+t)^k-1$ as $t^{p^{v_p(k)}}$ times a unit in the truncated polynomial ring. This works equally at $p=2$.

An element $va^k$ of $\Phi(G)$ centralizes the generators of $\Phi(G)$ exactly when $v\in K=tV\cap\ker(t^p)$ and $q\mid k$. Hence $Z(\Phi(G))=\langle K,a^q\rangle$, allowing $a^q=u\in K$ when $q=N$. As $K$ is a single block of length $\min(d-1,p)$, centralizing $K$ puts no cyclic restriction when $d=2$, and forces $p\mid k$ for $d\ge3$. Centralizing $a^q$ imposes $v\in\ker(t^q)$. For $d=2$ this gives $C_G(Z(\Phi(G)))=G$. For $d\ge3$ it gives $C_G(Z(\Phi(G)))=\langle \ker(t^q),a^p\rangle$. The desired equality holds exactly when $q=d-1$, that is, $d=p^h+1$ for $1\le h<r$. In particular $r=1$ gives no such types. For $1\le h<r$, $p^h+1<p^r$, so the count is $2(r-1)$.

Let $j_0$ and $j_1$ be the smallest nonnegative exponents with $p^{j_0}\ge d$ and $p^{j_1}\ge d-1$, respectively. The coordinate tests for centralizing $V$ and $a$, first in the group and then modulo its center, give the exact formulas

$$
Z(G)=\langle t^{d-1}V,a^{p^{j_0}}\rangle,\qquad
Z_2(G)=\langle t^{d-2}V,a^{p^{j_1}}\rangle.
$$

In $Z_2(G)/Z(G)$ the vector coordinate contributes one line and the lift contributes a cyclic group of order $p^{j_0-j_1}$. These factors are independent because $\langle a\rangle\cap V=\langle u\rangle\le Z(G)$, and they commute because $T^{p^{j_1}}-I$ maps $V$ into $Z(G)$. Thus $Z_2(G)/Z(G)\cong C_p^2$ when $d-1$ is a power of $p$, including $1$, and is $C_p$ otherwise. The extra $d=2$ case does not meet the Frattini-centralizer condition.

Under the condition $d=p^h+1$ with $h\ge1$, the factors in $Z_2(G)$ themselves commute because $p^h\ge2$ and $t^{p^h}t^{d-2}V=0$. In the split case $a^{p^{r-1}}$ has order $p$ and is outside $V$, so refutes the claimed containment. In the nonsplit case, if $(va^k)^p=1$ for $va^k\in Z_2(G)$, then $a^{pk}=1$ since $v$ has exponent $p$. As $a$ has order $p^{r+1}$, this forces $k=0$ among $0\le k<N$. Thus $\Omega_1(Z_2(G))=t^{d-2}V$, contained in $\gamma_3(G)=t^2V$ exactly when $p^h\ge3$. The unique exceptional prime and index are $p=2,h=1$, for every $r\ge2$. The line of $t$ provides a witness in the nonsplit case there.

The same computation gives $Z_2(G)\cong C_p^2\times C_{p^{r-h}}$ in the split case and $C_p\times C_{p^{r-h+1}}$ in the nonsplit case. The latter decomposition uses any line in the two-dimensional vector term complementary to $\langle u\rangle$. Both formulas specialize to the claimed coclass-two structures.

## Finite cross-check

Run the following command from this directory.

    python3 replay_arbitrary_coclass.py

The independent coordinate enumerator computes the center of $\Phi$ by commuting with its generators, then tests its full centralizer using every element of that center. It checked both twists for 13 parameter triples $(p,d,r)$.

$$
\begin{gathered}
(2,2,1),(2,2,2),(2,3,2),(2,4,2),(2,2,3),(2,3,3),(2,4,3),\\
(2,5,3),(3,2,1),(3,3,1),(3,2,2),(3,3,2),(3,4,2).
\end{gathered}
$$

The checks covered exponents for $d<N$, order-$p$ elements in $Z_2$ when the Frattini-centralizer equality holds, and the exact full-length twist-removal isomorphisms. Each isomorphism was tested on all pairs of elements. Explicit two-block-to-one-block absorption isomorphisms were also tested on all pairs for $(p,d,s)=(2,2,1),(2,3,2),(3,2,1)$, with a nontrivial block of length $d$, a trivial block, quotient $C_{p^s}$, and twist along the trivial block. All checks passed. This complements the release's reproducible centralizer-filtered model checks. The finite check is separate from the proof above.
