# An entropic matroid outside the cone of subspace ranks

[Entropic.separation](Entropic.lean) constructs a rank-five matroid on
seventeen points. For some finite alphabet of size $q>1$, a uniform
sample space of size $q^5$ carries one random variable per point.
On every subset $S$ the joint variable takes exactly $q^{r(S)}$ values
and has Shannon entropy $r(S)\log q$. The support of the full vector
is an almost affine code.

The rank is outside the convex cone of subspace ranks over division rings.
Each summand may use a different division ring and a different ambient
space. Right vector spaces are covered by passing to the opposite ring.
A multilinear representation of width $m$ would give a single summand
with coefficient $1/m$.

## Verification

The project pins Lean and Mathlib to v4.37.1. With Elan installed, the
ordinary build uses the Mathlib cache.

```sh
lake exe cache get
lake build
```

Lean's bundled Comparator checks the statement and proof. The sandboxed
checks require Linux with bubblewrap and an unprivileged account.
For independent verification, the starting point is a fresh checkout
without a pre-existing `.lake` directory.

```sh
lake comparator
lake check
```

[Challenge.lean](Challenge.lean) imports only Mathlib. It spells out both
the entropy of a uniform sample and the cone membership condition. Its
single `sorry` marks the problem to be solved. The default build contains
only the solution. [comparator.json](comparator.json) permits exactly
`propext`, `Classical.choice` and `Quot.sound`. The proof uses kernel
reduction for its finite checks and needs no external certificates.

## Proof

1. [Configuration](Entropic/Configuration.lean) and [Rank](Entropic/Rank.lean)
   specify the two quadrangles, their common line and the four affine
   points of the Fano plane. [Matroid](Entropic/Matroid.lean) derives
   the matroid axioms from equal fiber sizes.
2. [Rotation](Entropic/Rotation.lean) and [Recovery](Entropic/Recovery.lean)
   prove simultaneous recovery on finitely many copies by cyclic addition
   and induction on the number of missed sets.
3. [Geometry](Entropic/Geometry) works with the two digits of a Galois
   ring value over the four-element field. Each basis on the thirteen
   old points determines eight triangular coordinates out of ten.
   [Pivots](Entropic/Pivots.lean) supplies the same two additional field
   symbols per copy for all bases.
4. [Principal](Entropic/Principal.lean) proves the principal extension
   and truncation identities for the rank-six law. Every fiber realizes
   the same rank-five truncation. [Construction](Entropic/Construction.lean)
   uses the fiber over zero.
5. [Cone](Entropic/Cone.lean) forces each positively weighted summand
   to be a multiple of the matroid rank. [Obstruction](Entropic/Obstruction.lean)
   rules out positive multiples by a diagonal identity in characteristic
   two and in all other characteristics.

The proof adapts geometric and matroid lemmas from the earlier Entropic17
and Entropic23 formalizations. Mathlib is the only direct dependency.
The separation argument treats finite conic combinations. The manuscript's
stronger closure and information-ratio bounds are outside the scope of
this formalization.
