module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# The configuration on seventeen points

In each of two planes, indexed by `false` and `true`, we label a quadrangle
A, B, C, D. The three pairs of opposite sides have the following intersections.

* AD and BC meet at P.
* AC and BD meet at W, common to the two planes.
* AB and CD meet at Qᵢ in plane i.

We keep A, B, C, D, P in each plane and put three points G₀, G₁, G₂ on the
line through Q₀ and Q₁. These are the thirteen elements of `E`. The auxiliary
points W, Q₀, Q₁ are omitted. The incidences motivate the sets in `Small`.
Their dependence is proved directly from the coordinate functions.

Four further points complete the line G₀G₁G₂ to a Fano plane. We label
them by the affine plane over the two-element field.
-/

@[expose] public section
namespace Entropic

inductive Vertex | A | B | C | D | P
  deriving DecidableEq, Repr

instance : Fintype Vertex := ⟨{.A, .B, .C, .D, .P}, by intro v; cases v <;> decide⟩

abbrev E := (Bool × Vertex) ⊕ Fin 3
def pt (i : Bool) (v : Vertex) : E := .inl (i, v)
def G (j : Fin 3) : E := .inr j

open Vertex

-- For each direction the Boolean argument selects one of the two opposite sides.
def w0 (b : Bool) : Vertex := if b then B else A
def w1 (b : Bool) : Vertex := if b then D else C
def q0 (b : Bool) : Vertex := if b then C else A
def q1 (b : Bool) : Vertex := if b then D else B

/-- The prescribed circuits of size at most four. In `WW` both pairs recover W.
In `QQ` both the pair in plane i and the pair on the line recover Qᵢ. -/
inductive Small : Finset E → Prop
  | H (i : Bool) : Small {pt i A, pt i B, pt i C, pt i D}
  | ADP (i : Bool) : Small {pt i A, pt i D, pt i P}
  | BCP (i : Bool) : Small {pt i B, pt i C, pt i P}
  | GGG : Small {G 0, G 1, G 2}
  | WW (b c : Bool) : Small {pt false (w0 b), pt false (w1 b), pt true (w0 c), pt true (w1 c)}
  | QQ (i b : Bool) (j k : Fin 3) (hne : j ≠ k) :
      Small {pt i (q0 b), pt i (q1 b), G j, G k}

namespace Fano
open Finset
abbrev Index := ZMod 2 × ZMod 2

/-- The labels of (1, 0), (0, 1), (1, 1) in this order. Only nonzero indices
occur in the rank formula. -/
def label (u : Index) : Fin 3 :=
  if u.1 = 0 then 1 else if u.2 = 0 then 0 else 2

variable {E : Type}

section Rank
variable [DecidableEq E]

/-- The points of the common line obtained as sums of distinct new points. -/
def sums (G : Fin 3 → E) (J : Finset Index) : Finset E :=
  ((J ×ˢ J).filter fun uv => uv.1 ≠ uv.2).image fun uv => G (label (uv.1 + uv.2))

theorem mem_sums {G : Fin 3 → E} {J : Finset Index} {e : E} :
    e ∈ sums G J ↔ ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ G (label (u + v)) = e := by
  simp only [sums, mem_image, mem_filter, mem_product, Prod.exists]
  grind

/-- If the set meets the four affine points, one such point contributes
one unit of rank. Pairwise differences give the indicated line points. -/
def rank (r : Finset E → ℕ) (G : Fin 3 → E) (T : Finset (E ⊕ Index)) : ℕ :=
  if T.toRight = ∅ then r T.toLeft else 1 + r (T.toLeft ∪ sums G T.toRight)

theorem rank_univ [Fintype E] (r : Finset E → ℕ) (G : Fin 3 → E) :
    rank r G univ = 1 + r univ := by
  rw [rank, toLeft_univ, toRight_univ, ite_eq_right univ_nonempty.ne_empty,
    union_eq_left.mpr (subset_univ _)]

end Rank

end Fano

abbrev Point := E ⊕ Fano.Index

end Entropic
