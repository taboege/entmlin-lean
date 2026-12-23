module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! The thirteen points and the small circuits in the determination argument.
The two planes have indices false and true. -/

@[expose] public section
namespace Entropic

inductive Vertex | A | B | C | D | P
  deriving DecidableEq, Repr

instance : Fintype Vertex := ⟨{.A, .B, .C, .D, .P}, by intro v; cases v <;> decide⟩

abbrev E := (Bool × Vertex) ⊕ Fin 3
def pt (i : Bool) (v : Vertex) : E := .inl (i, v)
def G (j : Fin 3) : E := .inr j

open Vertex

/-- Endpoints of the two pairs with difference W, and of the two with difference Q. -/
def w0 (b : Bool) : Vertex := if b then B else A
def w1 (b : Bool) : Vertex := if b then D else C
def q0 (b : Bool) : Vertex := if b then C else A
def q1 (b : Bool) : Vertex := if b then D else B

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

/-- One affine coordinate supplies the translation. The remaining differences give line points. -/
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
