module

public import Entropic.Construction
public import Entropic.Cone

/-! # An entropic matroid outside the cone of subspace ranks -/

@[expose] public section

namespace Entropic
open Finset
noncomputable section

variable {P : Type}

/-- The rank of a finite set of points is the size of any of its bases.
Mathlib's extended rank is finite on such sets, so conversion to ℕ is exact. -/
def matroidRank (M : Matroid P) (s : Finset P) : ℕ := (M.eRk s).toNat

/-- For q = |Q|, the code consists of the q^r(P) distinct full tuples.
Every projection onto s has q^r(s) values (the almost affine property)
and entropy r(s) in base q (the entropic representation). -/
def HasAlmostAffineCode [Fintype P] (r : Finset P → ℕ) : Prop :=
  ∃ (Ω Q : Type) (_ : Fintype Ω) (_ : Fintype Q) (X : P → Ω → Q),
    1 < Fintype.card Q ∧ Fintype.card Ω = Fintype.card Q ^ r univ ∧
    ∀ s : Finset P,
      Nat.card (Set.range (proj X s)) = Fintype.card Q ^ r s ∧
      entropy (proj X s) = r s * Real.log (Fintype.card Q)

universe u v

/-- In particular, M has no multilinear representation. A representation
of width m > 0 would realize m times the rank as a subspace rank, giving
a single summand with coefficient 1/m. -/
theorem separation :
    ∃ (P : Type) (_ : Fintype P) (M : Matroid P),
      M.E = Set.univ ∧ Fintype.card P = 17 ∧ M.eRank = 5 ∧
      HasAlmostAffineCode (matroidRank M) ∧
      ¬ InSubspaceCone.{u, v} (matroidRank M) := by
  classical
  obtain ⟨Ω, Q, _, _, X, hq, size, law⟩ := realization
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [size]; exact pow_pos (by omega) _)
  have h := law.increments hq
  have ranks : matroidRank h.matroid = rankM := by
    funext s
    rw [matroidRank, h.erank, ENat.toNat_natCast]
  refine ⟨Point, inferInstance, h.matroid, h.ground, by decide, ?_, ?_⟩
  · rw [Matroid.eRank_def, h.ground, ← Finset.coe_univ, h.erank, rankM_univ]
    rfl
  · rw [ranks]
    exact ⟨⟨Ω, Q, inferInstance, inferInstance, X, hq, by rw [rankM_univ, size],
      fun s => ⟨law.support s, law.entropy_eq s⟩⟩, outside_cone h⟩

end
end Entropic
