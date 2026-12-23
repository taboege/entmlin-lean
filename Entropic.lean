module

public import Entropic.Construction
public import Entropic.Cone

/-! # An entropic matroid outside the cone of subspace ranks -/

public section

open Entropic

theorem Entropic.separation :
    ∃ (P : Type) (_ : Fintype P) (M : Matroid P),
      M.E = Set.univ ∧ Fintype.card P = 17 ∧ M.eRank = 5 ∧
      (∃ (Ω Q : Type) (_ : Fintype Ω) (_ : Fintype Q) (X : P → Ω → Q),
        1 < Fintype.card Q ∧ Fintype.card Ω = Fintype.card Q ^ 5 ∧
        ∀ s : Finset P,
          let Y := fun x : Ω => fun i : ↥s => X i x
          let k := (M.eRk s).toNat
          Nat.card (Set.range Y) = Fintype.card Q ^ k ∧
          (∑ x : Ω, Real.log ((Fintype.card Ω : ℝ) / Nat.card {y : Ω // Y y = Y x})) /
            Fintype.card Ω = k * Real.log (Fintype.card Q)) ∧
      ¬ ∃ (n : ℕ) (w : Fin n → ℝ) (r : Fin n → Finset P → ℕ),
        (∀ i, 0 ≤ w i) ∧
        (∀ i, ∃ (K V : Type*) (_ : DivisionRing K) (_ : AddCommGroup V) (_ : Module K V)
          (_ : FiniteDimensional K V) (U : P → Submodule K V),
          ∀ s, r i s = Module.finrank K (s.sup U : Submodule K V)) ∧
        (∀ s : Finset P, ((M.eRk s).toNat : ℝ) = ∑ i, w i * r i s) := by
  classical
  obtain ⟨Ω, Q, _, _, X, hq, size, law⟩ := realization
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [size]; exact pow_pos (by omega) _)
  have h := law.increments hq
  have rank (s : Finset Point) : (h.matroid.eRk s).toNat = rankM s := by
    rw [h.erank, ENat.toNat_natCast]
  refine ⟨Point, inferInstance, h.matroid, h.ground, by decide, ?_,
    ⟨Ω, Q, inferInstance, inferInstance, X, hq, size, ?_⟩, ?_⟩
  · rw [Matroid.eRank_def, h.ground, ← Finset.coe_univ, h.erank, rankM_univ]
    rfl
  · intro s
    dsimp only
    rw [rank]
    refine ⟨law.support s, ?_⟩
    have fiber_eq (x : Ω) :
        Nat.card {y : Ω // proj X s y = proj X s x} = (fiber (proj X s) x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext y
      simp [fiber]
    change (∑ x, Real.log ((Fintype.card Ω : ℝ) /
      Nat.card {y : Ω // proj X s y = proj X s x})) / Fintype.card Ω = _
    simp only [fiber_eq]
    exact law.entropy_eq s
  · simp only [rank]
    exact outside_cone h
