module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Comparator challenge

The sampling law is uniform on Ω. For each set of points, Y is the joint
projection. Its probability at Y x is the size of its fiber divided by |Ω|.
The last clause excludes any finite nonnegative real linear combination
of subspace ranks, allowing a different division ring for each summand.
-/

public section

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
  sorry
