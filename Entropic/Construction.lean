module

public import Entropic.Principal
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The seventeen random variables

We use a uniform sample on a single fiber of the completion map and an
independent uniform affine letter. The completion depends only on the
thirteen old coordinates, so taking the fiber commutes with adjoining
the affine letter.
-/

@[expose] public section

namespace Entropic

/-- A uniform source of size q⁵ realizes the prescribed rank on every subset. -/
theorem realization :
    ∃ (Ω Q : Type) (_ : Fintype Ω) (_ : Fintype Q) (X : Point → Ω → Q),
      1 < Fintype.card Q ∧ Fintype.card Ω = Fintype.card Q ^ 5 ∧ Balanced rankM X := by
  classical
  let K := GaloisField 2 2
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  let : Fact (Fintype.card K = 4) := ⟨hc⟩
  obtain ⟨ω, hω⟩ : ∃ ω : K, ω ∉ ({0, 1} : Finset K) := by
    by_contra! h
    have le := Finset.card_le_card (show Finset.univ ⊆ ({0, 1} : Finset K) from fun i _ => h i)
    simp [hc] at le
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  let c : Parameter K := ⟨ω, hω.1, hω.2⟩
  obtain ⟨n, hn, Z, bij⟩ := completion c
  obtain ⟨size, law⟩ := conditioned_balanced c hn Z bij 0
  refine ⟨{x // Z x = 0} × Letter K n, Letter K n, inferInstance, inferInstance,
    conditioned c Z 0, ?_, size, law⟩
  rw [alphabet_size]
  exact Nat.one_lt_pow hn.ne' (by decide)

end Entropic
