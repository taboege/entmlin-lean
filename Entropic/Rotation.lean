module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm

/-!
# Rotating the marked entries of an ordering

We represent an ordering by the position of each entry. For a marked subfamily,
the rotation fixes the unmarked positions and moves every marked entry except
the first to a strictly earlier position.
-/

@[expose] public section

namespace Entropic.Recovery

open Finset Function

/-- Insert a new last position into the cycle by swapping it with the first. -/
private theorem cycle {n : ℕ} (s : Finset (Fin n)) :
    ∃ f : Equiv.Perm (Fin n), (∀ i ∉ s, f i = i) ∧
      ∀ i ∈ s, f i < i ∨ ∀ j ∈ s, i ≤ j := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨Equiv.refl _, fun _ _ => rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hfix, hmove⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨Equiv.refl _, fun _ _ => rfl, by simp⟩
    let m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    refine ⟨(Equiv.swap a m).trans f, ?_, ?_⟩
    · intro i hi
      rw [mem_insert, not_or] at hi
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi.1
        (fun e => hi.2 (e.symm ▸ hm))]
      exact hfix i hi.2
    intro i hi
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hi with rfl | his
    · left
      rw [Equiv.swap_apply_left]
      apply ha
      by_contra h
      rw [f.injective (hfix _ h)] at h
      exact h hm
    by_cases e : i = m
    · subst i
      right
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (ha _ hm).le
      exact s.min'_le _ hj
    left
    rw [Equiv.swap_apply_of_ne_of_ne (ha _ his).ne e]
    exact (hmove _ his).resolve_right fun h => e (le_antisymm (h _ hm) (s.min'_le _ his))

/-- The bijection assigns a position to each index. -/
abbrev Orders (ι : Type) [Fintype ι] := ι ≃ Fin (Fintype.card ι)

variable {ι V : Type} [Fintype ι] [DecidableEq V]

/-- Choose a coordinate in the intersection of `D` with the first set
meeting it, or anywhere in `D` if there is no such set. Every set meeting
`D` either contains the chosen coordinate or moves to an earlier position. -/
theorem rotate (J : ι → Finset V) (D : Finset V) (hne : D.Nonempty) :
    ∃ (r : Orders ι → Orders ι) (v : Orders ι → V),
      Surjective r ∧ (∀ π, v π ∈ D) ∧
      (∀ π i, Disjoint (J i) D → r π i = π i) ∧
      ∀ π i, ¬Disjoint (J i) D → v π ∈ J i ∨ r π i < π i := by
  classical
  let marked := univ.filter fun i => ¬Disjoint (J i) D
  let positions (π : Orders ι) := marked.image π
  choose f hfix hmove using (cycle (n := Fintype.card ι))
  let r (π : Orders ι) := π.trans (f (positions π))
  have fixed (π : Orders ι) (i) (hi : Disjoint (J i) D) : r π i = π i := by
    apply hfix
    simpa [positions, marked] using hi
  have same {π σ : Orders ι} (h : r π = r σ) (k) (hk : k ∉ positions π) :
      k ∉ positions σ := by
    let i := π.symm k
    have e : π i = k := π.apply_symm_apply _
    have hi : Disjoint (J i) D := by
      rw [← e] at hk
      simpa [positions, marked] using hk
    have p : σ i = k := by rw [← fixed σ i hi, ← h, fixed π i hi, e]
    rw [← p]
    simpa [positions, marked] using hi
  have onto : Surjective r := by
    apply Finite.surjective_of_injective
    intro π σ h
    have he : positions π = positions σ := by
      ext k
      exact not_iff_not.mp ⟨same h k, same h.symm k⟩
    apply Equiv.ext
    intro i
    have hi := Equiv.congr_fun h i
    change f (positions π) (π i) = f (positions σ) (σ i) at hi
    rw [he] at hi
    exact (f _).injective hi
  have pick (π : Orders ι) :
      ∃ v ∈ D, ∀ i, ¬Disjoint (J i) D → v ∈ J i ∨ r π i < π i := by
    rcases marked.eq_empty_or_nonempty with hempty | hsome
    · obtain ⟨v, hv⟩ := hne
      refine ⟨v, hv, fun i hi => ?_⟩
      have : i ∈ marked := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [hempty] at this
    obtain ⟨j, hj, first⟩ := marked.exists_min_image π hsome
    obtain ⟨v, hvj, hv⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    refine ⟨v, hv, fun i hi => ?_⟩
    have him : i ∈ marked := mem_filter.mpr ⟨mem_univ _, hi⟩
    rcases hmove (positions π) (π i) (mem_image_of_mem _ him) with hlt | hmin
    · exact Or.inr hlt
    have eq := π.injective (le_antisymm (first i him) (hmin _ (mem_image_of_mem _ hj)))
    exact Or.inl (eq ▸ hvj)
  choose v hv h using pick
  exact ⟨r, v, onto, hv, fixed, h⟩

end Entropic.Recovery
