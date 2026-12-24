module

public import Entropic.Law
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Interval

/-!
# From balanced projections to a matroid

Adding one coordinate refines each fiber into at most as many classes as
the alphabet has letters. If the rank stays the same, each fiber remains
intact, even after conditioning on additional coordinates.
-/

@[expose] public section

namespace Entropic
variable {α : Type*} [DecidableEq α]

/-- Increments are zero or one. A zero increment remains zero when the
set grows. For functions vanishing at the empty set these conditions
characterize finite matroid ranks. -/
structure RankIncrements (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  step : ∀ s x, r (insert x s) = r s ∨ r (insert x s) = r s + 1
  closed : ∀ {s t}, s ⊆ t → ∀ x, r (insert x s) = r s → r (insert x t) = r t

namespace RankIncrements
variable {r : Finset α → ℕ} (h : RankIncrements r)
include h

theorem mono : Monotone r := Finset.monotone_iff_forall_le_insert.mpr fun s x _ => by
  rcases h.step s x with h | h <;> omega

private theorem card_bound (s : Finset α) : r s ≤ s.card := by
  induction s using Finset.induction with
  | empty => simp [h.empty]
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx]
    rcases h.step s x with h | h <;> omega

theorem indep_subset {s t : Finset α} (he : r t = t.card) (hst : s ⊆ t) :
    r s = s.card := by
  have nullity : Monotone (fun a : Finset α => a.card - r a) := by
    apply Finset.monotone_iff_forall_le_insert.mpr
    intro a x hx
    rw [Finset.card_insert_of_notMem hx]
    rcases h.step a x with h | h <;> omega
  have hn := nullity hst
  have hb := h.card_bound s
  dsimp at hn
  omega

private theorem same_rank_union (s t : Finset α) (he : ∀ x ∈ t, r (insert x s) = r s) :
    r (s ∪ t) = r s := by
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.union_insert, h.closed Finset.subset_union_left x (he x (by simp))]
    exact ih (fun y hy => he y (Finset.mem_insert_of_mem hy))

theorem gain {s t : Finset α} (hr : r s < r t) :
    ∃ x ∈ t, x ∉ s ∧ r (insert x s) = r s + 1 := by
  by_contra! hn
  have flat : r (s ∪ t) = r s := h.same_rank_union s t (by
    intro x hx
    by_cases hxs : x ∈ s
    · rw [Finset.insert_eq_of_mem hxs]
    · exact (h.step s x).resolve_right (hn x hx hxs))
  have hle := h.mono (Finset.subset_union_right (s₁ := s) (s₂ := t))
  omega

variable [Fintype α]

/-- Independent sets are precisely the sets whose rank equals their size. -/
noncomputable def matroid : Matroid α := by
  classical
  let I : Set α → Prop := fun s => r s.toFinset = s.toFinset.card
  apply IndepMatroid.matroid (IndepMatroid.ofBddAugment Set.univ I ?_ ?_ ?_ ?_ ?_)
  · simpa [I] using h.empty
  · exact fun _ _ he hst => h.indep_subset he (Set.toFinset_mono hst)
  · intro s t hs ht hlt
    have hcard : s.toFinset.card < t.toFinset.card := by
      simpa [Set.encard_eq_coe_toFinset_card] using hlt
    obtain ⟨x, hxt, hxs, he⟩ := h.gain (s := s.toFinset) (t := t.toFinset)
      (by dsimp [I] at hs ht; omega)
    refine ⟨x, by simpa using hxt, by simpa using hxs, ?_⟩
    dsimp [I] at hs ⊢
    simpa [hxs, hs, Set.toFinset_insert] using he
  · exact ⟨Fintype.card α, fun s _ => by simpa [Set.encard_eq_coe_toFinset_card] using
      (Finset.card_le_univ s.toFinset)⟩
  · exact fun _ _ => Set.subset_univ _

theorem ground : h.matroid.E = Set.univ := by classical rfl

theorem erank (s : Finset α) : h.matroid.eRk s = r s := by
  classical
  obtain ⟨B, hB⟩ := h.matroid.exists_isBasis (s : Set α) (by rw [h.ground]; exact Set.subset_univ _)
  have hi : r B.toFinset = B.toFinset.card := hB.indep
  have hbs : B.toFinset ⊆ s := Set.toFinset_subset.mpr hB.subset
  have he : r B.toFinset = r s := by
    apply le_antisymm (h.mono hbs)
    by_contra! hlt
    obtain ⟨x, hx, hn, he⟩ := h.gain hlt
    have hnew : h.matroid.Indep (insert x B) := by
      have hj (j : Set α) : h.matroid.Indep j ↔ r j.toFinset = j.toFinset.card := Iff.rfl
      apply (hj _).mpr
      simpa [Set.toFinset_insert, hn, hi] using he
    exact hn (by simpa using hB.mem_of_insert_indep hx hnew)
  rw [← hB.encard_eq_eRk, Set.encard_eq_coe_toFinset_card, ← hi, he]

end RankIncrements

open Finset

variable {E A Q : Type} {X : E → A → Q} {r : Finset E → ℕ}
    [Fintype A] [Nonempty A] [Fintype Q] [DecidableEq E]

omit [Nonempty A] in
/-- Each possible value on the larger set gives its restriction and one new letter. -/
private theorem insert_bounds (X : E → A → Q) (s : Finset E) (e : E) :
    Nat.card (Set.range (proj X s)) ≤
      Nat.card (Set.range (proj X (insert e s))) ∧
    Nat.card (Set.range (proj X (insert e s))) ≤
      Nat.card (Set.range (proj X s)) * Fintype.card Q := by
  classical
  let restrict (w : Set.range (proj X (insert e s))) :
      Set.range (proj X s) :=
    ⟨fun i => w.val ⟨i.val, mem_insert_of_mem i.property⟩, by
      obtain ⟨x, hx⟩ := w.property
      exact ⟨x, by rw [← hx]; rfl⟩⟩
  constructor
  · apply Nat.card_le_card_of_surjective restrict
    rintro ⟨_, x, rfl⟩
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun w => (restrict w, w.val ⟨e, mem_insert_self e s⟩))
  intro v w h
  apply Subtype.ext
  funext i
  obtain ⟨i, hi⟩ := i
  rcases mem_insert.mp hi with rfl | hi
  · exact congrArg Prod.snd h
  · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨i, hi⟩

/-- Adding e preserves the rank exactly when the value at e is determined
by the values on s. In one direction the nested fibers have equal size.
In the other direction they coincide, so their sizes give equal ranks. -/
private theorem Balanced.rank_eq_iff (hQ : 1 < Fintype.card Q) (hX : Balanced r X)
    (s : Finset E) (e : E) :
    r (insert e s) = r s ↔ ∀ x y, proj X s x = proj X s y → X e x = X e y := by
  constructor
  · intro hs x y h
    have eq : fiber (proj X (insert e s)) y = fiber (proj X s) y := by
      apply eq_of_subset_of_card_le
      · exact fun _ hy => mem_fiber.mpr fun i hi =>
          mem_fiber.mp hy i (mem_insert_of_mem hi)
      · apply le_of_eq
        have count := (hX s y).trans (hX (insert e s) y).symm
        rw [hs] at count
        exact Nat.mul_right_cancel (pow_pos (by omega) _) count
    have hx : x ∈ fiber (proj X s) y := mem_fiber.mpr (proj_eq.mp h)
    rw [← eq] at hx
    exact mem_fiber.mp hx e (mem_insert_self _ _)
  · intro det
    let x := Classical.arbitrary A
    have eq : fiber (proj X (insert e s)) x = fiber (proj X s) x := by
      ext y
      simp only [mem_fiber]
      refine ⟨fun h i hi => h i (mem_insert_of_mem hi), ?_⟩
      intro h i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact det y x (proj_eq.mpr h)
      · exact h i hi
    have count := (hX (insert e s) x).trans (hX s x).symm
    rw [eq] at count
    exact Nat.pow_right_injective hQ (Nat.eq_of_mul_eq_mul_left
      (card_pos.mpr ⟨x, mem_fiber.mpr (fun _ _ => rfl)⟩) count)

/-- Uniform projections of sizes q ^ r(s) give a matroid rank function. -/
theorem Balanced.increments (hQ : 1 < Fintype.card Q) (hX : Balanced r X) : RankIncrements r := by
  classical
  constructor
  · apply Nat.pow_right_injective hQ
    dsimp only
    rw [← hX.support, pow_zero]
    have : Set.range (proj X ∅) = {proj X ∅ (Classical.arbitrary A)} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact proj_eq.mpr (by simp)
      · exact fun hw => ⟨_, (Set.mem_singleton_iff.mp hw).symm⟩
    rw [this, Nat.card_unique]
  · intro s e
    have h := insert_bounds X s e
    rw [hX.support, hX.support, ← pow_succ,
      Nat.pow_le_pow_iff_right hQ, Nat.pow_le_pow_iff_right hQ] at h
    omega
  · intro s t hst e
    rw [hX.rank_eq_iff hQ s e, hX.rank_eq_iff hQ t e]
    exact fun det x y h => det x y (proj_eq.mpr fun i hi => proj_eq.mp h i (hst hi))

end Entropic
