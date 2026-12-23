module

public import Entropic.Geometry.Values

/-!
# Triangular elimination

The ten columns are grouped into five pairs. We eliminate linear
combinations within a pair after adding arbitrary functions of earlier
pairs. Scaling the last nonzero coefficient to one gives a triangular entry.
-/

@[expose] public section

namespace Entropic

/-- A row of ten triangular entries. The tuple on a basis determines the
eight entries indexed by `I`. In the two remaining columns we use the
original coordinates. -/
structure Readings (K : Type) [Field K] where
  I : Finset (Fin 10)
  card : I.card = 8
  g : Fin 10 → Data K → K
  earlier : ∀ j x y, (∀ i : Fin 10, i < j → x i = y i) → g j x = g j y
  off : ∀ j, j ∉ I → ∀ x, g j x = 0

namespace Geometry

open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def Earlier (j : Fin 10) (g : Data K → K) : Prop :=
  ∀ x y, (∀ i, i < j → x i = y i) → g x = g y

/-- If the available values agree on two inputs, so does the function f. -/
def Known {α : Type} (H : Data K → Data K → Prop) (f : Data K → α) : Prop :=
  ∀ ⦃x y⦄, H x y → f x = f y

/-- Existence of a triangular entry in column `j`. -/
def Reads (H : Data K → Data K → Prop) (j : Fin 10) : Prop :=
  ∃ g : Data K → K, Earlier j g ∧ Known H (fun x => x j + g x)

def count (H : Data K → Data K → Prop) (l : Fin 5) : ℕ :=
  (if Reads H (idx l false) then 1 else 0) + (if Reads H (idx l true) then 1 else 0)

variable {H : Data K → Data K → Prop} {l : Fin 5}

theorem readings_of_count
    (h : 8 ≤ count H 0 + count H 1 + count H 2 + count H 3 + count H 4) :
    ∃ R : Readings K, ∀ x y, H x y → ∀ j ∈ R.I, x j + R.g j x = y j + R.g j y := by
  let J := Finset.univ.filter (Reads H)
  have enough : 8 ≤ J.card := by
    rw [show J.card = ∑ i : Fin 10, if Reads H i then 1 else 0 from
      Finset.card_filter (Reads H) Finset.univ]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [count, add_assoc] at h
    exact h
  obtain ⟨I, sub, card⟩ := Finset.exists_subset_card_eq enough
  have exists_g (j : Fin 10) : ∃ g : Data K → K, Earlier j g ∧
      (j ∈ I → Known H (fun x => x j + g x)) ∧ (j ∉ I → ∀ x, g x = 0) := by
    by_cases hj : j ∈ I
    · obtain ⟨g, hg, hk⟩ := (Finset.mem_filter.mp (sub hj)).2
      exact ⟨g, hg, fun _ => hk, fun hn => (hn hj).elim⟩
    · exact ⟨fun _ => 0, fun _ _ _ => rfl, fun ht => (hj ht).elim, fun _ _ => rfl⟩
  choose g hg hknow hoff using exists_g
  exact ⟨⟨I, card, g, hg, hoff⟩, fun _ _ he j hj => hknow j hj he⟩

/-- The available values determine f up to a function of earlier pairs. -/
def Seen (H : Data K → Data K → Prop) (l : Fin 5) (f : Data K → K) : Prop :=
  ∃ g, Earlier (idx l false) g ∧ Known H (fun x => f x + g x)

def coord (l : Fin 5) (i : Bool) (x : Data K) := x (idx l i)

theorem Known.seen {f : Data K → K} (h : Known H f) (l : Fin 5) : Seen H l f :=
  ⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ he => congrArg (· + 0) (h he)⟩

theorem Seen.read {i} (h : Seen H l (coord l i)) : Reads H (idx l i) := by
  obtain ⟨g, ear, hg⟩ := h
  exact ⟨g, fun x y e => ear x y fun j hj => e j (lt_of_lt_of_le hj
    (by cases i <;> simp [idx])), hg⟩

theorem count_ge {d : Bool → Bool} (h : ∀ i, d i = true → Seen H l (coord l i)) :
    (d false).toNat + (d true).toNat ≤ count H l := by
  unfold count
  apply Nat.add_le_add
  all_goals
    cases hd : d _ with
    | false => exact Nat.zero_le _
    | true => rw [ite_eq_left (h _ hd).read]; exact le_rfl

namespace Seen

theorem combine {f g : Data K → K} (hf : Seen H l f) (hg : Seen H l g)
    (a b : K) : Seen H l (fun x => a * f x - b * g x) := by
  obtain ⟨u, hu, hf⟩ := hf
  obtain ⟨v, hv, hg⟩ := hg
  refine ⟨fun x => a*u x - b*v x, fun x y e => by dsimp; rw [hu x y e, hv x y e], ?_⟩
  intro x y e
  linear_combination a * hf e - b * hg e

theorem divide {f : Data K → K} (hf : Seen H l f) {a : K} (ha : a ≠ 0)
    {g : Data K → K} (eq : ∀ x, f x = a * g x) : Seen H l g := by
  obtain ⟨u, hu, hf⟩ := hf
  refine ⟨fun x => u x / a, fun x y e => by dsimp; rw [hu x y e], ?_⟩
  intro x y e
  have h := hf e
  dsimp at h ⊢
  rw [eq, eq] at h
  apply mul_left_cancel₀ ha
  rwa [mul_add, mul_add, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ ha]

end Seen

def linear (c : Parameter K) (l : Fin 5) (j : Fin 3) (x : Data K) :=
  c.form j (coord l false x) (coord l true x)

variable [CharP K 2] {c : Parameter K}

theorem two_lines {j k : Fin 3} (hne : j ≠ k) (hj : Seen H l (linear c l j))
    (hk : Seen H l (linear c l k)) : ∀ i, Seen H l (coord l i) := by
  rintro (_ | _)
  · apply (hj.combine hk (c.b k) (c.b j)).divide (c.det hne)
    intro x
    unfold linear Parameter.form
    ring
  · apply (hk.combine hj (c.a j) (c.a k)).divide (c.det hne)
    intro x
    unfold linear Parameter.form
    ring

theorem one_line_coord {j : Fin 3} (hj : Seen H l (linear c l j))
    {b} (he : Seen H l (coord l b)) : ∀ i, Seen H l (coord l i) := by
  cases b <;> rintro (_ | _)
  · exact he
  · apply (hj.combine he 1 (c.a j)).divide (c.b_ne j)
    intro x
    unfold linear Parameter.form
    ring
  · apply (hj.combine he 1 (c.b j)).divide (c.a_ne j)
    intro x
    unfold linear Parameter.form
    ring
  · exact he

theorem one_line {j : Fin 3} (hj : Seen H l (linear c l j)) : Reads H (idx l true) := by
  obtain ⟨u, hu, hf⟩ := hj
  refine ⟨fun x => (c.a j * x (idx l false) + u x) / c.b j, ?_, ?_⟩
  · intro x y h
    have lt : idx l false < idx l true := by simp [idx]
    dsimp
    rw [h _ lt, hu x y (fun i hi => h i (lt_trans hi lt))]
  · intro x y e
    apply mul_left_cancel₀ (c.b_ne j)
    rw [mul_add, mul_add, mul_div_cancel₀ _ (c.b_ne j), mul_div_cancel₀ _ (c.b_ne j)]
    have h := hf e
    unfold linear Parameter.form coord at h
    linear_combination h

/-- Two distinct directions give both pivots. A single direction gives
one pivot, even if it involves both columns. -/
theorem line_count (J : Finset (Fin 3)) (d : Bool → Bool)
    (hJ : ∀ j ∈ J, Seen H l (linear c l j))
    (hd : ∀ i, d i = true → Seen H l (coord l i)) :
    min 2 (J.card + ((d false).toNat + (d true).toNat)) ≤ count H l := by
  have both (h : ∀ i, Seen H l (coord l i)) : 2 ≤ count H l :=
    count_ge (d := fun _ => true) (fun i _ => h i)
  by_cases h : 1 < J.card
  · obtain ⟨j, hj, k, hk, hne⟩ := Finset.one_lt_card.mp h
    exact le_trans (min_le_left _ _) (both (two_lines hne (hJ j hj) (hJ k hk)))
  by_cases hex : J.Nonempty
  · obtain ⟨j, hj⟩ := hex
    by_cases a : ∃ i, d i = true
    · obtain ⟨i, hi⟩ := a
      exact le_trans (min_le_left _ _) (both (one_line_coord (hJ j hj) (hd i hi)))
    · push Not at a
      rw [Bool.eq_false_iff.mpr (a false), Bool.eq_false_iff.mpr (a true), count,
        ite_eq_left (one_line (hJ j hj))]
      simp only [Bool.toNat_false]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty, zero_add]
    exact le_trans (min_le_right _ _) (count_ge hd)

end
end Geometry
end Entropic
