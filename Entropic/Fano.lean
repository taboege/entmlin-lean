module

public import Entropic.Law
public import Entropic.Configuration

/-!
# The affine quadrangle

An extra uniform letter translates all four points. Once a projection contains
an affine point, its value determines the translation for each original sample.
The remaining affine points then prescribe precisely the sums on the common line.
-/

@[expose] public section

namespace Entropic.Fano

open Finset
open scoped Classical
variable {E A Q : Type} [AddCommGroup Q] (G : Fin 3 → E) {X : E → A → Q}

def shift (X : E → A → Q) (u : Index) (a : A) :=
  (if u.1 = 0 then 0 else X (G 0) a) + (if u.2 = 0 then 0 else X (G 1) a)

/-- Translate the four shifts by the last coordinate of the sample. -/
def extend (X : E → A → Q) : E ⊕ Index → A × Q → Q
  | .inl e, x => X e x.1
  | .inr u, x => x.2 + shift G X u x.1

variable (two : ∀ q : Q, q + q = 0)
    (xg : ∀ a, X (G 2) a = X (G 0) a + X (G 1) a)
include two xg

private theorem line {u v : Index} (huv : u ≠ v) (x : A × Q) :
    extend G X (.inr u) x + extend G X (.inr v) x = X (G (label (u + v))) x.1 := by
  have xor (i j : ZMod 2) (q : Q) :
      (if i = 0 then 0 else q) + (if j = 0 then 0 else q) =
        (if i + j = 0 then 0 else q) := by
    have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;>
      simp [two, show (1 : ZMod 2) + 1 = 0 by decide]
  have nz : (u + v).1 ≠ 0 ∨ (u + v).2 ≠ 0 :=
    (show ∀ a b : Index, a ≠ b → (a + b).1 ≠ 0 ∨ (a + b).2 ≠ 0 by decide) _ _ huv
  simp only [extend, shift, label, Prod.fst_add, Prod.snd_add] at nz ⊢
  rw [add_add_add_comm, two, zero_add, add_add_add_comm, xor, xor]
  by_cases h : u.1 + v.1 = 0
  · simp [h, nz.resolve_left (not_not.mpr h)]
  by_cases k : u.2 + v.2 = 0 <;> simp [h, k, xg]

variable [DecidableEq E] [Fintype A] [Fintype Q]

/-- The fiber is the graph of the translation required by the point `u`. -/
private theorem graph {S : Finset (E ⊕ Index)} {u : Index} (hu : u ∈ S.toRight)
    (x : A × Q) :
    fiber (proj (extend G X) S) x =
      (fiber (proj X (S.toLeft ∪ sums G S.toRight)) x.1).image
        (fun a => (a, extend G X (.inr u) x - shift G X u a)) := by
  ext y
  rw [mem_fiber, mem_image]
  constructor
  · intro h
    refine ⟨y.1, mem_fiber.mpr ?_, Prod.ext rfl ?_⟩
    · intro e he
      rcases mem_union.mp he with he | he
      · exact h _ (mem_toLeft.mp he)
      obtain ⟨v, hv, w, hw, hvw, rfl⟩ := mem_sums.mp he
      rw [← line G two xg hvw y, ← line G two xg hvw x,
        h _ (mem_toRight.mp hv), h _ (mem_toRight.mp hw)]
    · exact sub_eq_iff_eq_add.mpr (h _ (mem_toRight.mp hu)).symm
  · rintro ⟨a, ha, rfl⟩ (e | v) hv
    · exact mem_fiber.mp ha e (mem_union_left _ (mem_toLeft.mpr hv))
    let z := (a, extend G X (.inr u) x - shift G X u a)
    have eq : extend G X (.inr u) z = extend G X (.inr u) x := sub_add_cancel _ _
    by_cases huv : u = v
    · exact huv ▸ eq
    apply add_left_cancel (a := extend G X (.inr u) z)
    rw [line G two xg huv, eq, line G two xg huv]
    exact mem_fiber.mp ha _ (mem_union_right _ (mem_sums.mpr
      ⟨u, hu, v, mem_toRight.mpr hv, huv, rfl⟩))

/-- With no affine point the last letter is free. Otherwise it is uniquely determined. -/
theorem fiber_card (S : Finset (E ⊕ Index)) (x : A × Q) :
    (fiber (proj (extend G X) S) x).card =
      (fiber (proj X (S.toLeft ∪ sums G S.toRight)) x.1).card *
        (if S.toRight = ∅ then Fintype.card Q else 1) := by
  by_cases hempty : S.toRight = ∅
  · have eq : fiber (proj (extend G X) S) x = fiber (proj X S.toLeft) x.1 ×ˢ univ := by
      ext y
      simp only [mem_product, mem_univ, and_true, mem_fiber]
      constructor
      · exact fun h i hi => h _ (mem_toLeft.mp hi)
      rintro h (e | v) hv
      · exact h _ (mem_toLeft.mpr hv)
      have : v ∈ S.toRight := mem_toRight.mpr hv
      simp [hempty] at this
    have hs : S.toLeft ∪ sums G S.toRight = S.toLeft := by simp [hempty, sums]
    rw [eq, card_product, card_univ, hs, ite_eq_left hempty]
  · obtain ⟨u, hu⟩ := S.toRight.eq_empty_or_nonempty.resolve_left hempty
    rw [graph G two xg hu, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      ite_eq_right hempty, mul_one]

/-- Translating by one uniform letter adds its entropy to each projection
meeting the affine quadrangle. No uniformity of the old projections is required. -/
theorem entropy_eq [Nonempty A] (S : Finset (E ⊕ Index)) :
    entropy (proj (extend G X) S) = entropy (proj X (S.toLeft ∪ sums G S.toRight)) +
      if S.toRight = ∅ then 0 else Real.log (Fintype.card Q) := by
  let f := proj X (S.toLeft ∪ sums G S.toRight)
  have hq : (Fintype.card Q : ℝ) ≠ 0 := by positivity
  have ha : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have term (a : A) (q : Q) :
      Real.log ((Fintype.card (A × Q) : ℝ) / (fiber (proj (extend G X) S) (a, q)).card) =
        Real.log ((Fintype.card A : ℝ) / (fiber f a).card) +
          if S.toRight = ∅ then 0 else Real.log (Fintype.card Q) := by
    rw [fiber_card G two xg, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    change Real.log (_ / ((fiber f a).card * _)) = _
    split
    · rw [mul_div_mul_right _ _ hq, add_zero]
    · have hf : 0 < (fiber f a).card := card_pos.mpr ⟨a, by simp [fiber]⟩
      rw [Nat.cast_one, mul_one, mul_div_right_comm, Real.log_mul (by positivity) hq]
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [term, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card A : ℝ) (Fintype.card Q : ℝ),
    mul_div_mul_left _ _ hq, add_div, mul_div_cancel_left₀ _ ha]

/-- A balanced law extends to the rank function of the full configuration. -/
theorem represents {r : Finset E → ℕ} (hX : Balanced r X) :
    Balanced (rank r G) (extend G X) := by
  intro S x
  rw [fiber_card G two xg, Fintype.card_prod, rank]
  by_cases h : S.toRight = ∅
  · have eq : S.toLeft ∪ sums G S.toRight = S.toLeft := by simp [h, sums]
    rw [eq, ite_eq_left h, ite_eq_left h, mul_right_comm, hX]
  · rw [ite_eq_right h, ite_eq_right h, mul_one, pow_add, pow_one, ← mul_assoc, mul_right_comm, hX]

end Entropic.Fano
