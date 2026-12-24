module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity

/-!
# Uniform finite probability spaces

A joint value on a set of labels is a function on that set. For an almost
affine code we prove equal fiber sizes as well as the number of distinct
joint values. This identifies the actual Shannon entropy of every marginal.
-/

@[expose] public section

namespace Entropic

open Finset
open scoped Classical
noncomputable section

variable {ι Ω Q : Type}

def proj (X : ι → Ω → Q) (s : Finset ι) (x : Ω) : ↥s → Q := fun i => X i x

theorem proj_eq {X : ι → Ω → Q} {s : Finset ι} {x y : Ω} :
    proj X s x = proj X s y ↔ ∀ i ∈ s, X i x = X i y :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

variable [Fintype Ω]

def fiber {α : Type} (f : Ω → α) (x : Ω) : Finset Ω := univ.filter fun y => f y = f x

theorem mem_fiber {X : ι → Ω → Q} {s : Finset ι} {x y : Ω} :
    y ∈ fiber (proj X s) x ↔ ∀ i ∈ s, X i y = X i x := by
  simp [fiber, proj_eq]

/-- The fibers of one component of a bijection are copies of the other factor. -/
theorem fiber_size {A B : Type} [Fintype B] (f : Ω → A) (g : Ω → B)
    (h : Function.Bijective fun x => (f x, g x)) (x : Ω) :
    (fiber f x).card = Fintype.card B := by
  rw [← card_univ]
  apply card_bij (fun y _ => g y)
  · simp
  · exact fun y hy z hz e => h.injective (Prod.ext
      ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e)
  · intro b _
    obtain ⟨a, ha⟩ := h.surjective (f x, b)
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst ha⟩, congrArg Prod.snd ha⟩

/-- Shannon entropy in nats, evaluated by averaging the surprisal of a uniform sample. -/
def entropy {α : Type} (f : Ω → α) : ℝ :=
  (∑ x, Real.log ((Fintype.card Ω : ℝ) / (fiber f x).card)) / Fintype.card Ω

/-- Deterministic postprocessing cannot increase entropy. -/
theorem entropy_mono {Ω A B : Type} [Fintype Ω] [Nonempty Ω]
    {f : Ω → A} {g : Ω → B} (h : ∀ ⦃x y⦄, g x = g y → f x = f y) :
    entropy f ≤ entropy g := by
  classical
  unfold entropy
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have sub : fiber g x ⊆ fiber f x :=
    fun y hy => mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hy).2⟩
  have pos : 0 < (fiber g x).card := card_pos.mpr ⟨x, by simp [fiber]⟩
  have pos' := pos.trans_le (card_le_card sub)
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast card_le_card sub)

variable [Fintype Q] {r : Finset ι → ℕ} {X : ι → Ω → Q}

/-- For a uniform input, every value attained on s has probability
1 / q ^ r(s), where q is the size of the alphabet Q. -/
def Balanced (r : Finset ι → ℕ) (X : ι → Ω → Q) : Prop :=
  ∀ s x, (fiber (proj X s) x).card * Fintype.card Q ^ r s = Fintype.card Ω

variable [Nonempty Ω]

theorem entropy_eq_of_balance {A : Type} (f : Ω → A) (q k : ℕ)
    (h : ∀ x, (fiber f x).card * q ^ k = Fintype.card Ω) :
    entropy f = k * Real.log q := by
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  have term (x : Ω) : Real.log ((Fintype.card Ω : ℝ) / (fiber f x).card) =
      k * Real.log q := by
    have hc : ((fiber f x).card : ℝ) * (q : ℝ) ^ k =
        Fintype.card Ω := by exact_mod_cast h x
    have hn : ((fiber f x).card : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hc
      exact hΩ hc.symm
    rw [← hc, mul_div_cancel_left₀ _ hn, Real.log_pow]
  simp [entropy, term, hΩ]

theorem Balanced.entropy_eq (h : Balanced r X) (s : Finset ι) :
    entropy (proj X s) = r s * Real.log (Fintype.card Q) :=
  entropy_eq_of_balance _ _ _ (h s)

theorem Balanced.support (h : Balanced r X) (s : Finset ι) :
    Nat.card (Set.range (proj X s)) = Fintype.card Q ^ r s := by
  let f := proj X s
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_range]
  apply Nat.mul_right_cancel (Fintype.card_pos (α := Ω))
  calc
    (univ.image f).card * Fintype.card Ω = ∑ _ ∈ univ.image f, Fintype.card Ω := by simp
    _ = ∑ v ∈ univ.image f, Fintype.card Q ^ r s * (univ.filter fun x => f x = v).card := by
      refine sum_congr rfl ?_
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      rw [mul_comm]
      have he : (univ.filter fun x => f x = f a) = fiber (proj X s) a := by
        ext y
        simp [f, fiber]
      rw [he, h]
    _ = _ := by rw [← Finset.mul_sum, ← card_eq_sum_card_image, card_univ]

end
end Entropic
