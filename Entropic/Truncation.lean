module

public import Entropic.Bases
public import Entropic.Pivots
public import Entropic.Geometry.Determination

/-!
# A common fiber of the principal extension

The input has ten field symbols per copy. Any basis gives eight and the
additional variable gives two. Simultaneous recovery and equality of the
cardinalities make every such pair of projections a bijection. Conditioning
on any value of the additional variable realizes the rank-four truncation.
-/

@[expose] public section

namespace Entropic
open Finset Function

abbrev Input (K : Type) (n : ℕ) := Fin n → Data K
abbrev Letter (K : Type) (n : ℕ) := Fin n → K × K
abbrev Extra (K : Type) (n : ℕ) := Fin n → Fin 2 → K

variable {K : Type} [Field K] [Fintype K] [CharP K 2] [hc : Fact (Fintype.card K = 4)]
  (c : Parameter K) {n : ℕ}

def values (e : E) (x : Input K n) : Letter K n := fun t => c.f e (x t)

/-- Before truncation the vertices recover all five pairs of digits.
Within each plane the differences B − A and C − A give Q and W. -/
theorem full : Injective (proj (values (n := n) c) univ) := by
  intro x y h
  funext t j
  have same (i v) : plane i v (x t) = plane i v (y t) :=
    GR.pair_injective (congrFun (proj_eq.mp h (pt i v) (mem_univ _)) t)
  have paired : ∀ j : Fin 10, ∃ l i, idx l i = j := by decide
  obtain ⟨l, i, rfl⟩ := paired j
  have a : Y i (x t) = Y i (y t) := same i .A
  have q : U i (x t) = U i (y t) := by
    rw [← plane_Q i false, ← plane_Q i false, same, same]
  have w : W i (x t) = W i (y t) := by
    rw [← plane_W i false, ← plane_W i false, same, same]
  fin_cases l
  · exact congrArg GR.lo q
  · exact congrArg GR.lo w
  · exact congrArg GR.hi q
  · exact congrArg GR.lo a
  · exact congrArg GR.hi a

theorem completion :
    ∃ (n : ℕ) (_ : 0 < n) (Z : Input K n → Extra K n),
      ∀ B : Basis, Bijective fun x => (proj (values c) B.val x, Z x) := by
  obtain ⟨n, hn, Z, recover⟩ := complete_bases c
  refine ⟨n, hn, Z, fun B => (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro x y h
    have p : proj (values c) B.val x = proj (values c) B.val y := congrArg Prod.fst h
    exact recover B x y (congrArg Prod.snd h) fun e he => congrFun (proj_eq.mp p e he)
  · simp only [Input, Data, Letter, Extra, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, B.property.2, ← sq, ← pow_mul, ← pow_add]
    congr 1
    omega

/-- On a fiber of the second projection the first projection is a bijection. -/
theorem restrict_bijective {A B C : Type} {f : A → B} {g : A → C}
    (bij : Bijective fun x => (f x, g x)) (z : C) :
    Bijective fun x : {x // g x = z} => f x.val := by
  constructor
  · intro x y e
    exact Subtype.ext (bij.injective (Prod.ext e (x.property.trans y.property.symm)))
  · intro b
    obtain ⟨a, h⟩ := bij.surjective (b, z)
    exact ⟨⟨a, congrArg Prod.snd h⟩, congrArg Prod.fst h⟩

omit [Field K] [CharP K 2] in
theorem alphabet_size (n : ℕ) : Fintype.card (Letter K n) = 16 ^ n := by
  simp [Letter, hc.out]

theorem values_det {A : Type} (u : A → Input K n) :
    Determines (fun e a => values c e (u a)) := by
  intro t ht e he x y h
  funext i
  exact determination c ht e he _ _ fun j hj ne => congrFun (h j hj ne) i

theorem truncate [DecidableEq K] (hn : 0 < n) (Z : Input K n → Extra K n)
    (bij : ∀ B : Basis, Bijective fun x => (proj (values c) B.val x, Z x)) (z : Extra K n) :
    Fintype.card {x // Z x = z} = Fintype.card (Letter K n) ^ 4 ∧
    Balanced rankN (fun e (x : {x // Z x = z}) => values c e x.val) := by
  let X := fun e (x : {x // Z x = z}) => values c e x.val
  have onBasis (B : Basis) : Bijective (proj X B.val) := restrict_bijective (bij B) z
  have size : Fintype.card {x // Z x = z} = Fintype.card (Letter K n) ^ 4 := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (onBasis firstBasis))]
    rw [Fintype.card_fun, Fintype.card_coe, firstBasis.property.2]
  refine ⟨size, balance X ?_ size (values_det c Subtype.val) (fun B => (onBasis B).injective)⟩
  · rw [alphabet_size]
    exact Nat.one_lt_pow hn.ne' (by decide)

/-- Capping the original entropy at four letters gives precisely the rank of N. -/
theorem capped_entropy [DecidableEq K] (hn : 0 < n)
    (Z : Input K n → Extra K n)
    (bij : ∀ B : Basis, Bijective fun x => (proj (values c) B.val x, Z x)) (s : Finset E) :
    min (entropy (proj (values (n := n) c) s)) (4 * Real.log (Fintype.card (Letter K n))) =
      rankN s * Real.log (Fintype.card (Letter K n)) := by
  obtain ⟨I, sub, hi, hr⟩ := rankN_spec s
  let X := fun e (x : {x // Z x = 0}) => values c e x.val
  have hq : 1 < Fintype.card (Letter K n) := by
    rw [alphabet_size]
    exact Nat.one_lt_pow hn.ne' (by decide)
  obtain ⟨B, hIB⟩ := extend_free X hq (truncate c hn Z bij 0).1 (values_det c Subtype.val)
    (fun B => (restrict_bijective (bij B) 0).injective) hi
  have uniform := entropy_eq_of_balance _ _ _ (balance_subset (values c) hIB Z (bij B))
  rw [← hr, ← uniform]
  refine le_antisymm ?_ (le_min (entropy_mono ?_) ?_)
  · rcases lt_or_eq_of_le hi.1 with short | eq
    · apply (min_le_left _ _).trans
      exact entropy_mono fun _ _ => complete_short _ (values_det c id) sub hi hr short
    · rw [uniform, eq, Nat.cast_ofNat]
      exact min_le_right _ _
  · exact fun _ _ h => proj_eq.mpr fun i hI => proj_eq.mp h i (sub hI)
  · rw [uniform]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.1)
      (Real.log_nonneg (by exact_mod_cast hq.le))

end Entropic
