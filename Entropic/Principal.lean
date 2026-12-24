module

public import Entropic.Truncation
public import Entropic.Fano

/-!
# Principal extension and truncation on the thirteen points of E

We adjoin the four affine coordinates to the original law. Their pairwise
sums are values on the common line. The extra variable Z depends only on
the thirteen coordinates in E, so conditioning on Z leaves the independent
translation uniform. The theorem `conditioned_balanced` gives the projection
counts used in the construction of the matroid.

The remaining theorems identify the entropy functions. Adjoining Z gives
the principal extension on E. Restricting to any fiber of Z gives the
corresponding truncation and reduces the total entropy from six letters to five.
-/

@[expose] public section

namespace Entropic
open Finset Function

def flat : Finset Point := (univ : Finset E).disjSum (∅ : Finset Fano.Index)

variable {K : Type} {n : ℕ}

private theorem input_card [Fintype K] :
    Fintype.card (Input K n) = Fintype.card (Letter K n) ^ 5 := by
  simp only [Input, Data, Letter, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ← sq, ← pow_mul]
  congr 1
  omega

variable [Field K] (c : Parameter K)

def original : Point → Input K n × Letter K n → Letter K n := Fano.extend G (values c)

private theorem line (x : Input K n) :
    values c (G 2) x = values c (G 0) x + values c (G 1) x := by
  funext i
  exact c.sum _

private theorem two [CharP K 2] (q : Letter K n) : q + q = 0 := by
  funext i
  exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)

variable [Fintype K] [CharP K 2] [Fact (Fintype.card K = 4)]

private theorem old_entropy :
    entropy (proj (values (n := n) c) univ) = 5 * Real.log (Fintype.card (Letter K n)) := by
  have single (x : Input K n) : fiber (proj (values c) univ) x = {x} := by
    ext y
    simp [fiber, (full c).eq_iff]
  simpa using entropy_eq_of_balance (proj (values (n := n) c) univ)
    (Fintype.card (Letter K n)) 5 (fun x => by rw [single, card_singleton, one_mul, input_card])

theorem original_entropy :
    entropy (proj (original (n := n) c) univ) = 6 * Real.log (Fintype.card (Letter K n)) := by
  rw [original, Fano.entropy_eq G two (line c), toLeft_univ, toRight_univ,
    union_eq_left.mpr (subset_univ _), old_entropy, ite_eq_right univ_nonempty.ne_empty]
  ring

variable [DecidableEq K] (hn : 0 < n) (Z : Input K n → Extra K n)
  (bij : ∀ B : Basis, Bijective fun x => (proj (values c) B.val x, Z x))

/-- The restriction keeps the independent affine letter. -/
def conditioned (z : Extra K n) (p : Point) (x : {u // Z u = z} × Letter K n) :=
  original c p (x.1.val, x.2)

omit [CharP K 2] [Fact (Fintype.card K = 4)] in
/-- Fixing a projection and Z amounts to fixing the same projection
inside one fiber of Z. Forgetting the proof of fiber membership is a bijection. -/
private theorem joint_fiber_card (s : Finset Point)
    (x : Input K n × Letter K n) :
    let z := Z x.1
    let x' : {u // Z u = z} × Letter K n := (⟨x.1, rfl⟩, x.2)
    (fiber (proj (conditioned c Z z) s) x').card =
      (fiber (fun y => (proj (original c) s y, Z y.1)) x).card := by
  dsimp only
  apply card_bij (fun y _ => (y.1.val, y.2))
  · intro y hy
    simp only [fiber, mem_filter, mem_univ, true_and] at hy ⊢
    exact Prod.ext hy y.1.property
  · intro y _ w _ e
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · intro y hy
    simp only [fiber, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hy ⊢
    exact ⟨(⟨y.1, hy.2⟩, y.2), hy.1, rfl⟩

include hn bij

theorem conditioned_balanced (z : Extra K n) :
    Fintype.card ({u // Z u = z} × Letter K n) = Fintype.card (Letter K n) ^ 5 ∧
    Balanced rankM (conditioned c Z z) := by
  obtain ⟨size, law⟩ := truncate c hn Z bij z
  have eq : conditioned c Z z =
      Fano.extend G (fun e (x : {u // Z u = z}) => values c e x.val) := by
    funext p x
    cases p <;> rfl
  rw [eq]
  exact ⟨by rw [Fintype.card_prod, size, pow_succ _ 4],
    Fano.represents G two (fun x => line c x.val) law⟩

/-- The principal truncation formula for every subset of the seventeen points. -/
theorem principal_truncation (s : Finset Point) :
    let h := fun t => entropy (proj (original (n := n) c) t)
    min (h s) (h (s ∪ flat) - Real.log (Fintype.card (Letter K n))) =
      rankM s * Real.log (Fintype.card (Letter K n)) := by
  dsimp only [original]
  rw [Fano.entropy_eq G two (line c), Fano.entropy_eq G two (line c) (s ∪ flat)]
  have old : (s ∪ flat).toLeft ∪ Fano.sums G (s ∪ flat).toRight = univ := by
    rw [toLeft_union, flat, toLeft_disjSum, union_eq_right.mpr (subset_univ _),
      union_eq_left.mpr (subset_univ _)]
  have right : (s ∪ flat).toRight = s.toRight := by
    rw [toRight_union, flat, toRight_disjSum, union_empty]
  have red (a : ℝ) : 5 * a - a = 4 * a := by ring
  rw [old, old_entropy c, right, add_sub_right_comm, min_add_add_right, red,
    capped_entropy c hn Z bij, rankM, Fano.rank]
  by_cases h : s.toRight = ∅
  · simp [h, Fano.sums]
  · simp [h, add_mul, add_comm]

/-- Every value of Z gives the same entropy function after conditioning. -/
theorem conditioned_entropy (z : Extra K n) (s : Finset Point) :
    let h := fun t => entropy (proj (original (n := n) c) t)
    entropy (proj (conditioned c Z z) s) =
      min (h s) (h (s ∪ flat) - Real.log (Fintype.card (Letter K n))) := by
  obtain ⟨size, law⟩ := conditioned_balanced c hn Z bij z
  have : Nonempty ({u // Z u = z} × Letter K n) :=
    Fintype.card_pos_iff.mp (by rw [size]; positivity)
  exact (law.entropy_eq s).trans (principal_truncation c hn Z bij s).symm

/-- Adjoining Z realizes the principal extension. Its joint entropy with a
set of points is the smaller of two bounds, obtained by adjoining one
letter or by adjoining the whole flat. -/
theorem principal_extension (s : Finset Point) :
    let h := fun t => entropy (proj (original (n := n) c) t)
    entropy (fun x => (proj (original c) s x, Z x.1)) =
      min (h s + Real.log (Fintype.card (Letter K n))) (h (s ∪ flat)) := by
  let g := fun x => (proj (original c) s x, Z x.1)
  have count (x : Input K n × Letter K n) :
      (fiber g x).card * Fintype.card (Letter K n) ^ (rankM s + 1) =
        Fintype.card (Input K n × Letter K n) := by
    let z := Z x.1
    let x' : {u // Z u = z} × Letter K n := (⟨x.1, rfl⟩, x.2)
    obtain ⟨size, law⟩ := conditioned_balanced c hn Z bij z
    unfold g
    rw [← joint_fiber_card c Z s x, pow_succ, ← mul_assoc, law s x', size,
      Fintype.card_prod, input_card]
  dsimp only
  rw [entropy_eq_of_balance g _ _ count, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    ← principal_truncation c hn Z bij s, ← min_add_add_right, sub_add_cancel]

end Entropic
