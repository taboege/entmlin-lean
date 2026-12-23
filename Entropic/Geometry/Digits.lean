module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

/-!
# The two digits of a ring value

Only the additive group of the Galois ring enters the construction. For the
four-element residue field, squaring computes the square root in the carry.
The map `pair` forgets the group law. The line through the diagonal points
uses ordinary addition on pairs instead.
-/

@[expose] public section

namespace Entropic

@[ext]
structure GR (K : Type) where
  lo : K
  hi : K

namespace GR

variable {K : Type}

def pair (a : GR K) : K × K := (a.lo, a.hi)

theorem pair_injective : Function.Injective (pair (K := K)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa [pair] using h

variable [Field K]

instance : Zero (GR K) := ⟨⟨0, 0⟩⟩
instance : Add (GR K) := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi + (a.lo * b.lo)^2⟩⟩
instance : Neg (GR K) := ⟨fun a => ⟨a.lo, a.hi + a.lo⟩⟩

@[simp] theorem lo_add (x y : GR K) : (x + y).lo = x.lo + y.lo := rfl
@[simp] theorem hi_add (x y : GR K) : (x + y).hi = x.hi + y.hi + (x.lo * y.lo)^2 := rfl
@[simp] theorem lo_neg (x : GR K) : (-x).lo = x.lo := rfl
@[simp] theorem hi_neg (x : GR K) : (-x).hi = x.hi + x.lo := rfl

variable [CharP K 2] [Fintype K] [hc : Fact (Fintype.card K = 4)]

omit [CharP K 2] in
theorem root_sq (x : K) : (x * x)^2 = x := by
  rw [← sq, ← pow_mul, show 2 * 2 = Fintype.card K from hc.out.symm, FiniteField.pow_card]

instance : AddCommGroup (GR K) where
  __ := AddGroup.ofLeftAxioms
    (by
      intro a b c
      ext <;> simp only [lo_add, hi_add, add_mul, mul_add, add_pow_char _ _ 2] <;> ring)
    (by
      intro a
      change (mk 0 0 : GR K) + a = a
      ext <;> simp)
    (by
      intro a
      change -a + a = mk 0 0
      ext <;> simp [root_sq, CharTwo.add_self_eq_zero]
      rw [add_assoc, CharTwo.add_self_eq_zero])
  add_comm a b := by ext <;> simp [add_comm, mul_comm]

theorem twice (x : GR K) : x + x = mk 0 x.lo := by
  ext <;> simp [CharTwo.add_self_eq_zero, root_sq]

end GR
end Entropic
