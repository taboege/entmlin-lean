module

public import Entropic.Geometry.Digits
public import Entropic.Configuration
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-!
# Values on the two planes and on the line joining Q₀ and Q₁

We write `Y i`, `U i` and `W i` for the values at Aᵢ, Qᵢ and W as seen
in plane i. Within each plane we add pairs with the carry defined in
`GR`. On the line through Q₀ and Q₁ we use ordinary vector addition.
The same linear forms act on the low and high digits separately.
-/

@[expose] public section
namespace Entropic
open Vertex
variable {K : Type} [Field K]

/-- The input in elimination order consists of five pairs z, w, z′, a, a′.
Each pair has one field element per plane, indexed by `false` and `true`. -/
abbrev Data (K : Type) := Fin 10 → K

def idx (l : Fin 5) (i : Bool) : Fin 10 :=
  ⟨2 * l.val + i.toNat, by cases i <;> simp <;> omega⟩

/-- Evaluation at Aᵢ gives (aᵢ, aᵢ′). -/
def Y (i : Bool) (x : Data K) : GR K := ⟨x (idx 3 i), x (idx 4 i)⟩
/-- Evaluation at Qᵢ gives (zᵢ, zᵢ′). -/
def U (i : Bool) (x : Data K) : GR K := ⟨x (idx 0 i), x (idx 2 i)⟩
/-- The two planes use the same pair (w₀, w₁) in opposite orders. -/
def W (i : Bool) (x : Data K) : GR K := ⟨x (idx 1 i), x (idx 1 (!i))⟩

/-- B and C differ from A by U and W respectively. The sum of either
pair of opposite vertices equals P. -/
def plane (i : Bool) (v : Vertex) (x : Data K) : GR K :=
  match v with
  | A => Y i x
  | B => Y i x + U i x
  | C => Y i x + W i x
  | D => Y i x + U i x + W i x
  | P => Y i x + Y i x + U i x + W i x

/-- The coefficient ω distinguishes the three new line points. -/
structure Parameter (K : Type) [Field K] where
  ω : K
  nz : ω ≠ 0
  ne : ω ≠ 1

namespace Parameter
variable (c : Parameter K)

def a (j : Fin 3) := if j = 0 then c.ω else if j = 1 then 1 else c.ω + 1
def b (j : Fin 3) := if j = 0 then 1 else if j = 1 then c.ω else c.ω + 1

def form (j : Fin 3) (u v : K) : K := c.a j * u + c.b j * v
def line (j : Fin 3) (x : Data K) : K × K :=
  (c.form j (x (idx 0 false)) (x (idx 0 true)), c.form j (x (idx 2 false)) (x (idx 2 true)))

def f : E → Data K → K × K
  | .inl (i, v), x => (plane i v x).pair
  | .inr j, x => c.line j x

theorem sum (x : Data K) : c.f (G 2) x = c.f (G 0) x + c.f (G 1) x := by
  change c.line 2 x = c.line 0 x + c.line 1 x
  ext <;> norm_num [line, form, a, b] <;> ring

variable [CharP K 2]

theorem a_ne (j : Fin 3) : c.a j ≠ 0 := by
  have h : c.ω + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp c.ne
  fin_cases j <;> simp [a, c.nz, h]

theorem b_ne (j : Fin 3) : c.b j ≠ 0 := by
  have h : c.ω + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp c.ne
  fin_cases j <;> simp [b, c.nz, h]

theorem det {j k : Fin 3} (h : j ≠ k) : c.a j * c.b k - c.a k * c.b j ≠ 0 := by
  have p : c.ω + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp c.ne
  have m : c.ω - 1 ≠ 0 := sub_ne_zero.mpr c.ne
  have pn := mul_ne_zero p m
  have np := neg_ne_zero.mpr pn
  fin_cases j <;> fin_cases k <;> first | exact False.elim (h rfl) |
    (simp only [a, b, Fin.reduceFinMk, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
     first | convert pn using 1; ring1 | convert np using 1; ring1)

theorem independent {j k : Fin 3} (h : j ≠ k) {u v u' v' : K}
    (hj : c.form j u v = c.form j u' v') (hk : c.form k u v = c.form k u' v') :
    u = u' ∧ v = v' := by
  unfold form at hj hk
  constructor <;> apply mul_left_cancel₀ (c.det h)
  · linear_combination c.b k * hj - c.b j * hk
  · linear_combination c.a j * hk - c.a k * hj

theorem line_pair {j k : Fin 3} (h : j ≠ k) {x y : Data K}
    (hj : c.line j x = c.line j y) (hk : c.line k x = c.line k y) :
    ∀ i, U i x = U i y := by
  obtain ⟨p, q⟩ := c.independent h (congrArg Prod.fst hj) (congrArg Prod.fst hk)
  obtain ⟨r, s⟩ := c.independent h (congrArg Prod.snd hj) (congrArg Prod.snd hk)
  rintro (_ | _)
  · exact GR.ext p r
  · exact GR.ext q s

end Parameter

variable [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)]

/-- The two lines through P determine the same value. -/
theorem plane_sum (i : Bool) (x : Data K) :
    plane i A x + plane i D x = plane i P x ∧
    plane i B x + plane i C x = plane i P x := by
  constructor <;> simp only [plane] <;> abel

theorem plane_Q (i b : Bool) (x : Data K) :
    plane i (q1 b) x - plane i (q0 b) x = U i x := by
  cases b <;> simp only [q0, q1, Bool.false_eq_true, ↓reduceIte, plane] <;> abel

theorem plane_W (i b : Bool) (x : Data K) :
    plane i (w1 b) x - plane i (w0 b) x = W i x := by
  cases b <;> simp only [w0, w1, Bool.false_eq_true, ↓reduceIte, plane] <;> abel

/-- The second digit at P contains the low digit at A. -/
theorem at_P (i : Bool) (x : Data K) :
    plane i P x = ⟨x (idx 1 i) + x (idx 0 i),
      x (idx 3 i) + x (idx 2 i) + x (idx 1 (!i)) + (x (idx 0 i) * x (idx 1 i))^2⟩ := by
  simp only [plane, GR.twice]
  ext <;> simp [Y, U, W, add_comm]

end Entropic
