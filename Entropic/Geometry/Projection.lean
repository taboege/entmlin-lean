module

public import Entropic.Geometry.Planes
public import Entropic.Geometry.Elimination

/-!
# Recovering differences and triangular expressions

Within a plane the differences of opposite vertices have the form W ± U.
The value at W in either plane determines the value in the other by
exchange of digits. Once W is known, each such difference determines U.
-/

@[expose] public section

namespace Entropic.Geometry
open Vertex
variable {K : Type} [Field K] [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)]
  {s : Finset E} {c : Parameter K} {i : Bool} {d : Shape}

def agree (c : Parameter K) (s : Finset E) (x y : Data K) :=
  ∀ e ∈ s, c.f e x = c.f e y

omit [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)] in
theorem known_pt {v} (h : v ∈ vertices s i) : Known (agree c s) (plane i v) :=
  fun _ _ e => GR.pair_injective (e _ (mem_vertices.mp h))

/-- P is the sum of two opposite vertices. -/
private def opposite : Vertex → Vertex
  | A => D
  | B => C
  | C => B
  | D => A
  | P => P

private theorem known_opposite (hp : P ∈ vertices s i) {v} (hv : v ∈ vertices s i)
    (h : v ≠ P) : Known (agree c s) (plane i (opposite v)) := by
  have eq (x : Data K) : plane i (opposite v) x + plane i v x = plane i P x := by
    obtain ⟨h₁, h₂⟩ := plane_sum i x
    cases v
    · exact (add_comm _ _).trans h₁
    · exact (add_comm _ _).trans h₂
    · exact h₂
    · exact h₁
    · contradiction
  intro x y he
  apply add_right_cancel (b := plane i v x)
  rw [eq, known_pt hp he, known_pt hv he, eq]

private theorem q_edge {b} (h₀ : Known (agree c s) (plane i (q0 b)))
    (h₁ : Known (agree c s) (plane i (q1 b))) : Known (agree c s) (U i) := by
  intro x y e
  rw [← plane_Q i b x, ← plane_Q i b y, h₀ e, h₁ e]

private theorem w_edge {b} (h₀ : Known (agree c s) (plane i (w0 b)))
    (h₁ : Known (agree c s) (plane i (w1 b))) : Known (agree c s) (W i) := by
  intro x y e
  rw [← plane_W i b x, ← plane_W i b y, h₀ e, h₁ e]

theorem Fits.knownQ (h : Fits (vertices s i) d) (hq : d.qDiff = true) :
    Known (agree c s) (U i) := by
  rcases h.alongQ hq with ⟨b, h₀, h₁⟩ | ⟨hp, b, h₀, h₁⟩
  · exact q_edge (b := b) (known_pt h₀) (known_pt h₁)
  · cases b
    · exact q_edge (b := false) (known_pt h₀) (known_opposite hp h₁ (by decide))
    · exact q_edge (b := false) (known_opposite hp h₁ (by decide)) (known_pt h₀)

theorem Fits.knownW (h : Fits (vertices s i) d) (hw : d.wDiff = true) :
    Known (agree c s) (W i) := by
  rcases h.alongW hw with ⟨b, h₀, h₁⟩ | ⟨hp, b, h₀, h₁⟩
  · exact w_edge (b := b) (known_pt h₀) (known_pt h₁)
  · cases b
    · exact w_edge (b := false) (known_pt h₀) (known_opposite hp h₁ (by decide))
    · exact w_edge (b := false) (known_opposite hp h₁ (by decide)) (known_pt h₀)

/-- The differences D − A and C − B in the two-digit group. -/
def signedDiff (i neg : Bool) (x : Data K) :=
  W i x + (if neg then -U i x else U i x)

theorem Fits.knownR (h : Fits (vertices s i) d) (hr : d.rDiff = true) :
    ∃ neg, Known (agree c s) (signedDiff i neg) := by
  have ad (a : Known (agree c s) (plane i A)) (b : Known (agree c s) (plane i D)) :
      Known (agree c s) (signedDiff i false) := by
    have eq (x : Data K) : signedDiff i false x = plane i D x - plane i A x := by
      simp [plane, signedDiff]
      abel
    intro x y e
    rw [eq, eq, a e, b e]
  have bc (a : Known (agree c s) (plane i B)) (b : Known (agree c s) (plane i C)) :
      Known (agree c s) (signedDiff i true) := by
    have eq (x : Data K) : signedDiff i true x = plane i C x - plane i B x := by
      simp [plane, signedDiff, sub_eq_add_neg]
      abel
    intro x y e
    rw [eq, eq, a e, b e]
  rcases h.diagonal hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨hp, v, hv, hn⟩
  · exact ⟨false, ad (known_pt a) (known_pt b)⟩
  · exact ⟨true, bc (known_pt a) (known_pt b)⟩
  · have ht := known_opposite (c := c) hp hv hn
    cases v
    · exact ⟨false, ad (known_pt hv) ht⟩
    · exact ⟨true, bc (known_pt hv) ht⟩
    · exact ⟨true, bc ht (known_pt hv)⟩
    · exact ⟨false, ad ht (known_pt hv)⟩
    · contradiction

variable {H : Data K → Data K → Prop}

omit [Field K] [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)] in
theorem exchange (hw : Known H (W i)) (j : Bool) : Known H (W j) := by
  intro x y e
  have lo := congrArg GR.lo (hw e)
  have hi := congrArg GR.hi (hw e)
  cases i <;> cases j <;> first | exact GR.ext lo hi | exact GR.ext hi lo

theorem from_W {b} (hr : Known H (signedDiff i b)) (hw : Known H (W i)) :
    Known H (U i) := by
  intro x y e
  have eq := hr e
  unfold signedDiff at eq
  rw [hw e] at eq
  cases b <;> simpa using eq

theorem to_W {b} (hr : Known H (signedDiff i b)) (hu : Known H (U i)) :
    Known H (W i) := by
  intro x y e
  have eq := hr e
  unfold signedDiff at eq
  rw [hu e] at eq
  exact add_right_cancel eq

/-- A vertex gives the value at Aᵢ plus a function of z, w and z′. -/
theorem vertex_entries {v} (hv : v ≠ P) (h : Known H (plane i v)) :
    Seen H 3 (coord 3 i) ∧ Seen H 4 (coord 4 i) := by
  obtain ⟨t, eq, ht⟩ : ∃ t : Data K → GR K, (∀ x, plane i v x = Y i x + t x) ∧
      ∀ x y, (∀ j, j < idx 3 false → x j = y j) → t x = t y := by
    have u (x y : Data K) (he : ∀ j, j < idx 3 false → x j = y j) : U i x = U i y := by
      exact GR.ext (he _ (by cases i <;> decide)) (he _ (by cases i <;> decide))
    have w (x y : Data K) (he : ∀ j, j < idx 3 false → x j = y j) : W i x = W i y := by
      exact GR.ext (he _ (by cases i <;> decide)) (he _ (by cases i <;> decide))
    cases v
    · exact ⟨fun _ => 0, fun _ => (add_zero _).symm, fun _ _ _ => rfl⟩
    · exact ⟨U i, fun _ => rfl, u⟩
    · exact ⟨W i, fun _ => rfl, w⟩
    · exact ⟨fun x => U i x + W i x, fun _ => add_assoc _ _ _,
        fun x y e => congrArg₂ (· + ·) (u x y e) (w x y e)⟩
    · contradiction
  constructor
  · refine ⟨fun x => (t x).lo, fun x y e => congrArg GR.lo (ht x y e), ?_⟩
    intro x y e
    simpa only [eq, GR.lo_add, Y, coord] using congrArg GR.lo (h e)
  · refine ⟨fun x => (t x).hi + (x (idx 3 i) * (t x).lo)^2, ?_, ?_⟩
    · intro x y e
      dsimp
      rw [ht x y (fun j hj => e j (lt_trans hj (by decide))), e _ (by cases i <;> decide)]
    · intro x y e
      simpa only [eq, GR.hi_add, Y, coord, add_assoc] using congrArg GR.hi (h e)

theorem point_entries (h : Known H (plane i P)) :
    Seen H 1 (coord 1 i) ∧ Seen H 3 (coord 3 i) := by
  constructor
  · refine ⟨coord 0 i, fun _ _ e => e _ (by cases i <;> decide), ?_⟩
    intro x y e
    simpa only [at_P, coord] using congrArg GR.lo (h e)
  · refine ⟨fun x => x (idx 2 i) + x (idx 1 (!i)) + (x (idx 0 i) * x (idx 1 i))^2, ?_, ?_⟩
    · intro x y e
      dsimp
      rw [e (idx 2 i), e (idx 1 (!i)), e (idx 0 i), e (idx 1 i)] <;> cases i <;> decide
    · intro x y e
      simpa only [at_P, add_assoc, coord] using congrArg GR.hi (h e)

theorem point_at_W (hp : Known H (plane i P)) (hw : Known H (W i)) :
    Known H (coord 0 i) := by
  intro x y e
  have h := congrArg GR.lo (hp e)
  simp only [at_P] at h
  rw [show x (idx 1 i) = y (idx 1 i) from congrArg GR.lo (hw e)] at h
  exact add_left_cancel h

theorem diagonal_entries {b} (h : Known H (signedDiff i b)) :
    Seen H 1 (coord 1 i) ∧ Seen H 2 (coord 2 i) := by
  constructor
  · refine ⟨coord 0 i, fun _ _ e => e _ (by cases i <;> decide), ?_⟩
    intro x y e
    cases b <;> simpa [signedDiff, W, U, coord] using congrArg GR.lo (h e)
  · refine ⟨fun x => x (idx 1 (!i)) + (if b then x (idx 0 i) else 0) +
      (x (idx 1 i) * x (idx 0 i))^2, ?_, ?_⟩
    · intro x y e
      dsimp
      rw [e (idx 1 (!i)), e (idx 0 i), e (idx 1 i)] <;> cases i <;> decide
    · intro x y e
      cases b <;> simpa [signedDiff, U, W, coord, add_assoc, add_left_comm, add_comm, mul_comm]
        using congrArg GR.hi (h e)

end Entropic.Geometry
