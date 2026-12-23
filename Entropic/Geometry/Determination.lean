module

public import Entropic.Geometry.Values

/-! # Determination on small circuits
We compare two inputs. Agreement at any two points of a triple forces agreement
at the third. For the four-point circuits we apply this twice, first to recover
an intermediate value (at P, W or Q) and then to recover the missing point. -/

@[expose] public section
namespace Entropic
open Vertex

private structure AnyTwo (A B C : Prop) : Prop where
  first : B → C → A
  second : A → C → B
  third : A → B → C

private lemma three (F : E → Prop) {a b c : E} (h : AnyTwo (F a) (F b) (F c))
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) (e : E) (he : e ∈ ({a, b, c} : Finset E))
    (hF : ∀ i ∈ ({a, b, c} : Finset E), i ≠ e → F i) : F e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hF
  rcases h with ⟨ha, hb, hc⟩
  grind

private lemma four (F : E → Prop) {a b c d : E} {P : Prop}
    (h : AnyTwo (F a) (F b) P) (h' : AnyTwo (F c) (F d) P)
    (distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (e : E) (he : e ∈ ({a, b, c, d} : Finset E))
    (hF : ∀ i ∈ ({a, b, c, d} : Finset E), i ≠ e → F i) : F e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hF
  rcases h with ⟨ha, hb, hp⟩
  rcases h' with ⟨hc, hd, hp'⟩
  grind

private lemma sum_two {R : Type} [AddGroup R] {a b c a' b' c' : R}
    (h : a + b = c) (h' : a' + b' = c') : AnyTwo (a = a') (b = b') (c = c') := by
  subst c c'
  exact ⟨fun hb hc => add_right_cancel (hb ▸ hc), fun ha hc => add_left_cancel (ha ▸ hc),
    fun ha hb => congrArg₂ (· + ·) ha hb⟩

private lemma diff_two {R : Type} [AddGroup R] {a b c a' b' c' : R}
    (h : b - a = c) (h' : b' - a' = c') : AnyTwo (a = a') (b = b') (c = c') := by
  subst c c'
  exact ⟨fun hb hc => sub_right_inj.mp (hb ▸ hc), fun ha hc => sub_left_inj.mp (ha ▸ hc),
    fun ha hb => congrArg₂ (· - ·) hb ha⟩

variable {K : Type} [Field K] [CharP K 2] (c : Parameter K)

private lemma on_line (i : Bool) (j k : Fin 3) {x y : Data K}
    (hj : c.line j x = c.line j y) (hi : U i x = U i y) : c.line k x = c.line k y := by
  have form {u v u' v' : K} (hj : c.form j u v = c.form j u' v')
      (hi : (if i then v else u) = (if i then v' else u')) :
      c.form k u v = c.form k u' v' := by
    cases i <;> simp only [↓reduceIte, Bool.false_eq_true] at hi
    · subst u'
      have hv := mul_left_cancel₀ (c.b_ne j) (add_left_cancel hj)
      rw [hv]
    · subst v'
      have hu := mul_left_cancel₀ (c.a_ne j) (add_right_cancel hj)
      rw [hu]
  exact Prod.ext (form (congrArg Prod.fst hj) (by cases i <;> exact congrArg GR.lo hi))
    (form (congrArg Prod.snd hj) (by cases i <;> exact congrArg GR.hi hi))

private lemma line_two (i : Bool) {j k : Fin 3} (hne : j ≠ k) (x y : Data K) :
    AnyTwo (c.f (G j) x = c.f (G j) y) (c.f (G k) x = c.f (G k) y) (U i x = U i y) :=
  ⟨on_line c i k j, on_line c i j k, fun hj hk => c.line_pair hne hj hk i⟩

omit [CharP K 2] in
private lemma plane_agrees {i : Bool} {v : Vertex} {x y : Data K} :
    c.f (pt i v) x = c.f (pt i v) y ↔ plane i v x = plane i v y :=
  ⟨fun h => GR.pair_injective h, congrArg GR.pair⟩

omit [CharP K 2] [Field K] in
private lemma swap_W (x y : Data K) : W true x = W true y ↔ W false x = W false y := by
  simp [W, GR.mk.injEq, and_comm]

variable [Fintype K] [Fact (Fintype.card K = 4)]

/-- On a small circuit all but any one of the values determine the last. -/
theorem determination (c : Parameter K) {t : Finset E} (h : Small t) :
    ∀ e ∈ t, ∀ x y : Data K, (∀ a ∈ t, a ≠ e → c.f a x = c.f a y) → c.f e x = c.f e y := by
  intro e he x y agree
  let F := fun a => c.f a x = c.f a y
  have ad (i) : AnyTwo (F (pt i A)) (F (pt i D)) (F (pt i P)) := by
    simp only [F, plane_agrees]
    exact sum_two (plane_sum i x).1 (plane_sum i y).1
  have bc (i) : AnyTwo (F (pt i B)) (F (pt i C)) (F (pt i P)) := by
    simp only [F, plane_agrees]
    exact sum_two (plane_sum i x).2 (plane_sum i y).2
  cases h with
  | H i =>
    have perm : ({pt i A, pt i B, pt i C, pt i D} : Finset E) =
        {pt i A, pt i D, pt i B, pt i C} := by cases i <;> decide
    rw [perm] at he agree
    exact four F (ad i) (bc i) (by simp [pt]) e he agree
  | ADP i => exact three F (ad i) (by simp [pt]) e he agree
  | BCP i => exact three F (bc i) (by simp [pt]) e he agree
  | GGG =>
    exact three F (sum_two (c.sum x).symm (c.sum y).symm) (by decide) e he agree
  | WW b d =>
    have edge (i b) : AnyTwo (F (pt i (w0 b))) (F (pt i (w1 b))) (W i x = W i y) := by
      simp only [F, plane_agrees]
      exact diff_two (plane_W i b x) (plane_W i b y)
    have right := edge true d
    rw [swap_W] at right
    exact four F (edge false b) right (by cases b <;> cases d <;> decide) e he agree
  | QQ i b j k hne =>
    have edge : AnyTwo (F (pt i (q0 b))) (F (pt i (q1 b))) (U i x = U i y) := by
      simp only [F, plane_agrees]
      exact diff_two (plane_Q i b x) (plane_Q i b y)
    exact four F edge (line_two c i hne x y) (by cases b <;> simp [q0, q1, pt, G, hne]) e he agree

end Entropic
