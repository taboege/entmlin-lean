module

public import Entropic.Configuration
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
# The diagonal obstruction over a division ring

For a quadrangle the three intersections of opposite sides satisfy a vector
identity with coefficient two. We use the identity on the affine points of
the Fano plane when two is invertible and on both remaining quadrangles
when two vanishes.
-/

@[expose] public section

namespace Entropic.Obstruction
open Vertex

abbrev Test := List Point × ℕ

/-- The rank of z is k. Over z the increments of x and y are i and j
and their joint increment is i + j. In a subspace representation the
spans of x ∪ z and y ∪ z then intersect precisely in the span of z. -/
def conditional (x y z : List Point) (i j k : ℕ) : List Test :=
  [(z, k), (x ++ z, i + k), (y ++ z, j + k), (x ++ y ++ z, i + j + k)]

/-- The two spans intersect in dimension one per unit of width. -/
def meeting (x y : List Point) : List Test :=
  [(x, 2), (y, 2), (x ++ y, 3)]

def old (i : Bool) (a : Vertex) : Point := .inl (pt i a)
def g (j : Fin 3) : Point := .inl (G j)
def line := [g 0, g 1]
def side (i : Bool) := [old i A, old i C]
def opposite (i : Bool) := [old i B, old i D]

/-- A vector in both AC sides lies in BD in plane i. The other two
intersections of opposite sides lie on the G line and at Pᵢ respectively. -/
def planeChecks (i : Bool) : List Test :=
  conditional (side false) (side true) (opposite i) 1 1 2 ++
  conditional [old i A, old i B] [old i C, old i D] line 1 1 2 ++
  conditional [old i A, old i D] [old i B, old i C] [old i P] 1 1 1

/-- The two AC sides meet nontrivially. The spans of P₀ and P₁ over the
line meet only in the line, which is disjoint from the first AC side. -/
def coreChecks : List Test :=
  meeting (side false) (side true) ++ planeChecks false ++ planeChecks true ++
  conditional [old false P] [old true P] line 1 1 2 ++
  conditional (side false) line [] 2 2 0

def a : Point := .inr (0, 0)
def b : Point := .inr (1, 0)
def c : Point := .inr (0, 1)
def d : Point := .inr (1, 1)
def diagonal := [g 0, g 1, g 2]

/-- In the Fano plane all three intersections are on the G line. The
subspaces at a and c each intersect that line trivially. -/
def fanoChecks : List Test :=
  meeting [a, c] [b, d] ++
  conditional [a, c] [b, d] [g 1] 1 1 1 ++
  conditional [a, b] [c, d] [g 0] 1 1 1 ++
  conditional [a, d] [b, c] [g 2] 1 1 1 ++
  conditional [a] diagonal [] 1 2 0 ++
  conditional [c] diagonal [] 1 2 0

/-- The entire rank data needed to rule out a multilinear representation. -/
def checks : List Test := coreChecks ++ fanoChecks

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U : Point → Submodule K V)

private def space (x : List Point) : Submodule K V := x.toFinset.sup U

private theorem space_append (x y : List Point) :
    space U (x ++ y) = space U x ⊔ space U y := by
  simp [space, Finset.sup_union]

private theorem space_pair (x y : Point) :
    space U [x, y] = U x ⊔ U y := by
  simp [space]

private def Pass (m : ℕ) (tests : List Test) : Prop :=
  ∀ t ∈ tests, Module.finrank K (space U t.1) = m * t.2

private theorem pass_append (m : ℕ) (s t : List Test) :
    Pass U m (s ++ t) ↔ Pass U m s ∧ Pass U m t :=
  List.forall_mem_append

variable [FiniteDimensional K V] {m : ℕ}

private theorem intersection {x y z : List Point} {i j k : ℕ}
    (h : Pass U m (conditional x y z i j k)) :
    (space U x ⊔ space U z) ⊓ (space U y ⊔ space U z) = space U z := by
  simp only [Pass, conditional, List.forall_mem_cons] at h
  obtain ⟨hz, hx, hy, hxy, _⟩ := h
  rw [space_append] at hx hy
  rw [space_append, space_append, sup_sup_distrib_right] at hxy
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_inf le_sup_right le_sup_right)
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (space U x ⊔ space U z) (space U y ⊔ space U z)
  rw [hz]
  rw [hxy, hx, hy] at he
  simp only [Nat.mul_add] at he
  omega

private theorem contained {x y z : List Point} {i j k : ℕ}
    (h : Pass U m (conditional x y z i j k)) :
    space U x ⊓ space U y ≤ space U z :=
  (inf_le_inf le_sup_left le_sup_left).trans_eq (intersection U h)

private theorem witness {x y : List Point} (hm : 0 < m)
    (h : Pass U m (meeting x y)) :
    ∃ v : V, v ∈ space U x ⊓ space U y ∧ v ≠ 0 := by
  simp only [Pass, meeting, List.forall_mem_cons] at h
  obtain ⟨hx, hy, hxy, _⟩ := h
  have he := Submodule.finrank_sup_add_finrank_inf_eq (space U x) (space U y)
  rw [← space_append, hxy, hx, hy] at he
  apply (Submodule.ne_bot_iff _).mp
  intro hbot
  rw [hbot, finrank_bot] at he
  omega

omit [FiniteDimensional K V] in
/-- If v = x + z = y + t, then x - y = t - z and t - x = z - y lie on the
other two diagonals. Subtracting x - y from t - x gives v - 2x. -/
private theorem quadrangle {A B C D : Point} {L : Submodule K V} {v : V}
    (hv : v ∈ space U [A, C] ⊓ space U [B, D])
    (hQ : space U [A, B] ⊓ space U [C, D] ≤ L)
    (hP : space U [A, D] ⊓ space U [B, C] ≤ L) :
    ∃ x ∈ U A, v - x ∈ U C ∧ v - (2 : K) • x ∈ L := by
  simp only [space_pair] at hv hQ hP
  obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp hv.1
  obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.mp hv.2
  have et : t = x + z - y := by rw [hxz, ← hyt]; abel
  have hq : x - y ∈ L := by
    apply hQ
    constructor
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
    · rw [show x - y = t - z by rw [et]; abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hz)
  have hp : t - x ∈ L := by
    apply hP
    constructor
    · exact Submodule.sub_mem _ (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hx)
    · rw [show t - x = z - y by rw [et]; abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hz) (Submodule.mem_sup_left hy)
  refine ⟨x, hx, ?_, ?_⟩
  · rwa [← hxz, add_sub_cancel_left]
  · rw [show v - (2 : K) • x = (t - x) - (x - y) by rw [two_smul, ← hyt]; abel]
    exact L.sub_mem hp hq

/-- In characteristic two the term 2x vanishes in the quadrangle identity.
Thus the common vector of the two AC sides belongs to the span of Pᵢ
and the line, for each plane i. -/
private theorem in_plane (two : (2 : K) = 0) (i : Bool)
    (hi : Pass U m (planeChecks i)) {v : V}
    (hv : v ∈ space U (side false) ⊓ space U (side true)) :
    v ∈ space U [old i P] ⊔ space U line := by
  simp only [planeChecks, pass_append] at hi
  obtain ⟨⟨ht, hq⟩, hr⟩ := hi
  have hs : v ∈ space U (side i) := by cases i; exact hv.1; exact hv.2
  obtain ⟨x, _, _, hdiag⟩ := quadrangle U
    (A := old i A) (B := old i B) (C := old i C) (D := old i D) (v := v)
    (L := space U [old i P] ⊔ space U line)
    ⟨hs, contained U ht hv⟩
    ((contained U hq).trans le_sup_right) ((contained U hr).trans le_sup_left)
  simpa only [two, zero_smul, sub_zero] using hdiag

/-- Intersecting the two spans puts a nonzero vector of the first AC
side on the line, contradicting the last rank test in `coreChecks`. -/
private theorem charTwo (hm : 0 < m) (two : (2 : K) = 0)
    (h : Pass U m coreChecks) : False := by
  simp only [coreChecks, pass_append] at h
  obtain ⟨⟨⟨⟨hw, h₀⟩, h₁⟩, hp⟩, hl⟩ := h
  obtain ⟨v, hv, hn⟩ := witness U hm hw
  have vl : v ∈ space U line := by
    rw [← intersection U hp]
    exact ⟨in_plane U two false h₀ hv, in_plane U two true h₁ hv⟩
  exact hn (by simpa [space] using (contained U hl (show v ∈ _ ⊓ _ from ⟨hv.1, vl⟩)))

omit [FiniteDimensional K V] in
private theorem on_diagonal (j : Fin 3) : space U [g j] ≤ space U diagonal := by
  apply Finset.sup_mono
  intro x hx
  rw [List.mem_toFinset, List.mem_singleton] at hx
  subst x
  rw [List.mem_toFinset]
  exact List.mem_map_of_mem (f := g) (show j ∈ [0, 1, 2] by revert j; decide)

/-- For the Fano quadrangle both v and v − 2x belong to the diagonal line.
If two is invertible then x and v − x also lie on the line. They belong
to the vertex subspaces at a and c respectively, so both must vanish. -/
private theorem charOther (hm : 0 < m) (two : (2 : K) ≠ 0)
    (h : Pass U m fanoChecks) : False := by
  simp only [fanoChecks, pass_append] at h
  obtain ⟨⟨⟨⟨⟨hw, hs⟩, hq⟩, hp⟩, ha⟩, hc⟩ := h
  obtain ⟨v, hv, hn⟩ := witness U hm hw
  have vl : v ∈ space U diagonal := on_diagonal U 1 (contained U hs hv)
  obtain ⟨x, hx, hz, ht⟩ := quadrangle U hv
    ((contained U hq).trans (on_diagonal U 0))
    ((contained U hp).trans (on_diagonal U 2))
  have xl : x ∈ space U diagonal := by
    have double : (2 : K) • x ∈ space U diagonal := by
      simpa using (space U diagonal).sub_mem vl ht
    simpa only [inv_smul_smul₀ two] using (space U diagonal).smul_mem (2 : K)⁻¹ double
  have ax : x ∈ space U [a] := by simpa [space] using hx
  have ex : x = 0 := by
    simpa [space] using (contained U ha (show x ∈ _ ⊓ _ from ⟨ax, xl⟩))
  have cv : v ∈ space U [c] := by simpa [space, ex] using hz
  exact hn (by simpa [space] using (contained U hc (show v ∈ _ ⊓ _ from ⟨cv, vl⟩)))

/-- No configuration of subspaces over a division ring realizes a
positive integral multiple of ranks passing the diagonal tests. -/
theorem impossible {r : Finset Point → ℕ}
    (hr : ∀ t ∈ checks, r t.1.toFinset = t.2)
    (m : ℕ) (hm : 0 < m)
    (model : ∀ s : Finset Point, Module.finrank K (s.sup U : Submodule K V) = m * r s) :
    False := by
  have h : Pass U m checks := fun t ht =>
    (model t.1.toFinset).trans (congrArg (m * ·) (hr t ht))
  rw [checks, pass_append] at h
  by_cases two : (2 : K) = 0
  · exact charTwo U hm two h.1
  · exact charOther U hm two h.2

end Entropic.Obstruction
