module

public import Entropic.Rank
public import Entropic.Geometry.Bases
public import Entropic.Recovery

/-!
# Simultaneous recovery from the basis tuples

We use one row for each basis B. Its entry in column j is xⱼ + gⱼ(x),
where gⱼ depends on B and on input positions strictly before j. Picking
one entry per column, even from different rows, determines x by successive
substitution. The values on B give eight entries of row B, so `recovery`
applies with the ten columns as the family of sets and b = 2.
-/

@[expose] public section

namespace Entropic
open Finset

variable {K T : Type} [Field K] [Fintype T] [DecidableEq T]

private def column (T : Type) [Fintype T] (j : Fin 10) : Finset (T × Fin 10) := univ ×ˢ {j}

private def entry (R : T → Readings K) (p : T × Fin 10) (x : Data K) :=
  x p.2 + (R p.1).g p.2 x

private theorem triangular (R : T → Readings K) (x y : Data K)
    (h : ∀ D ∈ univ.image (column T), ∃ p ∈ D, entry R p x = entry R p y) : x = y := by
  funext j
  induction j using (wellFounded_lt (α := Fin 10)).induction with
  | h j ih =>
    obtain ⟨⟨B, i⟩, hi, eq⟩ := h _ (mem_image_of_mem (column T) (mem_univ j))
    have : j = i := by simpa [column] using hi
    subst i
    change x j + (R B).g j x = y j + (R B).g j y at eq
    rw [(R B).earlier j x y ih] at eq
    exact add_right_cancel eq

private theorem missed (B : T) (R : Readings K) :
    ((univ.image (column T)).filter fun D => Disjoint ({B} ×ˢ R.I) D).card ≤ 2 := by
  have sub : ((univ.image (column T)).filter fun D => Disjoint ({B} ×ˢ R.I) D) ⊆
      R.Iᶜ.image (column T) := by
    intro D hd
    obtain ⟨h, dis⟩ := mem_filter.mp hd
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    apply mem_image_of_mem
    apply mem_compl.mpr
    intro hj
    exact (disjoint_left.mp dis) (a := (B, j)) (by simp [hj]) (by simp [column])
  exact (card_le_card sub).trans (card_image_le.trans (by simp [card_compl, R.card]))

private theorem complete_rows [Nonempty T] (R : T → Readings K) :
    ∃ (n : ℕ) (_ : 0 < n) (Z : (Fin n → Data K) → Fin n → Fin 2 → K),
      ∀ B : T, ∀ x y, Z x = Z y →
        (∀ j ∈ (R B).I, ∀ t, x t j + (R B).g j (x t) = y t j + (R B).g j (y t)) → x = y := by
  have hne : ∀ D ∈ univ.image (column T), D.Nonempty := by
    intro D hd
    obtain ⟨j, _, rfl⟩ := mem_image.mp hd
    exact ⟨(Classical.arbitrary T, j), by simp [column]⟩
  obtain ⟨n, hn, Z, recover⟩ := recovery (entry R) _ hne (triangular R) 2
  refine ⟨n, hn, Z, ?_⟩
  intro B x y hz same
  apply recover _ (missed B (R B)) x y hz
  rintro ⟨B', j⟩ hj t
  simp only [mem_product, mem_singleton] at hj
  obtain ⟨rfl, hj⟩ := hj
  exact same j hj t

variable [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)]

/-- A single pair of field symbols per copy completes every basis. -/
theorem complete_bases (c : Parameter K) :
    ∃ (n : ℕ) (_ : 0 < n) (Z : (Fin n → Data K) → Fin n → Fin 2 → K),
      ∀ B : Basis, ∀ x y, Z x = Z y →
        (∀ e ∈ B.val, ∀ t, c.f e (x t) = c.f e (y t)) → x = y := by
  classical
  choose R hR using fun B : Basis =>
    basis_readings c B.property.2 (free_iff.mp B.property.1).2
  obtain ⟨n, hn, Z, recover⟩ := complete_rows R
  refine ⟨n, hn, Z, ?_⟩
  intro B x y hz same
  exact recover B x y hz fun j hj t => hR B _ _ (fun e he => same e he t) j hj

end Entropic
