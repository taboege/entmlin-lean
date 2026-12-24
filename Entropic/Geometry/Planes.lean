module

public import Entropic.Configuration
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sum

/-!
# Contributions of a plane to a four-element set

We classify the selected points in each plane separately. If a vertex is
present, we keep one vertex value and replace the other values by differences.
For a triple avoiding the prescribed circuits these differences determine
both U and W. The proof of `shapes` then combines the two classifications
with the selected points on the line.
-/

@[expose] public section

namespace Entropic.Geometry
open Finset Vertex

def vertices (s : Finset E) (i : Bool) : Finset Vertex :=
  univ.filter fun a => pt i a ∈ s

/-- Indices of the selected points on the line G₀G₁G₂. -/
def delta (s : Finset E) : Finset (Fin 3) := s.toRight

@[simp] theorem mem_vertices {s : Finset E} {i : Bool} {a : Vertex} :
    a ∈ vertices s i ↔ pt i a ∈ s := by simp [vertices]

@[simp] theorem mem_delta {s : Finset E} {j : Fin 3} :
    j ∈ delta s ↔ G j ∈ s := by simp [delta, G]

/-- A singleton is a vertex or the diagonal point P (`.point`). For a pair
the difference is U (`.q`), W (`.w`) or W ± U (`.r`). In the last case P
and a vertex may first be used to recover the opposite vertex. The case
`.both` records the two differences U and W obtained from a triple. -/
inductive Shape | empty | vertex | point | q | w | r | both
  deriving DecidableEq

namespace Shape

def v : Shape → Bool
  | .empty | .point => false
  | _ => true

def p : Shape → Bool
  | .point => true
  | _ => false

def qDiff : Shape → Bool
  | .q | .both => true
  | _ => false

def wDiff : Shape → Bool
  | .w | .both => true
  | _ => false

def rDiff : Shape → Bool
  | .r => true
  | _ => false

def size (d : Shape) : ℕ :=
  d.v.toNat + d.p.toNat + d.qDiff.toNat + d.wDiff.toNat + d.rDiff.toNat

end Shape

/-- For three selected points one may obtain W from a Q-edge and P, or
Q from a W-edge and P. The triples with P and opposite vertices are circuits. -/
structure Fits (t : Finset Vertex) (d : Shape) : Prop where
  kept : d.v = true → ∃ a ∈ t, a ≠ P
  lone : d.p = true → P ∈ t
  alongQ : d.qDiff = true → (∃ b, q0 b ∈ t ∧ q1 b ∈ t) ∨
    (P ∈ t ∧ ∃ b, w0 b ∈ t ∧ w1 b ∈ t)
  alongW : d.wDiff = true → (∃ b, w0 b ∈ t ∧ w1 b ∈ t) ∨
    (P ∈ t ∧ ∃ b, q0 b ∈ t ∧ q1 b ∈ t)
  diagonal : d.rDiff = true → (A ∈ t ∧ D ∈ t) ∨ (B ∈ t ∧ C ∈ t) ∨
    (P ∈ t ∧ ∃ a ∈ t, a ≠ P)

private def shape (t : Finset Vertex) : Shape :=
  if t.card = 0 then .empty
  else if t.card = 1 then (if P ∈ t then .point else .vertex)
  else if t.card = 2 then
    if ∃ b, q0 b ∈ t ∧ q1 b ∈ t then .q
    else if ∃ b, w0 b ∈ t ∧ w1 b ∈ t then .w
    else .r
  else .both

private def allowed (t : Finset Vertex) : Prop :=
  ¬ {A, B, C, D} ⊆ t ∧ ¬ {A, D, P} ⊆ t ∧ ¬ {B, C, P} ⊆ t
  deriving Decidable

private theorem one_plane (t : Finset Vertex) (h : allowed t) :
    Fits t (shape t) ∧ (shape t).size = t.card := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> revert h t <;> decide

private theorem count (s : Finset E) :
    (delta s).card + (vertices s false).card + (vertices s true).card = s.card := by
  have hl : s.toLeft.card = (vertices s true).card + (vertices s false).card := by
    rw [← show (univ.filter (fun u => u ∈ s.toLeft)) = s.toLeft by ext x; simp]
    unfold vertices
    rw [card_filter, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [pt]
    congr 1
  have h := card_toLeft_add_card_toRight (u := s)
  unfold delta
  omega

/-- For a pair, the difference must come from its own edge. -/
private theorem w_edge : ∀ t : Finset Vertex, (shape t).wDiff = true →
    2 ≤ t.card ∧ (t.card = 2 → ∃ b, w0 b ∈ t ∧ w1 b ∈ t) := by decide

private theorem q_edge : ∀ t : Finset Vertex, (shape t).qDiff = true →
    2 ≤ t.card ∧ (t.card = 2 → ∃ b, q0 b ∈ t ∧ q1 b ∈ t) := by decide

/-- The circuits meeting both planes exclude two occurrences of W.
Two selected points on the line exclude a pair with difference U. -/
theorem shapes {s : Finset E} (hs : s.card = 4) (h : ∀ c ⊆ s, ¬Small c) :
    ∃ d : Bool → Shape, (∀ i, Fits (vertices s i) (d i)) ∧
      (delta s).card ≤ 2 ∧
      (d false).wDiff.toNat + (d true).wDiff.toNat ≤ 1 ∧
      ((delta s).card = 2 → ∀ i, (d i).qDiff = false) ∧
      (delta s).card + (d false).size + (d true).size = 4 := by
  have ha (i) : allowed (vertices s i) := by
    unfold allowed
    simp only [insert_subset_iff, singleton_subset_iff, mem_vertices]
    refine ⟨fun h' => h _ ?_ (.H i), fun h' => h _ ?_ (.ADP i), fun h' => h _ ?_ (.BCP i)⟩ <;>
      simpa only [insert_subset_iff, singleton_subset_iff] using h'
  have hc := (count s).trans hs
  refine ⟨fun i => shape (vertices s i), fun i => (one_plane _ (ha i)).1, ?_, ?_, ?_, ?_⟩
  · by_contra! hd
    have hi := card_le_univ (delta s)
    rw [Fintype.card_fin] at hi
    have hall := (delta s).eq_univ_of_card (by rw [Fintype.card_fin]; omega)
    apply h _ _ .GGG
    simp [insert_subset_iff, singleton_subset_iff, ← mem_delta, hall]
  · by_cases h₀ : (shape (vertices s false)).wDiff = true
    · by_cases h₁ : (shape (vertices s true)).wDiff = true
      · obtain ⟨h₀, f₀⟩ := w_edge _ h₀
        obtain ⟨h₁, f₁⟩ := w_edge _ h₁
        obtain ⟨b, hb, hb'⟩ := f₀ (by omega)
        obtain ⟨c, hc, hc'⟩ := f₁ (by omega)
        exfalso
        apply h _ _ (.WW b c)
        simp [insert_subset_iff, singleton_subset_iff, ← mem_vertices, hb, hb', hc, hc']
      · simp [h₁, h₀]
    · cases h₁ : (shape (vertices s true)).wDiff <;> simp [h₀]
  · intro hd i
    by_contra! hq
    obtain ⟨hle, f⟩ := q_edge (vertices s i) (by simpa using hq)
    obtain ⟨b, hb, hb'⟩ := f (by cases i <;> omega)
    obtain ⟨j, k, hjk, heq⟩ := card_eq_two.mp hd
    apply h _ _ (.QQ i b j k hjk)
    simp [insert_subset_iff, singleton_subset_iff, ← mem_vertices, ← mem_delta, hb, hb', heq]
  · rw [(one_plane _ (ha false)).2, (one_plane _ (ha true)).2]
    exact hc

end Entropic.Geometry
