module

public import Mathlib.Data.Fintype.EquivFin
public import Entropic.Configuration
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

/-!
# The rank of the configuration

We prescribe a rank function on the thirteen points of `E` and then on the
full configuration. We prove the matroid axioms later from the sizes of
the projections of the code.
-/

@[expose] public section

namespace Entropic
open Vertex Finset

/-- A candidate independent set has at most four points and contains no
member of `Small`. The explicit tests make this predicate decidable.
`free_iff` identifies the tests with the list of circuits. -/
def Free (s : Finset E) : Prop :=
  s.card ≤ 4 ∧
  (∀ i, ¬ {pt i A, pt i D, pt i P} ⊆ s ∧
        ¬ {pt i B, pt i C, pt i P} ⊆ s ∧
        ¬ {pt i A, pt i B, pt i C, pt i D} ⊆ s) ∧
  ¬ {G 0, G 1, G 2} ⊆ s ∧
  (∀ b c, ¬ {pt false (w0 b), pt false (w1 b), pt true (w0 c), pt true (w1 c)} ⊆ s) ∧
  ∀ i b j k, j = k ∨ ¬ {pt i (q0 b), pt i (q1 b), G j, G k} ⊆ s

instance : DecidablePred Free := fun s => by unfold Free; infer_instance

theorem free_iff {s : Finset E} : Free s ↔ s.card ≤ 4 ∧ ∀ t ⊆ s, ¬ Small t := by
  constructor
  · rintro ⟨h, p, g, w, q⟩
    refine ⟨h, ?_⟩
    intro t sub ht
    cases ht with
    | H i => exact (p i).2.2 sub
    | ADP i => exact (p i).1 sub
    | BCP i => exact (p i).2.1 sub
    | GGG => exact g sub
    | WW b c => exact w b c sub
    | QQ i b j k ne => exact (q i b j k).resolve_left ne sub
  · rintro ⟨h, a⟩
    exact ⟨h, fun i => ⟨fun t => a _ t (.ADP i), fun t => a _ t (.BCP i),
      fun t => a _ t (.H i)⟩, fun t => a _ t .GGG, fun b c t => a _ t (.WW b c),
      fun i b j k => or_iff_not_imp_left.mpr fun ne t => a _ t (.QQ i b j k ne)⟩

/-- Maximum size of a candidate independent subset of s. -/
def rankN (s : Finset E) : ℕ := (s.powerset.filter Free).sup card

/-- The rank on all seventeen points, including the four affine points. -/
def rankM := Fano.rank rankN G

theorem rankN_spec (s : Finset E) :
    ∃ I ⊆ s, Free I ∧ I.card = rankN s := by
  have h : (s.powerset.filter Free).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by decide⟩⟩
  obtain ⟨I, hi, eq⟩ := exists_mem_eq_sup _ h card
  exact ⟨I, mem_powerset.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2, eq.symm⟩

theorem Free.le_rank {I s : Finset E} (h : Free I) (sub : I ⊆ s) : I.card ≤ rankN s :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr sub, h⟩)

abbrev Basis := {B : Finset E // Free B ∧ B.card = 4}

def firstBasis : Basis := ⟨{G 0, G 1, pt false P, pt true P}, by decide +kernel⟩

instance : Nonempty Basis := ⟨firstBasis⟩

theorem rankN_univ : rankN univ = 4 := by
  obtain ⟨I, _, hi, eq⟩ := rankN_spec univ
  have h := firstBasis.property.1.le_rank (subset_univ _)
  rw [firstBasis.property.2] at h
  exact le_antisymm (eq ▸ hi.1) h

theorem rankM_univ : rankM univ = 5 := by
  rw [rankM, Fano.rank_univ, rankN_univ]

end Entropic
