module

public import Entropic.Geometry.Projection

/-! # Eight readings on every basis

After the differences in each plane, projection onto the line sends a remaining
diagonal to Qᵢ. The number of independent forms on that line is the number
of different directions, capped at two. When W is present, the first coordinate
of a lone Pᵢ supplies one further direction Qᵢ for z. -/

@[expose] public section

namespace Entropic
open Geometry Geometry.Shape

private def total (d : Bool → Shape) (f : Shape → Bool) :=
  (f (d false)).toNat + (f (d true)).toNat

variable {d : Bool → Shape}

private theorem combine (f g : Shape → Bool)
    (h : ∀ a, (f a || g a).toNat = (f a).toNat + (g a).toNat) :
    total d (fun a => f a || g a) = total d f + total d g := by
  unfold total
  rw [h, h]
  omega

private theorem positive {f : Shape → Bool} (h : 0 < total d f) : ∃ i, f (d i) = true := by
  by_contra! hn
  simp [total, hn] at h

private theorem sizes {m : ℕ} (hs : m + (d false).size + (d true).size = 4) :
    m + total d v + total d p + total d qDiff + total d wDiff + total d rDiff = 4 ∧
    total d qDiff + total d rDiff ≤ total d v ∧ total d wDiff ≤ total d v := by
  have h (a : Shape) : a.qDiff.toNat + a.rDiff.toNat ≤ a.v.toNat ∧
      a.wDiff.toNat ≤ a.v.toNat := by cases a <;> decide
  have := h (d false)
  have := h (d true)
  unfold total
  unfold size at hs
  omega

variable {K : Type} [Field K] [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)]
    {c : Parameter K} {s : Finset E}

omit [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)] in
private theorem delta_p (j) (hj : j ∈ delta s) :
    Seen (agree c s) 0 (linear c 0 j) := by
  apply Known.seen
  intro x y e
  exact congrArg Prod.fst (e _ (mem_delta.mp hj))

omit [CharP K 2] [Fintype K] [Fact (Fintype.card K = 4)] in
private theorem delta_k (j) (hj : j ∈ delta s) :
    Seen (agree c s) 2 (linear c 2 j) := by
  apply Known.seen
  intro x y e
  exact congrArg Prod.snd (e _ (mem_delta.mp hj))

private theorem retained (fit : ∀ i, Fits (vertices s i) (d i)) :
    total d v + total d p ≤ count (agree c s) 3 ∧ total d v ≤ count (agree c s) 4 := by
  have vertex (i) (h : (d i).v = true) :
      Seen (agree c s) 3 (coord 3 i) ∧ Seen (agree c s) 4 (coord 4 i) := by
    obtain ⟨a, ha, ne⟩ := (fit i).kept h
    exact vertex_entries ne (known_pt ha)
  constructor
  · rw [← combine v p (by intro a; cases a <;> decide)]
    refine count_ge (d := fun i => (d i).v || (d i).p) ?_
    intro i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (vertex i h).1
    · exact (point_entries (known_pt ((fit i).lone h))).2
  · exact count_ge (d := fun i => (d i).v) (fun i h => (vertex i h).2)

/-- Directions for z′ are those on Δ and the projections of Qᵢ and Rᵢ. -/
private theorem projected (fit : ∀ i, Fits (vertices s i) (d i)) :
    min 2 ((delta s).card + (total d qDiff + total d rDiff)) ≤ count (agree c s) 2 := by
  rw [← combine qDiff rDiff (by intro a; cases a <;> decide)]
  refine line_count (delta s) (fun i => (d i).qDiff || (d i).rDiff) (delta_k (c := c)) ?_
  intro i h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Known.seen (fun _ _ e => congrArg GR.hi ((fit i).knownQ h e)) 2
  · obtain ⟨b, hb⟩ := (fit i).knownR (c := c) h
    exact (diagonal_entries hb).2

private theorem without_W (fit : ∀ i, Fits (vertices s i) (d i)) :
    min 2 ((delta s).card + total d qDiff) ≤ count (agree c s) 0 ∧
    total d p + total d rDiff ≤ count (agree c s) 1 := by
  constructor
  · refine line_count (delta s) (fun i => (d i).qDiff) (delta_p (c := c)) ?_
    intro i h
    exact Known.seen (fun _ _ e => congrArg GR.lo ((fit i).knownQ h e)) 0
  · rw [← combine p rDiff (by intro a; cases a <;> decide)]
    refine count_ge (d := fun i => (d i).p || (d i).rDiff) ?_
    intro i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (point_entries (known_pt ((fit i).lone h))).1
    · obtain ⟨b, hb⟩ := (fit i).knownR (c := c) h
      exact (diagonal_entries hb).1

private theorem with_W (fit : ∀ i, Fits (vertices s i) (d i))
    (hw : ∀ i, Known (agree c s) (W i)) :
    min 2 ((delta s).card + (total d qDiff + total d rDiff + total d p)) ≤
      count (agree c s) 0 ∧ 2 ≤ count (agree c s) 1 := by
  constructor
  · rw [← combine qDiff rDiff (by intro a; cases a <;> decide),
      ← combine (fun a => qDiff a || rDiff a) p (by intro a; cases a <;> decide)]
    refine line_count (delta s) (fun i => (d i).qDiff || (d i).rDiff || (d i).p)
      (delta_p (c := c)) ?_
    intro i h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h)|h
    · exact Known.seen (fun _ _ e => congrArg GR.lo ((fit i).knownQ h e)) 0
    · obtain ⟨b, hb⟩ := (fit i).knownR (c := c) h
      exact Known.seen (fun _ _ e => congrArg GR.lo (from_W hb (hw i) e)) 0
    · exact (point_at_W (known_pt ((fit i).lone h)) (hw i)).seen 0
  · refine count_ge (d := fun _ => true) ?_
    exact fun i _ => Known.seen (fun _ _ e => congrArg GR.lo (hw i e)) 1

/-- A signed difference becomes W when two points of Δ determine the value at Qᵢ.
Within a single plane this replacement is already made in Fits.knownW. -/
private theorem replace_R (fit : ∀ i, Fits (vertices s i) (d i))
    (hd : (delta s).card = 2) (hr : 0 < total d rDiff) :
    ∀ i, Known (agree c s) (W i) := by
  obtain ⟨i, hi⟩ := positive hr
  obtain ⟨b, hb⟩ := (fit i).knownR (c := c) hi
  obtain ⟨j, hj, k, hk, ne⟩ := Finset.one_lt_card.mp (show 1 < (delta s).card by omega)
  apply exchange (to_W hb _)
  intro x y e
  exact c.line_pair ne (e _ (mem_delta.mp hj)) (e _ (mem_delta.mp hk)) i

/-- Each four-set avoiding the small circuits determines eight entries
of a triangular row. We count the five pairs of pivots with and without
the value at W. -/
theorem basis_readings (c : Parameter K) (hs : s.card = 4) (hi : ∀ t ⊆ s, ¬Small t) :
    ∃ R : Readings K, ∀ x y, (∀ e ∈ s, c.f e x = c.f e y) →
      ∀ j ∈ R.I, x j + R.g j x = y j + R.g j y := by
  obtain ⟨d, fit, hd, hw, hq, size⟩ := shapes hs hi
  change total d wDiff ≤ 1 at hw
  obtain ⟨n, hqr, hv⟩ := sizes size
  obtain ⟨ha, hh⟩ := retained (c := c) fit
  have hk := projected (c := c) fit
  apply readings_of_count (H := agree c s)
  by_cases w : 0 < total d wDiff
  · obtain ⟨i, hi⟩ := positive w
    obtain ⟨hp, hw'⟩ := with_W fit (exchange ((fit i).knownW (c := c) hi))
    omega
  by_cases many : 2 < (delta s).card + total d qDiff + total d rDiff
  · have hd' : (delta s).card = 2 := by omega
    have hq' : total d qDiff = 0 := by simp [total, hq hd']
    obtain ⟨hp, hw'⟩ := with_W fit (replace_R (c := c) fit hd' (by omega))
    omega
  · obtain ⟨hp, hw'⟩ := without_W (c := c) fit
    omega

end Entropic
