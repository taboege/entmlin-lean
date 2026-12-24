module

public import Entropic.Rotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Simultaneous recovery by addition

Suppose that the coordinates in any set meeting every member of a family
`𝒟` determine the input. After taking finitely many copies, we construct
one function that supplies `b` extra symbols per copy. It allows recovery
from any set of coordinates missing at most `b` members of `𝒟`.

We first handle one missing member in `unit`. The induction in `many`
applies this case to unions of members of the original family.
-/

@[expose] public section

namespace Entropic

open Finset Function
variable {V Ω K : Type} [Fintype V] [DecidableEq V] [AddCommGroup K]

namespace Recovery

private theorem missing_summand {ι : Type} [Fintype ι] (d : ι) {f g : ι → K}
    (sum : ∑ i, f i = ∑ i, g i) (rest : ∀ i, i ≠ d → f i = g i) : f d = g d := by
  classical
  have eq : ∑ i ∈ univ.erase d, f i = ∑ i ∈ univ.erase d, g i :=
    sum_congr rfl fun i hi => rest i (mem_erase.mp hi).1
  rw [← sum_erase_add _ f (mem_univ d), ← sum_erase_add _ g (mem_univ d), eq] at sum
  exact add_left_cancel sum

/-- One extra symbol per copy suffices when at most one member is missed.
The auxiliary value `W` is available in every copy. In the induction it
consists of the symbols already supplied in the preceding step. -/
private theorem unit {L : Type} (η : V → Ω → K) (W : Ω → L)
    (𝒟 : Finset (Finset V)) (hne : ∀ D ∈ 𝒟, D.Nonempty)
    (hdet : ∀ x y, W x = W y → (∀ D ∈ 𝒟, ∃ i ∈ D, η i x = η i y) → x = y) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Z : (T → Ω) → T → K),
      ∀ J : Finset V, (𝒟.filter fun D => Disjoint J D).card ≤ 1 →
        ∀ x y, Z x = Z y → (∀ t, W (x t) = W (y t)) →
          (∀ i ∈ J, ∀ t, η i (x t) = η i (y t)) → x = y := by
  classical
  -- One copy for each ordering of the sets J that miss exactly one member.
  let ι := {J : Finset V // (𝒟.filter fun D => Disjoint J D).card = 1}
  let T := Orders ι
  have : Nonempty T := ⟨Fintype.equivFin ι⟩
  -- For each D, rotate the sets meeting D. The summand for D uses
  -- coordinate v D π in the copy indexed by the rotated order r D π.
  choose r v onto hv fixed first using
    (fun D : 𝒟 => rotate (fun j : ι => j.val) D.val (hne _ D.property))
  let term (x : T → Ω) (π : T) (D : 𝒟) := η (v D π) (x (r D π))
  let Z (x : T → Ω) (π : T) := ∑ D : 𝒟, term x π D
  refine ⟨T, inferInstance, this, Z, ?_⟩
  intro J hJ x y hz hw known
  funext σ
  by_cases none : (𝒟.filter fun D => Disjoint J D).card = 0
  · apply hdet _ _ (hw σ)
    intro D hD
    obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp (card_filter_eq_zero_iff.mp none D hD)
    exact ⟨i, hd, known i hi σ⟩
  let j : ι := ⟨J, by omega⟩
  -- Recover copies in order of the position of J.
  induction σ using (measure (fun π : T => (π j).val)).wf.induction with
  | h σ earlier =>
    apply hdet _ _ (hw σ)
    intro D hD
    by_cases hit : ¬Disjoint J D
    · obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp hit
      exact ⟨i, hd, known i hi σ⟩
    -- D is the unique missed member. Choose the sum whose D term uses copy σ.
    have hd := not_not.mp hit
    let d : 𝒟 := ⟨D, hD⟩
    obtain ⟨π, rfl⟩ := onto d σ
    refine ⟨v d π, hv d π, missing_summand d (f := term x π) (g := term y π) (congrFun hz π) ?_⟩
    intro c hc
    have meets : ¬Disjoint J c.val := by
      intro h
      exact hc (Subtype.ext (card_le_one_iff.mp hJ
        (mem_filter.mpr ⟨c.property, h⟩) (mem_filter.mpr ⟨hD, hd⟩)))
    -- Each other term is known on J or comes from a copy already recovered.
    rcases first c π j meets with h | h
    · exact known _ h _
    · have lt : r c π j < r d π j := by rwa [fixed d π j hd]
      exact congrArg (η (v c π)) (earlier (r c π) lt)

omit [Fintype V] in
/-- At the step from b to b + 1 we take unions of b + 1 distinct members.
A transversal misses at most b old members, and a set missing at most b + 1
old members misses at most one new member. -/
private theorem unions (𝒟 : Finset (Finset V)) (hne : ∀ D ∈ 𝒟, D.Nonempty) (b : ℕ) :
    ∃ 𝒞 : Finset (Finset V), (∀ C ∈ 𝒞, C.Nonempty) ∧
      (∀ J : Finset V, (∀ C ∈ 𝒞, ¬Disjoint J C) →
        (𝒟.filter fun D => Disjoint J D).card ≤ b) ∧
      ∀ J : Finset V, (𝒟.filter fun D => Disjoint J D).card ≤ b + 1 →
        (𝒞.filter fun C => Disjoint J C).card ≤ 1 := by
  let 𝒞 := (𝒟.powersetCard (b+1)).image fun B => B.biUnion id
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
    obtain ⟨D, hD⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨i, hi⟩ := hne D (hs hD)
    exact ⟨i, mem_biUnion.mpr ⟨D, hD, hi⟩⟩
  · intro J hit
    by_contra! h
    obtain ⟨B, hs, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    have mem : B.biUnion id ∈ 𝒞 := mem_image_of_mem _ (mem_powersetCard.mpr
      ⟨hs.trans (filter_subset _ _), hc⟩)
    obtain ⟨i, hi, hBi⟩ := not_disjoint_iff.mp (hit _ mem)
    obtain ⟨D, hD, hd⟩ := mem_biUnion.mp hBi
    exact disjoint_left.mp (mem_filter.mp (hs hD)).2 hi hd
  · intro J hj
    let missed := 𝒟.filter fun D => Disjoint J D
    have unique (C) (hC : C ∈ 𝒞.filter fun C => Disjoint J C) : C = missed.biUnion id := by
      obtain ⟨hC, hd⟩ := mem_filter.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
      have sub : B ⊆ missed := by
        intro D hD
        refine mem_filter.mpr ⟨hs hD, disjoint_left.mpr ?_⟩
        exact fun i hi hiD => disjoint_left.mp hd hi (mem_biUnion.mpr ⟨D, hD, hiD⟩)
      rw [eq_of_subset_of_card_le sub (hc.symm ▸ hj)]
    exact card_le_one.mpr fun C hC D hD => (unique C hC).trans (unique D hD).symm

/-- With an arbitrary finite type of copies, each induction step takes
the product of two index sets. -/
private theorem many (η : V → Ω → K) (𝒟 : Finset (Finset V))
    (hne : ∀ D ∈ 𝒟, D.Nonempty)
    (hdet : ∀ x y, (∀ D ∈ 𝒟, ∃ i ∈ D, η i x = η i y) → x = y) (b : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : (I → Ω) → I → Fin b → K),
      ∀ J : Finset V, (𝒟.filter fun D => Disjoint J D).card ≤ b →
        ∀ x y, Z x = Z y → (∀ i ∈ J, ∀ t, η i (x t) = η i (y t)) → x = y := by
  classical
  induction b with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => Fin.elim0, ?_⟩
    intro J hJ x y _ known
    funext t
    apply hdet
    intro D hD
    obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp
      (card_filter_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hJ) D hD)
    exact ⟨i, hd, known i hi _⟩
  | succ b ih =>
    obtain ⟨I, _, _, W, prev⟩ := ih
    obtain ⟨𝒞, h𝒞, transv, one⟩ := unions 𝒟 hne b
    -- Treat an entire I-tuple as one input, with one I-tuple of symbols per coordinate.
    let θ (v : V) (x : I → Ω) (i : I) := η v (x i)
    have det (x y : I → Ω) (hw : W x = W y)
        (he : ∀ C ∈ 𝒞, ∃ v ∈ C, θ v x = θ v y) : x = y := by
      let J := univ.filter fun v => θ v x = θ v y
      have hit (C) (hc : C ∈ 𝒞) : ¬Disjoint J C := by
        obtain ⟨v, hv, hv'⟩ := he C hc
        exact not_disjoint_iff.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv'⟩, hv⟩
      exact prev J (transv J hit) _ _ hw fun v hv => congrFun (mem_filter.mp hv).2
    obtain ⟨T, _, _, Z, recov⟩ := unit θ W 𝒞 h𝒞 det
    -- Append the b symbols from W to the new symbol from Z in each copy.
    let block (x : T × I → Ω) (t : T) (i : I) := x (t, i)
    let out (x : T × I → Ω) (p : T × I) : Fin (b+1) → K :=
      Fin.cons (Z (block x) p.1 p.2) (W (block x p.1) p.2)
    refine ⟨T × I, inferInstance, inferInstance, out, ?_⟩
    intro J hJ x y hz known
    have sum : Z (block x) = Z (block y) := by
      funext t i
      simpa only [out, Fin.cons_zero] using congrFun (congrFun hz (t, i)) 0
    have old (t) : W (block x t) = W (block y t) := by
      funext i j
      simpa only [out, Fin.cons_succ] using congrFun (congrFun hz (t, i)) j.succ
    have eq := recov J (one J hJ) _ _ sum old
      (fun v hv t => funext fun i => known v hv (t, i))
    funext p
    exact congrFun (congrFun eq p.1) p.2

end Recovery

/-- Simultaneous recovery for all sets missing at most `b` members of `𝒟`.
The hypothesis asserts that every transversal determines the input. -/
theorem recovery (η : V → Ω → K) (𝒟 : Finset (Finset V))
    (hne : ∀ D ∈ 𝒟, D.Nonempty)
    (hdet : ∀ x y, (∀ D ∈ 𝒟, ∃ i ∈ D, η i x = η i y) → x = y) (b : ℕ) :
    ∃ (n : ℕ) (_ : 0 < n) (Z : (Fin n → Ω) → Fin n → Fin b → K),
      ∀ J : Finset V, (𝒟.filter fun D => Disjoint J D).card ≤ b →
        ∀ x y, Z x = Z y → (∀ i ∈ J, ∀ t, η i (x t) = η i (y t)) → x = y := by
  obtain ⟨I, _, _, Z, recov⟩ := Recovery.many η 𝒟 hne hdet b
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, Fintype.card_pos, fun x t => Z (x ∘ e) (e.symm t), ?_⟩
  intro J hJ x y hz known
  have h : Z (x ∘ e) = Z (y ∘ e) := by
    funext i
    simpa using congrFun hz (e i)
  exact e.surjective.injective_comp_right (recov J hJ _ _ h fun i hi t => known i hi (e t))

end Entropic
