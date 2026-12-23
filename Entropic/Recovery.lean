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

A transversal of a family of subsets of the coordinate set determines the input.
For any `b`, one function supplies the missing information for every set of coordinates
that misses at most `b` members. The construction uses finitely many independent copies.
-/

@[expose] public section

namespace Entropic

open Finset Function
variable {V Ω K : Type} [Fintype V] [DecidableEq V] [AddCommGroup K]

namespace Recovery

/-- One extra symbol per copy. A function `W` of each copy is already available
when recovering from a transversal. This allows us to iterate the construction. -/
private theorem unit {L : Type} (η : V → Ω → K) (W : Ω → L)
    (𝒟 : Finset (Finset V)) (hne : ∀ D ∈ 𝒟, D.Nonempty)
    (hdet : ∀ x y, W x = W y → (∀ D ∈ 𝒟, ∃ i ∈ D, η i x = η i y) → x = y) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Z : (T → Ω) → T → K),
      ∀ J : Finset V, (𝒟.filter fun D => Disjoint J D).card ≤ 1 →
        ∀ x y, Z x = Z y → (∀ t, W (x t) = W (y t)) →
          (∀ i ∈ J, ∀ t, η i (x t) = η i (y t)) → x = y := by
  classical
  let ι := {J : Finset V // (𝒟.filter fun D => Disjoint J D).card = 1}
  let T := Orders ι
  have : Nonempty T := ⟨Fintype.equivFin ι⟩
  choose r v onto hv fixed first using
    (fun D : 𝒟 => rotate (fun j : ι => j.val) D.val (hne _ D.property))
  let term (x : T → Ω) (π : T) (D : 𝒟) := η (v D π) (x (r D π))
  let Z (x : T → Ω) (π : T) := ∑ D : 𝒟, term x π D
  refine ⟨T, inferInstance, this, Z, ?_⟩
  intro J hJ x y hz hw known
  by_cases he : (𝒟.filter fun D => Disjoint J D).card = 1
  · let j : ι := ⟨J, he⟩
    -- A first disagreement in the position of J cannot occur.
    by_contra hxy
    let bad := univ.filter fun π => x π ≠ y π
    have hb : bad.Nonempty := by
      obtain ⟨π, hp⟩ := Function.ne_iff.mp hxy
      exact ⟨π, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    obtain ⟨σ, hσ, hmin⟩ := bad.exists_min_image (fun π => π j) hb
    apply (mem_filter.mp hσ).2
    apply hdet _ _ (hw σ)
    intro D hD
    by_cases hd : Disjoint J D
    · let d : 𝒟 := ⟨D, hD⟩
      obtain ⟨π, rfl⟩ := onto d σ
      have eq (c : 𝒟) (hc : c ≠ d) : term x π c = term y π c := by
        have hit : ¬Disjoint J c.val := by
          intro h
          apply hc
          exact Subtype.ext (card_le_one_iff.mp hJ
            (mem_filter.mpr ⟨c.property, h⟩) (mem_filter.mpr ⟨hD, hd⟩))
        rcases first c π j hit with h | h
        · exact known _ h _
        · have earlier : x (r c π) = y (r c π) := by
            by_contra hn
            have le := hmin _ (mem_filter.mpr ⟨mem_univ _, hn⟩)
            rw [fixed d π j hd] at le
            exact h.not_ge le
          unfold term
          rw [earlier]
      have same := congrFun hz π
      unfold Z at same
      have rest : ∑ c ∈ univ.erase d, term x π c = ∑ c ∈ univ.erase d, term y π c :=
        sum_congr rfl fun c hc => eq c (mem_erase.mp hc).1
      rw [← sum_erase_add _ _ (mem_univ d), ← sum_erase_add _ (term y π) (mem_univ d),
        rest] at same
      exact ⟨v d π, hv d π, add_left_cancel same⟩
    obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp hd
    exact ⟨i, hd, known i hi _⟩
  · funext π
    apply hdet _ _ (hw π)
    intro D hD
    have hz : (𝒟.filter fun D => Disjoint J D).card = 0 := by omega
    obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp (card_filter_eq_zero_iff.mp hz D hD)
    exact ⟨i, hd, known i hi _⟩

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
    let θ (v : V) (x : I → Ω) (i : I) := η v (x i)
    have det (x y : I → Ω) (hw : W x = W y)
        (he : ∀ C ∈ 𝒞, ∃ v ∈ C, θ v x = θ v y) : x = y := by
      let J := univ.filter fun v => θ v x = θ v y
      have hit (C) (hc : C ∈ 𝒞) : ¬Disjoint J C := by
        obtain ⟨v, hv, hv'⟩ := he C hc
        exact not_disjoint_iff.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv'⟩, hv⟩
      exact prev J (transv J hit) _ _ hw fun v hv => congrFun (mem_filter.mp hv).2
    obtain ⟨T, _, _, Z, recov⟩ := unit θ W 𝒞 h𝒞 det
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
