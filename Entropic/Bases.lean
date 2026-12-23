module

public import Entropic.Rank
public import Entropic.Law

/-!
# Balance from the basis and circuit checks

The argument does not presuppose the matroid axioms. Every maximal free
set determines all coordinates by line completion. Counting the samples
then forces its size to be four. The same reasoning on a restriction
reduces the fiber count to a subset of a basis.
-/

@[expose] public section

namespace Entropic
open Finset Function

variable {Ω Q : Type} (X : E → Ω → Q)

/-- On a small circuit each coordinate is a function of the others. -/
def Determines : Prop :=
  ∀ ⦃t⦄, Small t → ∀ e ∈ t, ∀ x y, (∀ i ∈ t, i ≠ e → X i x = X i y) → X e x = X e y

theorem complete (det : Determines X) {I s : Finset E} (hi : Free I)
    (short : I.card < 4) (blocked : ∀ e ∈ s, e ∉ I → ¬Free (insert e I))
    {x y : Ω} (h : proj X I x = proj X I y) : proj X s x = proj X s y := by
  apply proj_eq.mpr
  intro e he
  by_cases hmem : e ∈ I
  · exact proj_eq.mp h e hmem
  have hbad := blocked e he hmem
  rw [free_iff, card_insert_of_notMem hmem] at hbad
  have fail : ¬∀ t ⊆ insert e I, ¬Small t := fun a => hbad ⟨short, a⟩
  push Not at fail
  obtain ⟨t, sub, ht⟩ := fail
  have et : e ∈ t := by
    by_contra hn
    exact (free_iff.mp hi).2 t (fun i hi =>
      (mem_insert.mp (sub hi)).resolve_left (fun eq => hn (eq ▸ hi))) ht
  exact det ht e et x y fun i hi ne => proj_eq.mp h i ((mem_insert.mp (sub hi)).resolve_left ne)

/-- Below rank four, a maximal free subset determines the whole restriction. -/
theorem complete_short (det : Determines X) {I s : Finset E} (sub : I ⊆ s)
    (hi : Free I) (hr : I.card = rankN s) (short : I.card < 4)
    {x y : Ω} (h : proj X I x = proj X I y) : proj X s x = proj X s y := by
  apply complete X det hi short _ h
  intro e he hn free
  have le := free.le_rank (insert_subset he sub)
  rw [card_insert_of_notMem hn, hr] at le
  exact Nat.not_succ_le_self _ le

variable [Fintype Ω] [Fintype Q]

theorem extend_free (hq : 1 < Fintype.card Q) (size : Fintype.card Ω = Fintype.card Q ^ 4)
    (det : Determines X) (decode : ∀ B : Basis, Injective (proj X B.val))
    {I : Finset E} (hi : Free I) : ∃ B : Basis, I ⊆ B.val := by
  let choices := univ.filter fun s => Free s ∧ I ⊆ s
  obtain ⟨B, hb, max⟩ := choices.exists_max_image card
    ⟨I, mem_filter.mpr ⟨mem_univ _, hi, Subset.rfl⟩⟩
  obtain ⟨hB, hIB⟩ := (mem_filter.mp hb).2
  suffices B.card = 4 from ⟨⟨B, hB, this⟩, hIB⟩
  by_contra hne
  have short := lt_of_le_of_ne hB.1 hne
  have inj : Injective (proj X B) := by
    intro x y h
    apply decode firstBasis
    apply complete X det hB short _ h
    intro e _ he hnew
    have le := max (insert e B) (mem_filter.mpr
      ⟨mem_univ _, hnew, hIB.trans (subset_insert _ _)⟩)
    simp [card_insert_of_notMem he] at le
  have le := Fintype.card_le_of_injective _ inj
  rw [size, Fintype.card_fun, Fintype.card_coe, Nat.pow_le_pow_iff_right hq] at le
  exact short.not_ge le

/-- A basis together with Z parametrizes the sample space. The remaining
coordinates of the basis and Z parametrize each fiber over I. -/
theorem balance_subset {T : Type} [Fintype T] {I B : Finset E} (sub : I ⊆ B)
    (Z : Ω → T) (bij : Bijective fun x => (proj X B x, Z x)) (x : Ω) :
    (fiber (proj X I) x).card * Fintype.card Q ^ I.card = Fintype.card Ω := by
  let f := proj X I
  let g := fun x => (proj X (B \ I) x, Z x)
  have size := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] at size
  have split : Bijective fun x => (f x, g x) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro y z h
      have hg : g y = g z := congrArg Prod.snd h
      apply bij.injective
      refine Prod.ext (proj_eq.mpr ?_) (congrArg Prod.snd hg : Z y = Z z)
      intro i hi
      by_cases mem : i ∈ I
      · exact proj_eq.mp (congrArg Prod.fst h : f y = f z) i mem
      exact proj_eq.mp (congrArg Prod.fst hg) i (mem_sdiff.mpr ⟨hi, mem⟩)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
      rw [← mul_assoc, ← pow_add, add_comm, card_sdiff_add_card_eq_card sub, size]
  rw [fiber_size f g split, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    mul_right_comm, ← pow_add, card_sdiff_add_card_eq_card sub, size]

/-- On each basis the projection is a bijection. Its coordinates outside
a basis of s parametrize each fiber over s. -/
theorem balance (hq : 1 < Fintype.card Q) (size : Fintype.card Ω = Fintype.card Q ^ 4)
    (det : Determines X) (decode : ∀ B : Basis, Injective (proj X B.val)) :
    Balanced rankN X := by
  intro s x
  obtain ⟨I, sub, hi, hr⟩ := rankN_spec s
  obtain ⟨B, hIB⟩ := extend_free X hq size det decode hi
  have same : fiber (proj X s) x = fiber (proj X I) x := by
    ext y
    simp only [fiber, mem_filter, mem_univ, true_and]
    refine ⟨fun h => proj_eq.mpr fun i hi => proj_eq.mp h i (sub hi), ?_⟩
    intro h
    by_cases eq : I = B.val
    · rw [eq] at h
      exact congrArg _ (decode B h)
    have short : I.card < 4 := B.property.2 ▸
      card_lt_card (show I ⊂ B.val from ⟨hIB, fun p => eq (Subset.antisymm hIB p)⟩)
    exact complete_short X det sub hi hr short h
  rw [same, ← hr]
  apply balance_subset X hIB (fun _ => ())
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => decode B (congrArg Prod.fst h), by simp [size, B.property.2]⟩

end Entropic
