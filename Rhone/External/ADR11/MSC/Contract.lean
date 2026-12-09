/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/MSC/Contract.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_msc_contract_contract_sum <- ADR11.contract_sum,
    Rhone.ADR11.port_msc_contract_contract_sum_congr <- ADR11.contract_sum_congr,
    Rhone.ADR11.port_msc_contract_contract_sum_mul <- ADR11.contract_sum_mul,
    Rhone.ADR11.port_msc_contract_contract_sum_sum <- ADR11.contract_sum_sum,
    Rhone.ADR11.port_msc_contract_contract_sum_singleton <- ADR11.contract_sum_singleton,
    Rhone.ADR11.port_msc_contract_contract_sum_union <- ADR11.contract_sum_union,
    Rhone.ADR11.childClusters_erase_of_notMem <- ADR11.childClusters_erase_of_notMem,
    Rhone.ADR11.IsHierarchy.childClusters_erase_of_mem <-
    ADR11.IsHierarchy.childClusters_erase_of_mem, Rhone.ADR11.IsHierarchy.erase <-
    ADR11.IsHierarchy.erase, Rhone.ADR11.sampledForest_mono <- ADR11.sampledForest_mono,
    Rhone.ADR11.port_msc_contract_contract_forestDist_eq <- ADR11.contract_forestDist_eq,
    Rhone.ADR11.forestDist_erase_of_len_eq_zero <- ADR11.forestDist_erase_of_len_eq_zero,
    Rhone.ADR11.forestDist_eq_of_subset_of_len_eq_zero <-
    ADR11.forestDist_eq_of_subset_of_len_eq_zero,
    Rhone.ADR11.unrootedDistOf_eq_of_subset_of_len_eq_zero <-
    ADR11.unrootedDistOf_eq_of_subset_of_len_eq_zero,
    Rhone.ADR11.SpeciesTree.forestDist_eq_of_subset <- ADR11.SpeciesTree.forestDist_eq_of_subset,
    Rhone.ADR11.SpeciesTree.rootedDist_eq_of_subset <- ADR11.SpeciesTree.rootedDist_eq_of_subset,
    Rhone.ADR11.SpeciesTree.unrootedDist_eq_of_subset <-
    ADR11.SpeciesTree.unrootedDist_eq_of_subset, Rhone.ADR11.continuous_kingmanTransition_apply <-
    ADR11.continuous_kingmanTransition_apply, Rhone.ADR11.continuous_forestDist <-
    ADR11.continuous_forestDist, Rhone.ADR11.continuous_unrootedDistOf <-
    ADR11.continuous_unrootedDistOf, Rhone.ADR11.SpeciesTree.tendsto_unrootedDistOf <-
    ADR11.SpeciesTree.tendsto_unrootedDistOf, Rhone.ADR11.lim_tendsto_rootedDist <-
    ADR11.lim_tendsto_rootedDist
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.MSC.Basic

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

section Sums

variable {ι : Type*} [DecidableEq ι] {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:56 ADR11.contract_sum”. -/
noncomputable def port_msc_contract_contract_sum (T : Finset ι) (φ : ι → Finset (Finset L) → ℝ)
    (w : Finset (Finset L) → ℝ) : ℝ :=
  ∑ f : T → Finset (Finset L), (∏ B : T, φ B (f B)) * w (univ.sup f)

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:60 ADR11.contract_sum_congr”. -/
theorem port_msc_contract_contract_sum_congr {T : Finset ι} {φ φ' : ι → Finset (Finset L) → ℝ}
    {w w' : Finset (Finset L) → ℝ} (hφ : ∀ B ∈ T, φ B = φ' B) (hw : ∀ F, w F = w' F) :
    port_msc_contract_contract_sum T φ w = port_msc_contract_contract_sum T φ' w' := by
  unfold port_msc_contract_contract_sum
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hw]
  congr 1
  exact Finset.prod_congr rfl fun B _ => by rw [hφ B B.2]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:69 ADR11.contract_sum_mul”. -/
theorem port_msc_contract_contract_sum_mul (T : Finset ι) (φ : ι → Finset (Finset L) → ℝ)
    (w : Finset (Finset L) → ℝ) (c : ℝ) :
    port_msc_contract_contract_sum T φ w * c = port_msc_contract_contract_sum T φ (fun F => w F *
      c) := by
  unfold port_msc_contract_contract_sum
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:76 ADR11.contract_sum_sum”. -/
theorem port_msc_contract_contract_sum_sum {κ : Type*} (S : Finset κ) (T : Finset ι)
    (φ : ι → Finset (Finset L) → ℝ) (w : κ → Finset (Finset L) → ℝ) :
    ∑ k ∈ S, port_msc_contract_contract_sum T φ (w k) = port_msc_contract_contract_sum T φ (fun F
      => ∑ k ∈ S, w k F) := by
  unfold port_msc_contract_contract_sum
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:83 ADR11.contract_sum_singleton”. -/
theorem port_msc_contract_contract_sum_singleton (D : ι) (φ : ι → Finset (Finset L) → ℝ)
    (w : Finset (Finset L) → ℝ) : port_msc_contract_contract_sum {D} φ w = ∑ x, φ D x * w x := by
  unfold port_msc_contract_contract_sum
  let e : Finset (Finset L) ≃ (({D} : Finset ι) → Finset (Finset L)) :=
    { toFun := fun x _ => x
      invFun := fun f => f ⟨D, mem_singleton_self D⟩
      left_inv := fun x => rfl
      right_inv := fun f => by
        funext ⟨B, hB⟩
        rw [mem_singleton] at hB
        subst hB
        rfl }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∏ B : ({D} : Finset ι), φ B (e x B) = φ D x := by
    rw [Fintype.prod_unique]
    rfl
  have h2 : univ.sup (e x) = x := Finset.sup_const univ_nonempty x
  rw [h1, h2]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:104 ADR11.contract_sum_union”. -/
theorem port_msc_contract_contract_sum_union {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂)
    (φ : ι → Finset (Finset L) → ℝ) (w : Finset (Finset L) → ℝ) :
    port_msc_contract_contract_sum (T₁ ∪ T₂) φ w =
      port_msc_contract_contract_sum T₁ φ (fun F₁ => port_msc_contract_contract_sum T₂ φ (fun F₂
        => w (F₁ ∪ F₂))) := by
  unfold port_msc_contract_contract_sum
  rw [← (Equiv.piFinsetUnion (fun _ : ι => Finset (Finset L)) h).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f₂ _ => ?_
  set g := Equiv.piFinsetUnion (fun _ : ι => Finset (Finset L)) h (f₁, f₂) with hg
  have hl : ∀ (B : ι) (hB : B ∈ T₁), g ⟨B, mem_union_left _ hB⟩ = f₁ ⟨B, hB⟩ :=
    fun B hB => Equiv.piFinsetUnion_left _ h hB _
  have hr : ∀ (B : ι) (hB : B ∈ T₂), g ⟨B, mem_union_right _ hB⟩ = f₂ ⟨B, hB⟩ :=
    fun B hB => Equiv.piFinsetUnion_right _ h hB _
  have hprod : ∏ B : ↥(T₁ ∪ T₂), φ B (g B) =
      (∏ B : T₁, φ B (f₁ B)) * ∏ B : T₂, φ B (f₂ B) := by
    rw [← Fintype.prod_equiv (Equiv.Finset.union T₁ T₂ h)
      (fun x => φ (Equiv.Finset.union T₁ T₂ h x) (g (Equiv.Finset.union T₁ T₂ h x))) _
      (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun B _ => ?_
      rw [Equiv.Finset.union_inl, hl B B.2]
    · refine Finset.prod_congr rfl fun B _ => ?_
      rw [Equiv.Finset.union_inr, hr B B.2]
  have hsup : univ.sup g = univ.sup f₁ ∪ univ.sup f₂ := by
    ext C
    simp only [mem_union, Finset.mem_sup, mem_univ, true_and]
    constructor
    · rintro ⟨⟨B, hB⟩, hC⟩
      rcases mem_union.1 hB with hB1 | hB2
      · exact Or.inl ⟨⟨B, hB1⟩, by rwa [← hl B hB1]⟩
      · exact Or.inr ⟨⟨B, hB2⟩, by rwa [← hr B hB2]⟩
    · rintro (⟨⟨B, hB⟩, hC⟩ | ⟨⟨B, hB⟩, hC⟩)
      · exact ⟨⟨B, mem_union_left _ hB⟩, by rwa [hl B hB]⟩
      · exact ⟨⟨B, mem_union_right _ hB⟩, by rwa [hr B hB]⟩
  rw [hprod, hsup, mul_assoc]

end Sums

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:149 ADR11.childClusters_erase_of_notMem”. -/
theorem childClusters_erase_of_notMem {H : Finset (Finset X)} {A D : Finset X}
    (hD : D ∉ childClusters H A) : childClusters (H.erase D) A = childClusters H A := by
  ext E
  rw [mem_childClusters, mem_childClusters]
  constructor
  · rintro ⟨hE, hEA, hmax⟩
    refine ⟨mem_of_mem_erase hE, hEA, fun C hC hEC hCA => ?_⟩
    by_cases hCD : C = D
    · subst hCD
      have hex : ∃ C' ∈ H, C ⊂ C' ∧ C' ⊂ A := by
        by_contra hno
        exact hD (mem_childClusters.2 ⟨hC, hCA, fun C' hC' h1 h2 => hno ⟨C', hC', h1, h2⟩⟩)
      obtain ⟨C', hC', h1, h2⟩ := hex
      exact hmax C' (mem_erase.2 ⟨(ne_of_ssubset h1).symm, hC'⟩) (hEC.trans h1) h2
    · exact hmax C (mem_erase.2 ⟨hCD, hC⟩) hEC hCA
  · rintro ⟨hE, hEA, hmax⟩
    refine ⟨mem_erase.2 ⟨?_, hE⟩, hEA, fun C hC => hmax C (mem_of_mem_erase hC)⟩
    rintro rfl
    exact hD (mem_childClusters.2 ⟨hE, hEA, hmax⟩)

/--
Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:171 ADR11.IsHierarchy.childClusters_erase_of_mem”.
-/
theorem IsHierarchy.childClusters_erase_of_mem {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A D : Finset X} (hD : D ∈ childClusters H A) :
    childClusters (H.erase D) A = childClusters H D ∪ (childClusters H A).erase D := by
  obtain ⟨hDH, hDA, hDmax⟩ := mem_childClusters.1 hD
  ext E
  rw [mem_union, mem_erase (s := childClusters H A), mem_childClusters, mem_childClusters,
    mem_childClusters]
  constructor
  · rintro ⟨hE, hEA, hmax⟩
    obtain ⟨hED, hEH⟩ := mem_erase.1 hE
    by_cases hc : ∃ C ∈ H, E ⊂ C ∧ C ⊂ A
    · obtain ⟨C, hC, hEC, hCA⟩ := hc
      have hCD : C = D := by
        by_contra hne
        exact hmax C (mem_erase.2 ⟨hne, hC⟩) hEC hCA
      refine Or.inl ⟨hEH, hCD ▸ hEC, fun C' hC' h1 h2 => ?_⟩
      exact hmax C' (mem_erase.2 ⟨ne_of_ssubset h2, hC'⟩) h1 (h2.trans hDA)
    · exact Or.inr ⟨hED, hEH, hEA, fun C hC hEC hCA => hc ⟨C, hC, hEC, hCA⟩⟩
  · rintro (⟨hEH, hED, hmax⟩ | ⟨hED, hEH, hEA, hmax⟩)
    · refine ⟨mem_erase.2 ⟨ne_of_ssubset hED, hEH⟩, hED.trans hDA, fun C hC hEC hCA => ?_⟩
      obtain ⟨hCD, hCH⟩ := mem_erase.1 hC
      obtain ⟨e, he⟩ := hH.2.2.1 E hEH
      rcases hH.2.2.2 C hCH D hDH with h | h | h
      · exact hmax C hCH hEC (lt_of_le_of_ne h hCD)
      · exact hDmax C hCH (lt_of_le_of_ne h (Ne.symm hCD)) hCA
      · exact Finset.disjoint_left.1 h (hEC.subset he) (hED.subset he)
    · exact ⟨mem_erase.2 ⟨hED, hEH⟩, hEA, fun C hC => hmax C (mem_of_mem_erase hC)⟩

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:200 ADR11.IsHierarchy.erase”. -/
theorem IsHierarchy.erase {H : Finset (Finset X)} (hH : IsHierarchy H) {D : Finset X}
    (hDu : D ≠ univ) (hDx : ∀ x, D ≠ {x}) : IsHierarchy (H.erase D) :=
  ⟨mem_erase.2 ⟨hDu.symm, hH.1⟩, fun x => mem_erase.2 ⟨(hDx x).symm, hH.2.1 x⟩,
    fun A hA => hH.2.2.1 A (mem_of_mem_erase hA),
    fun A hA B hB => hH.2.2.2 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)⟩

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:208 ADR11.sampledForest_mono”. -/
theorem sampledForest_mono (s : L → X) {A B : Finset X} (h : A ⊆ B) :
    sampledForest s A ⊆ sampledForest s B := by
  intro C hC
  obtain ⟨l, hl, rfl⟩ := mem_sampledForest.1 hC
  exact mem_sampledForest.2 ⟨l, h hl, rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:216 ADR11.contract_forestDist_eq”. -/
theorem port_msc_contract_contract_forestDist_eq (H : Finset (Finset X)) (len : Finset X → ℝ) (s :
    L → X)
    (A : Finset X) (G : Finset (Finset L)) :
    forestDist H len s A G = port_msc_contract_contract_sum (childClusters H A) (forestDist H len s)
      (fun F => populationKernel len A (F ∪ sampledForest s A) G) := by
  rw [forestDist]
  rfl

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:228 ADR11.forestDist_erase_of_len_eq_zero”. -/
theorem forestDist_erase_of_len_eq_zero {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} {D : Finset X} (hDu : D ≠ univ) (hlen : len D = 0) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) :
    forestDist (H.erase D) len s A G = forestDist H len s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  have ih' : ∀ B ∈ childClusters (H.erase D) A,
      forestDist (H.erase D) len s B = forestDist H len s B :=
    fun B hB => funext fun G => ih B (mem_childClusters.1 hB).2.1 G
  rw [port_msc_contract_contract_forestDist_eq, port_msc_contract_contract_forestDist_eq H]
  refine (port_msc_contract_contract_sum_congr ih' fun _ => rfl).trans ?_
  by_cases hD : D ∈ childClusters H A
  · have hDA : D ⊆ A := (mem_childClusters.1 hD).2.1.subset
    have hdisj : Disjoint (childClusters H D) ((childClusters H A).erase D) := by
      refine Finset.disjoint_left.2 fun E hE hE' => ?_
      exact (mem_childClusters.1 (mem_of_mem_erase hE')).2.2 D (mem_childClusters.1 hD).1
        (mem_childClusters.1 hE).2.1 (mem_childClusters.1 hD).2.1
    have hK : ∀ F x, populationKernel (L := L) len D F x = if F = x then 1 else 0 := by
      intro F x
      rw [populationKernel, ite_eq_right hDu, hlen, kingmanTransition_zero, Matrix.one_apply]
    have hφD : ∀ x, forestDist H len s D x = port_msc_contract_contract_sum (childClusters H D)
        (forestDist H len s) (fun F => if F ∪ sampledForest s D = x then 1 else 0) := by
      intro x
      rw [port_msc_contract_contract_forestDist_eq]
      exact port_msc_contract_contract_sum_congr (fun _ _ => rfl) fun F => hK _ x
    have hw : ∀ F F₂ : Finset (Finset L),
        populationKernel len A (F ∪ sampledForest s D ∪ F₂ ∪ sampledForest s A) G =
          populationKernel len A (F ∪ F₂ ∪ sampledForest s A) G := by
      intro F F₂
      rw [union_right_comm F, union_assoc (F ∪ F₂),
        union_eq_right.2 (sampledForest_mono s hDA)]
    calc port_msc_contract_contract_sum (childClusters (H.erase D) A) (forestDist H len s)
          (fun F => populationKernel len A (F ∪ sampledForest s A) G)
        = port_msc_contract_contract_sum (childClusters H D ∪ (childClusters H A).erase D)
          (forestDist H len s)
          (fun F => populationKernel len A (F ∪ sampledForest s A) G) := by
          rw [hH.childClusters_erase_of_mem hD]
      _ = port_msc_contract_contract_sum (childClusters H D) (forestDist H len s) (fun F₁ =>
            port_msc_contract_contract_sum ((childClusters H A).erase D) (forestDist H len s)
              (fun F₂ => populationKernel len A (F₁ ∪ F₂ ∪ sampledForest s A) G)) :=
          port_msc_contract_contract_sum_union hdisj _ _
      _ = port_msc_contract_contract_sum (childClusters H D) (forestDist H len s) (fun F =>
            ∑ x, (if F ∪ sampledForest s D = x then 1 else 0) *
              port_msc_contract_contract_sum ((childClusters H A).erase D) (forestDist H len s)
                (fun F₂ => populationKernel len A (x ∪ F₂ ∪ sampledForest s A) G)) := by
          refine port_msc_contract_contract_sum_congr (fun _ _ => rfl) fun F => ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
          exact port_msc_contract_contract_sum_congr (fun _ _ => rfl) fun F₂ => (hw F F₂).symm
      _ = ∑ x, port_msc_contract_contract_sum (childClusters H D) (forestDist H len s)
            (fun F => if F ∪ sampledForest s D = x then 1 else 0) *
              port_msc_contract_contract_sum ((childClusters H A).erase D) (forestDist H len s)
                (fun F₂ => populationKernel len A (x ∪ F₂ ∪ sampledForest s A) G) := by
          rw [← port_msc_contract_contract_sum_sum]
          exact Finset.sum_congr rfl fun x _ => (port_msc_contract_contract_sum_mul _ _ _ _).symm
      _ = ∑ x, forestDist H len s D x *
              port_msc_contract_contract_sum ((childClusters H A).erase D) (forestDist H len s)
                (fun F₂ => populationKernel len A (x ∪ F₂ ∪ sampledForest s A) G) := by
          simp only [hφD]
      _ = port_msc_contract_contract_sum (childClusters H A) (forestDist H len s)
            (fun F => populationKernel len A (F ∪ sampledForest s A) G) := by
          rw [← port_msc_contract_contract_sum_singleton]
          conv_rhs => rw [← insert_erase hD, insert_eq]
          exact (port_msc_contract_contract_sum_union (disjoint_singleton_left.2 (notMem_erase D
            _)) _
            (fun F => populationKernel len A (F ∪ sampledForest s A) G)).symm
  · rw [childClusters_erase_of_notMem hD]

/--
Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:296 ADR11.forestDist_eq_of_subset_of_len_eq_zero”.
-/
theorem forestDist_eq_of_subset_of_len_eq_zero {H₀ H : Finset (Finset X)} (hH₀ : IsHierarchy H₀)
    (hH : IsHierarchy H) (hsub : H₀ ⊆ H) {len : Finset X → ℝ}
    (hlen : ∀ D ∈ H, D ∉ H₀ → len D = 0) (s : L → X) (A : Finset X) (G : Finset (Finset L)) :
    forestDist H len s A G = forestDist H₀ len s A G := by
  obtain ⟨n, hn⟩ : ∃ n, #(H \ H₀) = n := ⟨_, rfl⟩
  induction n generalizing H with
  | zero =>
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    rw [Subset.antisymm hn hsub]
  | succ n ih =>
    obtain ⟨D, hD⟩ : (H \ H₀).Nonempty := card_pos.1 (by omega)
    obtain ⟨hDH, hDH₀⟩ := mem_sdiff.1 hD
    have hDu : D ≠ univ := fun e => hDH₀ (e ▸ hH₀.1)
    have hDx : ∀ x, D ≠ {x} := fun x e => hDH₀ (e ▸ hH₀.2.1 x)
    rw [← forestDist_erase_of_len_eq_zero hH hDu (hlen D hDH hDH₀) s A G]
    refine ih (hH.erase hDu hDx)
      (fun B hB => mem_erase.2 ⟨fun e => hDH₀ (e ▸ hB), hsub hB⟩)
      (fun B hB hB₀ => hlen B (mem_of_mem_erase hB) hB₀) ?_
    rw [erase_sdiff_comm, card_erase_of_mem hD, hn, Nat.add_sub_cancel]

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:317
ADR11.unrootedDistOf_eq_of_subset_of_len_eq_zero”. -/
theorem unrootedDistOf_eq_of_subset_of_len_eq_zero {H₀ H : Finset (Finset X)}
    (hH₀ : IsHierarchy H₀) (hH : IsHierarchy H) (hsub : H₀ ⊆ H) {len : Finset X → ℝ}
    (hlen : ∀ D ∈ H, D ∉ H₀ → len D = 0) (s : L → X) (T : Finset (Finset L)) :
    unrootedDistOf H len s T = unrootedDistOf H₀ len s T := by
  unfold unrootedDistOf
  simp_rw [forestDist_eq_of_subset_of_len_eq_zero hH₀ hH hsub hlen s univ]

/--
Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:327 ADR11.SpeciesTree.forestDist_eq_of_subset”. -/
theorem SpeciesTree.forestDist_eq_of_subset (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) {len : Finset X → ℝ}
    (hσ : ∀ A ∈ σ.clusters, A ≠ univ → len A = σ.length A)
    (hlen : ∀ D ∈ H, D ∉ σ.clusters → len D = 0) (s : L → X) {A : Finset X}
    (hA : A ∈ σ.clusters) (G : Finset (Finset L)) :
    forestDist H len s A G = forestDist σ.clusters σ.length s A G := by
  rw [forestDist_eq_of_subset_of_len_eq_zero σ.isHierarchy hH hsub hlen s A G]
  exact forestDist_congr_len hσ s hA G

/--
Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:337 ADR11.SpeciesTree.rootedDist_eq_of_subset”. -/
theorem SpeciesTree.rootedDist_eq_of_subset (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) {len : Finset X → ℝ}
    (hσ : ∀ A ∈ σ.clusters, A ≠ univ → len A = σ.length A)
    (hlen : ∀ D ∈ H, D ∉ σ.clusters → len D = 0) (s : L → X) (G : Finset (Finset L)) :
    forestDist H len s univ G = σ.rootedDist s G :=
  σ.forestDist_eq_of_subset hH hsub hσ hlen s σ.univ_mem G

/--
Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:345 ADR11.SpeciesTree.unrootedDist_eq_of_subset”.
-/
theorem SpeciesTree.unrootedDist_eq_of_subset (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) {len : Finset X → ℝ}
    (hσ : ∀ A ∈ σ.clusters, A ≠ univ → len A = σ.length A)
    (hlen : ∀ D ∈ H, D ∉ σ.clusters → len D = 0) (s : L → X) (T : Finset (Finset L)) :
    unrootedDistOf H len s T = σ.unrootedDist s T := by
  unfold unrootedDistOf SpeciesTree.unrootedDist
  simp_rw [σ.rootedDist_eq_of_subset hH hsub hσ hlen s]

set_option backward.isDefEq.respectTransparency false in
/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:357 ADR11.continuous_kingmanTransition_apply”.
-/
theorem continuous_kingmanTransition_apply (F G : Finset (Finset L)) :
    Continuous fun t : ℝ => kingmanTransition t F G := by
  open scoped Matrix.Norms.Operator in
  have h : Continuous fun t : ℝ => NormedSpace.exp (t • (kingmanGenerator (L := L))) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (continuous_apply G).comp ((continuous_apply F).comp h)

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:365 ADR11.continuous_forestDist”. -/
theorem continuous_forestDist (H : Finset (Finset X)) {len : ℝ → Finset X → ℝ}
    (hlen : ∀ A, Continuous fun ε => len ε A) (s : L → X) (A : Finset X)
    (G : Finset (Finset L)) : Continuous fun ε => forestDist H (len ε) s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  have h : (fun ε => forestDist H (len ε) s A G) = fun ε =>
      ∑ f : childClusters H A → Finset (Finset L),
        (∏ B : childClusters H A, forestDist H (len ε) s B (f B)) *
          populationKernel (len ε) A (univ.sup f ∪ sampledForest s A) G := by
    funext ε
    rw [forestDist]
  rw [h]
  refine continuous_finsetSum _ fun f _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun B _ => ih B (mem_childClusters.1 B.2).2.1 (f B)
  · by_cases hA : A = univ
    · simp only [populationKernel, hA, ↓reduceIte]
      exact continuous_const
    · simp only [populationKernel, hA, ↓reduceIte]
      exact (continuous_kingmanTransition_apply _ G).comp (hlen A)

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:386 ADR11.continuous_unrootedDistOf”. -/
theorem continuous_unrootedDistOf (H : Finset (Finset X)) {len : ℝ → Finset X → ℝ}
    (hlen : ∀ A, Continuous fun ε => len ε A) (s : L → X) (T : Finset (Finset L)) :
    Continuous fun ε => unrootedDistOf H (len ε) s T := by
  unfold unrootedDistOf
  exact continuous_finsetSum _ fun G _ =>
    continuous_if_const _ (fun _ => continuous_forestDist H hlen s univ G) fun _ =>
      continuous_const

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:397 ADR11.SpeciesTree.tendsto_unrootedDistOf”.
-/
theorem SpeciesTree.tendsto_unrootedDistOf (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) (s : L → X) (T : Finset (Finset L)) :
    Filter.Tendsto
      (fun ε : ℝ => unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else ε) s T)
      (nhds 0) (nhds (σ.unrootedDist s T)) := by
  have hcont : Continuous fun ε : ℝ =>
      unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else ε) s T :=
    continuous_unrootedDistOf H
      (fun A => continuous_if_const _ (fun _ => continuous_const) fun _ => continuous_id) s T
  have h0 : unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else (0 : ℝ)) s T =
      σ.unrootedDist s T :=
    σ.unrootedDist_eq_of_subset hH hsub (fun A hA _ => ite_eq_left hA)
      (fun D _ hD => ite_eq_right hD) s T
  rw [← h0]
  exact hcont.tendsto 0

/-- Source: vu_le2026_adr11, “ADR11/MSC/Contract.lean:416 ADR11.lim_tendsto_rootedDist”. -/
theorem lim_tendsto_rootedDist (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) (s : L → X) (G : Finset (Finset L)) :
    Filter.Tendsto
      (fun ε : ℝ => forestDist H (fun A => if A ∈ σ.clusters then σ.length A else ε) s univ G)
      (nhds 0) (nhds (σ.rootedDist s G)) := by
  have hcont : Continuous fun ε : ℝ =>
      forestDist H (fun A => if A ∈ σ.clusters then σ.length A else ε) s univ G :=
    continuous_forestDist H
      (fun A => continuous_if_const _ (fun _ => continuous_const) fun _ => continuous_id) s univ G
  have h0 : forestDist H (fun A => if A ∈ σ.clusters then σ.length A else (0 : ℝ)) s univ G =
      σ.rootedDist s G :=
    σ.rootedDist_eq_of_subset hH hsub (fun A hA _ => ite_eq_left hA)
      (fun D _ hD => ite_eq_right hD) s G
  rw [← h0]
  exact hcont.tendsto 0

end Rhone.ADR11
