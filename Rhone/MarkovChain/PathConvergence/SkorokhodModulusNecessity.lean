/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.SkorokhodModulusCompactness
public import Rhone.MarkovChain.PathConvergence.SkorokhodCadlagOscillation

/-! # Necessity of the separated-mesh modulus on compact horizons -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped ENNReal

theorem exists_separatedMeshOscillationBound {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 < T) (p : D T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, separatedMeshOscillationBound p δ ε := by
  classical
  obtain ⟨A,ρ,hρ,hOsc⟩ := exists_finiteCut_smallOscillation p hε
  let S := Set.Icc (0 : ℝ) T
  let s₀ : S := ⟨0,le_rfl,hT.le⟩
  let s₁ : S := ⟨T,hT.le,le_rfl⟩
  let c := ρ/2
  have hc : 0 < c := half_pos hρ
  let C : Finset S := Finset.univ.image (fun k : Fin (⌊T/c⌋₊ + 1) =>
    ⟨(k.val : ℝ)*c,by positivity,
      (le_div_iff₀ hc).mp ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans
        (Nat.floor_le (div_nonneg hT.le hc.le)))⟩)
  let B := insert s₀ (insert s₁ (A ∪ C))
  have h0 : s₀ ∈ B := Finset.mem_insert_self _ _
  have h1 : s₁ ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 2 ≤ B.card := Finset.one_lt_card.2 ⟨s₀,h0,s₁,h1,(show s₀ < s₁ from hT).ne⟩
  obtain ⟨n,hn⟩ : ∃ n, B.card = n+2 := ⟨B.card-2,by omega⟩
  let b := B.orderEmbOfFin hn
  have hmono : StrictMono b := (B.orderEmbOfFin hn).strictMono
  have hb0 : b 0 = s₀ := by
    have hne : B.Nonempty := ⟨s₀,h0⟩
    have he : B.min' hne = s₀ := le_antisymm (Finset.min'_le _ _ h0) (B.min' hne).property.1
    exact (Finset.orderEmbOfFin_zero hn (by omega)).trans he
  have hb1 : b (Fin.last (n+1)) = s₁ := by
    have hne : B.Nonempty := ⟨s₁,h1⟩
    have he : B.max' hne = s₁ := le_antisymm (B.max' hne).property.2 (Finset.le_max' _ _ h1)
    exact (Finset.orderEmbOfFin_last hn (by omega)).trans he
  let a : StrictTimeMesh n T := ⟨b,hmono,congrArg Subtype.val hb0,congrArg Subtype.val hb1⟩
  have hsmall : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i j : Fin (n+2), i < j →
      z < (b j : ℝ) - b i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hpos : 0 < (b j : ℝ) - b i := sub_pos.mpr (hmono hij)
      have he : ∀ᶠ z : ℝ in 𝓝[>] 0, z < (b j : ℝ) - b i :=
        nhdsWithin_le_nhds (gt_mem_nhds hpos)
      exact he.mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ hz => (hij hz).elim
  obtain ⟨δ,hδ,hdist⟩ := ((show ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z from
    self_mem_nhdsWithin).and hsmall).exists
  refine ⟨δ,hδ,n,a,fun i j hij => ?_,?_⟩
  · have hz := hdist i j hij
    change (b i : ℝ) + δ ≤ b j
    linarith
  · intro t j hj hafter
    have hno (x : S) (hx : x ∈ B) : x ∉ Set.Ioc (b j) t := by
      have hx' : x ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i,rfl⟩ := hx'
      rintro ⟨hli,hri⟩
      exact (not_lt_of_ge hri) (hafter i ((hmono.lt_iff_lt).mp hli))
    have htnear : dist (b j) t < ρ := by
      by_contra! hfar
      change ρ ≤ |(b j : ℝ) - t| at hfar
      have hj' : (b j : ℝ) ≤ t := hj
      rw [abs_of_nonpos (sub_nonpos.mpr hj')] at hfar
      let k := ⌊(b j : ℝ)/c⌋₊ + 1
      have hk₀ : (b j : ℝ) < (k : ℝ)*c := by
        apply (div_lt_iff₀ hc).mp
        exact_mod_cast Nat.lt_floor_add_one ((b j : ℝ)/c)
      have hk₁ : (k : ℝ)*c ≤ (t : ℝ) := by
        have h := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (b j).property.1 hc.le))
        have hk' : (k : ℝ)*c = (⌊(b j : ℝ)/c⌋₊ : ℝ)*c+c := by
          dsimp [k]; push_cast; ring
        rw [hk']
        dsimp [c] at *
        linarith
      have hkT : (k : ℝ)*c ≤ T := hk₁.trans t.property.2
      have hk : k ≤ ⌊T/c⌋₊ := Nat.le_floor ((le_div_iff₀ hc).mpr hkT)
      let x : S := ⟨(k : ℝ)*c,by positivity,hkT⟩
      have hxC : x ∈ C := Finset.mem_image.mpr ⟨⟨k,Nat.lt_succ_of_le hk⟩,Finset.mem_univ _,rfl⟩
      exact hno x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hxC)))
        ⟨hk₀,hk₁⟩
    rw [dist_comm]
    exact (hOsc (b j) t hj htnear (fun x hx =>
      hno x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))))).le

theorem separatedMeshOscillationBound.mono_spacing {T : ℝ} {E : Type*} [MetricSpace E]
    {p : D T E} {δ δ' ε : ℝ} (h : separatedMeshOscillationBound p δ ε) (hδ : δ' ≤ δ) :
    separatedMeshOscillationBound p δ' ε := by
  obtain ⟨n,a,hsep,hosc⟩ := h
  exact ⟨n,a,fun i j hij => (add_le_add_right hδ _).trans (hsep i j hij),hosc⟩

theorem exists_open_uniform_separatedMeshOscillation {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 < T) (p : D T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (D T E), IsOpen U ∧ p ∈ U ∧
      ∃ δ > 0, ∀ q ∈ U, separatedMeshOscillationBound q δ ε := by
  obtain ⟨δ,hδ,n,a,hsep,hosc⟩ := exists_separatedMeshOscillationBound hT p
    (show 0 < ε/3 by positivity)
  let d := min 1 (ε/3)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  let U := {q : D T E | compactJ1LogDist q p < d}
  let L : MetricSpace (D T E) := compactJ1LogMetric hT.le
  have hU : @IsOpen (D T E)
      (External.RandomTrees.Skorokhod.instMetricSpace (T := T) (E := E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U := by
    exact Eq.mp (congrArg (fun t => @IsOpen (D T E) t U)
      (compactJ1LogMetric_topology (E := E) hT.le)) (@Metric.isOpen_ball _ L.toPseudoMetricSpace p d)
  have hp : p ∈ U := by
    change compactJ1LogDist p p < d
    simpa only [compactJ1LogDist_self] using hd
  refine ⟨U,hU,hp,Real.exp (-1) * δ,mul_pos (Real.exp_pos _) hδ,?_⟩
  intro q hq
  obtain ⟨e,he,ha⟩ := exists_logBudget_lt_of_logDist_lt (show compactJ1LogDist q p < d from hq)
  obtain ⟨_,σ,_,hs,hval⟩ := ha.symm
  have hbot : (σ (a.val 0) : ℝ) = 0 := by
    have he : a.val 0 = ⟨0,le_rfl,hT.le⟩ := Subtype.ext a.property.2.1
    rw [he,TimeChange.apply_zero _ hT.le]
  have htop : (σ (a.val (Fin.last (n+1))) : ℝ) = T := by
    have he : a.val (Fin.last (n+1)) = ⟨T,hT.le,le_rfl⟩ := Subtype.ext a.property.2.2
    rw [he,TimeChange.apply_top _ hT.le]
  let b : StrictTimeMesh n T := ⟨σ ∘ a.val, σ.strictMono.comp a.property.1, hbot, htop⟩
  refine ⟨n,b,?_,?_⟩
  · intro i j hij
    have hz := (hs (a.val i) (a.val j) (a.property.1.monotone hij.le)).1
    have hi : e ≤ 1 := he.le.trans (min_le_left _ _)
    have hgap : δ ≤ (a.val j : ℝ) - a.val i := by linarith [hsep i j hij]
    have hm₁ := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-1)).le
    have hn : 0 ≤ (a.val j : ℝ) - a.val i := sub_nonneg.mpr (a.property.1.monotone hij.le)
    have hm₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hi)) hn
    change (σ (a.val i) : ℝ) + Real.exp (-1)*δ ≤ σ (a.val j)
    linarith
  · intro t j hj hu
    let t' := σ.symm t
    change σ (a.val j) ≤ t at hj
    have ht' : a.val j ≤ t' := σ.le_iff_le.mp (by simpa [t'] using hj)
    have ha' : ∀ i, j < i → t' < a.val i := by
      intro i hi
      apply σ.lt_iff_lt.mp
      have hh := hu i hi
      change t < σ (a.val i) at hh
      simpa [t'] using hh
    have h1 := hval (a.val j)
    have h2 := hval t'
    rw [σ.apply_symm_apply] at h2
    have h3 := hosc t' j ht' ha'
    have htri := dist_triangle4 (q t) (p t') (p (a.val j)) (q (σ (a.val j)))
    rw [dist_comm (q t) (p t')] at htri
    have he' := he.le.trans (min_le_right 1 (ε/3))
    change dist (q t) (q (σ (a.val j))) ≤ ε
    linarith

theorem uniform_separatedMeshOscillation_of_isCompact {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 < T) {F : Set (D T E)} (hF : IsCompact F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ F, separatedMeshOscillationBound p δ ε := by
  classical
  choose U hU hmem δ hδ hm using fun p : D T E =>
    exists_open_uniform_separatedMeshOscillation hT p hε
  have hcov : F ⊆ ⋃ p : D T E, U p := fun p _ => Set.mem_iUnion.mpr ⟨p,hmem p⟩
  obtain ⟨s,hs⟩ := hF.elim_finite_subcover U hU hcov
  by_cases hne : s.Nonempty
  · let W := s.image δ
    have hW : W.Nonempty := hne.image _
    let d := W.min' hW
    have hd : 0 < d := by
      obtain ⟨p,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
      exact (hδ p).trans_eq he
    refine ⟨d,hd,fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact (hm q p hpq).mono_spacing (Finset.min'_le W _ (Finset.mem_image_of_mem δ hq))
  · refine ⟨1,zero_lt_one,fun p hp => ?_⟩
    obtain ⟨q,hq,_⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact (hne ⟨q,hq⟩).elim

theorem isCompact_closure_stateValues_of_isCompact {T : ℝ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] (hT : 0 < T) {F : Set (D T E)} (hF : IsCompact F) :
    IsCompact (closure {x : E | ∃ p ∈ F, ∃ t, p t = x}) := by
  classical
  let L : MetricSpace (D T E) := compactJ1LogMetric hT.le
  have hc : @IsCompact _ L.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F := by
    rw [compactJ1LogMetric_topology]
    exact hF
  have htF := @IsCompact.totallyBounded _ L.toPseudoMetricSpace.toUniformSpace _ hc
  have ht : TotallyBounded {x : E | ∃ p ∈ F, ∃ t, p t = x} := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨s,hs,hsC⟩ := (@Metric.totallyBounded_iff _ L.toPseudoMetricSpace F).mp htF
      (ε/3) (by positivity)
    choose n a ha using fun p : D T E => (show ∃ n, ∃ a : StrictTimeMesh n T,
        TimeMeshControlsOscillation a p (ε/3) from by
      obtain ⟨_,_,n,a,_,ha⟩ := exists_separatedMeshOscillationBound hT p
        (show 0 < ε/3 by positivity)
      exact ⟨n,a,ha⟩)
    let B (p : D T E) : Set E := Set.range (fun i : Fin (n p + 2) => p ((a p).val i))
    let K : Set E := ⋃ p ∈ s, B p
    have hK : K.Finite := hs.biUnion fun p _ => Set.finite_range _
    refine ⟨K,hK,?_⟩
    rintro _ ⟨p,hp,t,rfl⟩
    obtain ⟨q,hq,hpq⟩ := Set.mem_iUnion₂.mp (hsC hp)
    obtain ⟨b,hb,hbound⟩ := exists_logBudget_lt_of_logDist_lt
      (show compactJ1LogDist p q < ε/3 from hpq)
    obtain ⟨_,σ,_,_,hσ⟩ := hbound
    let z : E := timeMeshPath (a q) (fun i => q ((a q).val i)) (σ t)
    have hnear : dist (q (σ t)) z ≤ ε/3 :=
      timeMeshPath_approx_of_controlsOscillation (a q) q (ha q) (σ t)
    have hz : z ∈ B q := by
      simp only [z,timeMeshPath,coe_mk,timeMeshStep]
      exact Set.mem_range_self _
    exact Set.mem_iUnion₂.mpr ⟨z,Set.mem_iUnion₂.mpr ⟨q,hq,hz⟩,
      show dist (p t) z < ε by linarith [dist_triangle (p t) (q (σ t)) z,hσ t]⟩
  exact ht.closure.isCompact_of_isClosed isClosed_closure

theorem isCompact_closure_iff_compactContainment_separatedMeshOscillation
    {T : ℝ} {E : Type*} [MetricSpace E] [CompleteSpace E]
    (hT : 0 < T) (F : Set (D T E)) :
    IsCompact (closure F) ↔
      (∃ B : Set E, IsCompact B ∧ ∀ p ∈ F, ∀ t, p t ∈ B) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ p ∈ F, separatedMeshOscillationBound p δ ε) := by
  constructor
  · intro hc
    refine ⟨⟨_,isCompact_closure_stateValues_of_isCompact hT hc,fun p hp t =>
      subset_closure ⟨p,subset_closure hp,t,rfl⟩⟩,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hm⟩ := uniform_separatedMeshOscillation_of_isCompact hT hc hε
    exact ⟨δ,hδ,fun p hp => hm p (subset_closure hp)⟩
  · rintro ⟨⟨B,hB,hC⟩,hm⟩
    exact isCompact_closure_of_compactContainment_separatedMeshOscillation hT.le F hB hC hm

theorem isTightMeasureSet_iff_compactContainment_separatedMeshOscillation
    {T : ℝ} {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace (D T E)]
    (hT : 0 < T) (M : Set (Measure (D T E))) :
    IsTightMeasureSet M ↔
      (∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
        ∀ μ ∈ M, μ {p : D T E | ∀ t, p t ∈ B}ᶜ ≤ η) ∧
      (∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
        ∀ μ ∈ M, μ {p | separatedMeshOscillationBound p δ ε}ᶜ ≤ η) := by
  constructor
  · intro h
    have ht := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h
    constructor
    · intro η hη
      obtain ⟨K,hK,hμ⟩ := ht η hη
      let B := closure {x : E | ∃ p ∈ K, ∃ t, p t = x}
      refine ⟨B,isCompact_closure_stateValues_of_isCompact hT hK,fun μ h => ?_⟩
      have hsub : K ⊆ {p : D T E | ∀ t, p t ∈ B} := by
        intro p hp t
        apply subset_closure
        exact ⟨p,hp,t,rfl⟩
      exact (measure_mono (Set.compl_subset_compl.2 hsub)).trans (hμ μ h)
    · intro ε hε η hη
      obtain ⟨K,hK,hμ⟩ := ht η hη
      obtain ⟨δ,hδ,hm⟩ := uniform_separatedMeshOscillation_of_isCompact hT hK hε
      exact ⟨δ,hδ,fun μ h => (measure_mono (Set.compl_subset_compl.2 hm)).trans (hμ μ h)⟩
  · rintro ⟨hB,hm⟩
    exact isTightMeasureSet_of_compactContainment_separatedMeshOscillation hT.le M hB hm

end Rhone.MarkovChain
