/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1ModulusTightness
public import Rhone.MarkovChain.PathConvergence.SkorokhodModulusNecessity
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1GlobalClocks
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LogComplete

/-! # Separated mesh oscillation with flexible horizon endpoints -/

public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal ENNReal Uniformity

def halfLineFlexibleMeshOscillationBound {E : Type*} [MetricSpace E]
    (p : HalfLineCadlag E) (R δ ε : ℝ) : Prop :=
  ∃ H : ℝ, R < H ∧ H < R+1 ∧ separatedMeshOscillationBound (p.restrict H) δ ε

private theorem exists_later_continuityCut {E : Type*} [MetricSpace E]
    (p : HalfLineCadlag E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ H : ℝ, R < H ∧ H < R+1 ∧ ∃ hH : 0 ≤ H, ContinuousAt p.val ⟨H,hH⟩ := by
  let bad : Set ℝ := (fun t : ℝ≥0 => (t : ℝ)) '' {t | ¬ ContinuousAt p.val t}
  have hb : bad.Countable := (countable_not_continuousAt_of_rightContinuous
    p.property.isRightContinuous).image _
  obtain ⟨H,hH,hgood⟩ : ∃ H ∈ Set.Ioo R (R+1), H ∉ bad := by
    by_contra! hn
    have he := Cardinal.Real.Ioo_countable_iff.mp (hb.mono hn)
    linarith
  have hH₀ : 0 ≤ H := hR.trans hH.1.le
  refine ⟨H,hH.1,hH.2,hH₀,?_⟩
  by_contra hn
  exact hgood ⟨⟨H,hH₀⟩,hn,rfl⟩

theorem uniform_flexibleMeshOscillation_of_isCompact_averagedHalfLine {E : Type*}
    [MetricSpace E] {F : Set (HalfLineCadlag E)}
    (hF : @IsCompact _ (averagedHalfLineTopology E) F) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ F, halfLineFlexibleMeshOscillationBound p R δ ε := by
  classical
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  have he (p : HalfLineCadlag E) : ∃ U : Set (HalfLineCadlag E), IsOpen U ∧ p ∈ U ∧
      ∃ δ > 0, ∀ q ∈ U, halfLineFlexibleMeshOscillationBound q R δ ε := by
    obtain ⟨H,h₁,h₂,_,hp⟩ := exists_later_continuityCut p hR
    have hH : 0 < H := hR.trans_lt h₁
    obtain ⟨V,hV,hpV,δ,hδ,hm⟩ :=
      exists_open_uniform_separatedMeshOscillation hH (p.restrict H) hε
    let P : HalfLineCadlag E → D H E := fun q => q.restrict H
    let U := interior (P ⁻¹' V)
    have hC := continuousAt_averagedHalfLine_restrict hH hp
    have hU : p ∈ U := mem_interior_iff_mem_nhds.mpr (hC (hV.mem_nhds hpV))
    refine ⟨U,isOpen_interior,hU,δ,hδ,fun q hq => ?_⟩
    have hq' : q ∈ P ⁻¹' V := interior_subset hq
    exact ⟨H,h₁,h₂,hm _ hq'⟩
  choose U hU hmem δ hδ hm using he
  obtain ⟨s,hs⟩ := hF.elim_finite_subcover U hU (fun p _ => Set.mem_iUnion.mpr ⟨p,hmem p⟩)
  by_cases hne : s.Nonempty
  · let W := s.image δ
    have hW : W.Nonempty := hne.image _
    let d := W.min' hW
    have hd : 0 < d := by
      obtain ⟨p,_,he'⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
      exact (hδ p).trans_eq he'
    refine ⟨d,hd,fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    obtain ⟨H,h₁,h₂,hb⟩ := hm q p hpq
    exact ⟨H,h₁,h₂,hb.mono_spacing (Finset.min'_le W _ (Finset.mem_image_of_mem δ hq))⟩
  · refine ⟨1,zero_lt_one,fun p hp => ?_⟩
    obtain ⟨q,hq,_⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact (hne ⟨q,hq⟩).elim

private def clampHalfLineTime {T : ℝ} (hT : 0 ≤ T) (t : ℝ≥0) : Set.Icc (0 : ℝ) T :=
  ⟨min (t : ℝ) T,le_min t.property hT,min_le_right _ _⟩

private theorem continuous_clampHalfLineTime {T : ℝ} (hT : 0 ≤ T) :
    Continuous (clampHalfLineTime hT) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

private theorem isCadlag_constTail {T : ℝ} {E : Type*} [TopologicalSpace E]
    (hT : 0 ≤ T) (p : D T E) : IsCadlag (p ∘ clampHalfLineTime hT) := by
  let cl := clampHalfLineTime hT
  let c : Set.Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
  have he (t : ℝ≥0) (ht : T ≤ (t : ℝ)) : cl t = c := Subtype.ext (min_eq_right ht)
  have hlt (t : ℝ≥0) (ht : (t : ℝ) ≤ T) : (cl t : ℝ) = t := min_eq_left ht
  constructor
  · intro t
    rcases lt_or_ge (t : ℝ) T with ht | ht
    · have hN : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < T :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht)
      have hc : Tendsto cl (𝓝[>] t) (𝓝[>] cl t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clampHalfLineTime hT).continuousWithinAt,?_⟩
        filter_upwards [hN,(self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)] with s hs hts
        change (cl t : ℝ) < cl s
        rw [hlt t ht.le,hlt s hs.le]
        exact hts
      have hright : Tendsto p (𝓝[>] cl t) (𝓝 (p (cl t))) := (isCadlag p).isRightContinuous (cl t)
      exact hright.comp hc
    · have hc : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (p ∘ cl) s = (p ∘ cl) t := by
        filter_upwards [(self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)] with s hs
        exact congrArg p (he s (ht.trans (show (t : ℝ) < s from hs).le) |>.trans (he t ht).symm)
      exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hc)
  · intro t
    rcases le_or_gt (t : ℝ) T with ht | ht
    · obtain ⟨l,hl⟩ := (isCadlag p).tendsto_nhdsLT (cl t)
      refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr ⟨
        (continuous_clampHalfLineTime hT).continuousWithinAt,?_⟩)⟩
      filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hs
      have hs' : (s : ℝ) < t := hs
      change (cl s : ℝ) < cl t
      rw [hlt t ht,hlt s (hs'.le.trans ht)]
      exact hs'
    · refine ⟨p c,tendsto_const_nhds.congr' ?_⟩
      have hN : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, T < (s : ℝ) :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht)
      exact hN.mono fun s hs => (congrArg p (he s hs.le)).symm

noncomputable def HalfLineCadlag.ofCompactConstTail {T : ℝ} {E : Type*} [TopologicalSpace E]
    (hT : 0 ≤ T) (p : D T E) : HalfLineCadlag E :=
  ⟨p ∘ clampHalfLineTime hT,isCadlag_constTail hT p⟩

theorem HalfLineCadlag.ofCompactConstTail_apply_le {T : ℝ} {E : Type*} [TopologicalSpace E]
    (hT : 0 ≤ T) (p : D T E) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) :
    (HalfLineCadlag.ofCompactConstTail hT p).val t = p ⟨t,t.property,ht⟩ := by
  change p (clampHalfLineTime hT t) = _
  exact congrArg p (Subtype.ext (min_eq_left ht))

private theorem ofCompactConstTail_apply_ge {T : ℝ} {E : Type*} [TopologicalSpace E]
    (hT : 0 ≤ T) (p : D T E) (t : ℝ≥0) (ht : T ≤ (t : ℝ)) :
    (HalfLineCadlag.ofCompactConstTail hT p).val t = p ⟨T,hT,le_rfl⟩ := by
  change p (clampHalfLineTime hT t) = _
  exact congrArg p (Subtype.ext (min_eq_right ht))

theorem continuous_averagedHalfLine_ofCompactConstTail {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 ≤ T) : @Continuous _ _ _ (averagedHalfLineTopology E)
      (HalfLineCadlag.ofCompactConstTail hT (E := E)) := by
  classical
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  apply continuous_iff_seqContinuous.mpr
  intro f p hf
  obtain ⟨σ,hm,ha⟩ := tendsto_iff_exists_timeChange.mp hf
  choose κ hκleft hκright using fun n => exists_halfLineTimeChange_extending (σ n)
  apply tendsto_averagedHalfLine_of_globalAlignment (σ := κ)
  intro H ε hε
  filter_upwards [hm.eventually_lt_const hε,ha.eventually_lt_const hε] with n hn₁ hn₂
  intro t _
  have hb : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) T => |(σ n s : ℝ)-s|) :=
    ⟨T,by rintro _ ⟨s,rfl⟩; exact TimeChange.abs_sub_le _ hT s⟩
  have hval (s : Set.Icc (0 : ℝ) T) : dist (f n (σ n s)) (p s) < ε := by
    have hbd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) T => dist (f n (σ n s)) (p s)) := by
      simp_rw [dist_comm (f n (σ n _))]
      exact bddAbove_range_dist p (f n) (σ n)
    exact (le_ciSup hbd s).trans_lt hn₂
  rcases le_or_gt (t : ℝ) T with ht | ht
  · rw [hκleft n t ht]
    let s : Set.Icc (0 : ℝ) T := ⟨t,t.property,ht⟩
    constructor
    · exact (le_ciSup hb s).trans_lt hn₁
    · change dist ((HalfLineCadlag.ofCompactConstTail hT (f n)).val
          (HalfLineCadlag.timeFromCompact (σ n s))) ((HalfLineCadlag.ofCompactConstTail hT p).val t) < ε
      have h₁ := HalfLineCadlag.ofCompactConstTail_apply_le hT (f n)
        (HalfLineCadlag.timeFromCompact (σ n s)) (σ n s).property.2
      have h₂ := HalfLineCadlag.ofCompactConstTail_apply_le hT p t ht
      rw [h₁,h₂]
      exact hval s
  · rw [hκright n t ht,dist_self]
    refine ⟨hε,?_⟩
    change dist ((HalfLineCadlag.ofCompactConstTail hT (f n)).val t)
      ((HalfLineCadlag.ofCompactConstTail hT p).val t) < ε
    rw [ofCompactConstTail_apply_ge hT (f n) t ht.le,ofCompactConstTail_apply_ge hT p t ht.le]
    have hz : σ n ⟨T,hT,le_rfl⟩ = ⟨T,hT,le_rfl⟩ := TimeChange.apply_top _ hT
    simpa only [hz] using hval ⟨T,hT,le_rfl⟩

theorem averagedLogStoppedDist_le_mul_of_uniformBound {E : Type*} [MetricSpace E]
    {H ε : ℝ} (hH : 0 ≤ H) (he : 0 ≤ ε) {p q : D H E}
    (h : ∀ t, dist (p t) (q t) ≤ ε) :
    averagedLogStoppedDist hH p q ≤ H * ε := by
  have hi : logCostIntegral hH p q ≤ ∫⁻ _ : ℝ in Set.Icc 0 H, ENNReal.ofReal ε := by
    apply lintegral_mono
    intro r
    apply ENNReal.ofReal_le_ofReal
    apply (min_le_right _ _).trans
    let a := cutoffOfReal hH r
    exact compactJ1LogDist_le_of_uniform_stateBound (stopAt p a) (stopAt q a) he
      (fun t => h (min t a))
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul he] at hi
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    ((ENNReal.toReal_ofReal (mul_nonneg he hH)).trans (mul_comm _ _))

theorem exists_horizon_for_averagedLogHalfLineMetric {E : Type*} [MetricSpace E] {ε : ℝ}
    (he : 0 < ε) :
    ∃ H : ℝ≥0, 0 < H ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p q : HalfLineCadlag E,
      (∀ t ≤ H, dist (p.val t) (q.val t) ≤ δ) →
      @dist _ (averagedLogHalfLineMetric E).toDist p q < ε := by
  have hm : {z : HalfLineCadlag E × HalfLineCadlag E |
      @dist _ (averagedLogHalfLineMetric E).toDist z.1 z.2 < ε} ∈
      𝓤[averagedLogHalfLineUniformity E] :=
    @Metric.dist_mem_uniformity _ (averagedLogHalfLineMetric E).toPseudoMetricSpace ε he
  rw [averagedLogHalfLineUniformity, iInf_uniformity] at hm
  obtain ⟨I,hI,V,hV,hIV⟩ := Filter.mem_iInf.mp hm
  classical
  let K := hI.toFinset.sup id
  let H : ℝ≥0 := ⟨windowEnd K, (windowEnd_pos K).le⟩
  have hpH : 0 < H := windowEnd_pos K
  have hV' (j : I) : ∃ d : ℝ, 0 < d ∧
      ∀ p q : HalfLineCadlag E,
        averagedLogStoppedDist (windowEnd_pos j).le (p.restrict (windowEnd j))
          (q.restrict (windowEnd j)) < d → (p,q) ∈ V j := by
    have h := hV j
    rw [uniformity_comap, Filter.mem_comap] at h
    obtain ⟨U,hU,hUv⟩ := h
    let M := averagedLogStoppedPseudoMetric (E := E) (windowEnd_pos j).le
    obtain ⟨d,hd,hdU⟩ := (@Metric.uniformity_basis_dist _ M).mem_iff.mp hU
    exact ⟨d,hd,fun p q h => hUv (hdU h)⟩
  choose d hd hdd using hV'
  let : Fintype I := hI.fintype
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j : I, b < d j :=
    eventually_all.mpr fun j => nhdsWithin_le_nhds (gt_mem_nhds (hd j))
  obtain ⟨b,hb,hbig⟩ := (hpos.and hsmall).exists
  refine ⟨H,hpH,b / (2 * (H : ℝ)),by positivity,?_⟩
  intro p q hpq
  change (p,q) ∈ {z : HalfLineCadlag E × HalfLineCadlag E |
      @dist _ (averagedLogHalfLineMetric E).toDist z.1 z.2 < ε}
  rw [hIV, Set.mem_iInter]
  intro j
  apply hdd j
  have hHj : windowEnd j ≤ (H : ℝ) := by
    have hjK : (j : ℕ) ≤ K := Finset.le_sup (f := id) (hI.mem_toFinset.mpr j.property)
    exact add_le_add_left (by exact_mod_cast hjK) _
  have he' := averagedLogStoppedDist_le_mul_of_uniformBound (windowEnd_pos j).le
    (show 0 ≤ b / (2 * (H : ℝ)) by positivity)
    (p := p.restrict (windowEnd j)) (q := q.restrict (windowEnd j))
    (fun t => hpq ⟨t,t.property.1⟩ (t.property.2.trans hHj))
  have hHpos : 0 < (H : ℝ) := hpH
  calc
    _ ≤ windowEnd j * (b / (2 * (H : ℝ))) := he'
    _ ≤ (H : ℝ) * (b / (2 * (H : ℝ))) := mul_le_mul_of_nonneg_right hHj (by positivity)
    _ = b / 2 := by field_simp
    _ < d j := by linarith [hbig j]

private theorem exists_timeMeshPath_extended_horizon {T U δ : ℝ} {n : ℕ} {E : Type*}
    [TopologicalSpace E] (hδ : 0 < δ) (hTU : T + δ ≤ U)
    (a : StrictTimeMesh n T) (z : Fin (n+2) → E)
    (ha : ∀ i j, i < j → (a.val i : ℝ)+δ ≤ a.val j) :
    ∃ b : StrictTimeMesh (n+1) U, ∃ w : Fin (n+3) → E,
      (∀ j, w j ∈ Set.range z) ∧
      (∀ i j, i < j → (b.val i : ℝ)+δ ≤ b.val j) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        timeMeshPath b w (liftSkorokhodTime (by linarith : T ≤ U) t) =
          timeMeshPath a z t) := by
  classical
  have hTU' : T < U := by linarith
  have hU : 0 ≤ U := (a.val 0).property.1.trans ((a.val 0).property.2.trans hTU'.le)
  let top : Set.Icc (0 : ℝ) U := ⟨U,hU,le_rfl⟩
  let g : Fin (n+3) → Set.Icc (0 : ℝ) U := Fin.snoc (liftSkorokhodTime hTU'.le ∘ a.val) top
  have hsep : ∀ i j, i < j → (g i : ℝ)+δ ≤ g j := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        simp only [g,Fin.snoc_last,Fin.snoc_castSucc]
        exact ((add_le_add_left (a.val i).property.2 δ).trans hTU)
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last j).not_ge hij.le).elim
      | cast i =>
        simp only [g,Fin.snoc_castSucc]
        exact ha i j (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hmono : StrictMono g := by
    intro i j hij
    have hp := hsep i j hij
    exact (lt_add_of_pos_right _ hδ).trans_le hp
  have hstart : (g 0 : ℝ) = 0 := by simp only [g,Fin.snoc_apply_zero]; exact a.property.2.1
  have hend : (g (Fin.last ((n+1)+1)) : ℝ) = U := by simp only [g,Fin.snoc_last]; rfl
  let b : StrictTimeMesh (n+1) U := ⟨g,hmono,hstart,hend⟩
  let w : Fin (n+3) → E := Fin.snoc z (z (Fin.last (n+1)))
  refine ⟨b,w,?_ ,hsep,?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last => exact ⟨Fin.last (n+1), by simp only [w,Fin.snoc_last]⟩
    | cast j => exact ⟨j, by simp only [w,Fin.snoc_castSucc]⟩
  · intro t
    let A := Finset.univ.filter fun i => a.val i ≤ t
    have hA : A.Nonempty :=
      ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property.2.1.le.trans t.property.1⟩⟩
    let j := A.max' hA
    have hj : a.val j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
    have ha' (i : Fin (n+2)) (hi : j < i) : t < a.val i := by
      by_contra! ht
      exact hi.not_ge (Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))
    let tU := liftSkorokhodTime hTU'.le t
    have hj' : b.val j.castSucc ≤ tU := by
      change g j.castSucc ≤ tU
      simp only [g,Fin.snoc_castSucc]
      exact hj
    have ha'' (i : Fin (n+3)) (hi : j.castSucc < i) : tU < b.val i := by
      change tU < g i
      induction i using Fin.lastCases with
      | last =>
        simp only [g,Fin.snoc_last]
        exact t.property.2.trans_lt hTU'
      | cast i =>
        simp only [g,Fin.snoc_castSucc]
        exact ha' i (Fin.castSucc_lt_castSucc_iff.mp hi)
    change timeMeshStep b.val b.property.2.1 w tU = timeMeshStep a.val a.property.2.1 z t
    rw [timeMeshStep_eq_of_rank _ _ _ _ _ hj' ha'',
      timeMeshStep_eq_of_rank _ _ _ _ _ hj ha']
    simp only [w,Fin.snoc_castSucc]

theorem isCompact_closure_averagedHalfLine_of_cofinal_flexibleMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] (F : Set (HalfLineCadlag E))
    (hcontain : ∀ R : ℝ, 0 ≤ R → ∃ B : Set E, IsCompact B ∧
      ∀ p ∈ F, ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B)
    (hmesh : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ S ≥ R, ∃ δ > 0, ∀ p ∈ F,
      halfLineFlexibleMeshOscillationBound p S δ ε) :
    @IsCompact _ (averagedHalfLineTopology E) (@closure _ (averagedHalfLineTopology E) F) := by
  let L : MetricSpace (HalfLineCadlag E) := averagedLogHalfLineMetric E
  have hTot : @TotallyBounded _ L.toPseudoMetricSpace.toUniformSpace F := by
    apply (@Metric.totallyBounded_iff _ L.toPseudoMetricSpace F).mpr
    intro ε hε
    obtain ⟨H,_,b,hb,hnear⟩ := exists_horizon_for_averagedLogHalfLineMetric
      (E := E) (show 0 < ε/3 by positivity)
    obtain ⟨R,hHR,δ,hδ,hm⟩ := hmesh H H.property b hb
    let U := R+2
    have hU : 0 ≤ U := add_nonneg (H.property.trans hHR) (by norm_num)
    obtain ⟨B,hB,hF⟩ := hcontain U hU
    let d := min δ 1
    have hd : 0 < d := lt_min hδ zero_lt_one
    let A := {q : D U E | ∃ n ≤ ⌊U/d⌋₊, ∃ a : StrictTimeMesh n U,
      ∃ z : Fin (n+2) → E, (∀ i, z i ∈ B) ∧
      (∀ i j, i < j → (a.val i : ℝ) + d ≤ (a.val j : ℝ)) ∧ q = timeMeshPath a z}
    have hA : IsCompact A := isCompact_separated_timeMeshPaths_of_isCompact hd _ hB
    let C := HalfLineCadlag.ofCompactConstTail hU '' A
    have hC : @IsCompact _ L.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace C := by
      rw [averagedLogHalfLineUniformity_topology]
      exact @IsCompact.image (D U E) (HalfLineCadlag E) _ (averagedHalfLineTopology E) A _ hA
        (continuous_averagedHalfLine_ofCompactConstTail hU)
    have hCtot := @IsCompact.totallyBounded _ L.toPseudoMetricSpace.toUniformSpace _ hC
    obtain ⟨s,hs,hcover⟩ := (@Metric.totallyBounded_iff _ L.toPseudoMetricSpace C).mp hCtot
      (ε/3) (by positivity)
    refine ⟨s,hs,fun p hp => ?_⟩
    obtain ⟨T,hRT,hTU,n,a,ha,haOsc⟩ := hm p hp
    have hTd : T+d ≤ U := by
      have h := min_le_right δ (1 : ℝ)
      dsimp [d,U]
      linarith
    let z : Fin (n+2) → E := fun i => (p.restrict T) (a.val i)
    obtain ⟨a',z',hz',ha',hExt⟩ := exists_timeMeshPath_extended_horizon hd hTd a z
      (fun i j h => (add_le_add_right (min_le_left _ _) _).trans (ha i j h))
    let q := timeMeshPath a' z'
    let P := HalfLineCadlag.ofCompactConstTail hU q
    have hq : q ∈ A := ⟨n+1,separatedTimeMesh_index_le_floor hd a' ha',a',z',
      fun i => by
        obtain ⟨j,hj⟩ := hz' i
        rw [← hj]
        exact hF p hp ⟨a.val j,(a.val j).property.1⟩ ((a.val j).property.2.trans (by linarith)),
      ha',rfl⟩
    have hP : P ∈ C := ⟨q,hq,rfl⟩
    have hPQ : @dist _ L.toDist p P < ε/3 := by
      apply hnear p P
      intro t ht
      have ht' : (t : ℝ) ≤ T := (show (t : ℝ) ≤ (H : ℝ) from ht).trans (hHR.trans hRT.le)
      have htU : (t : ℝ) ≤ U := ht'.trans (by linarith)
      rw [HalfLineCadlag.ofCompactConstTail_apply_le hU q t htU]
      have he := hExt ⟨t,t.property,ht'⟩
      change q ⟨t,t.property,htU⟩ = _ at he
      rw [he]
      exact timeMeshPath_approx_of_controlsOscillation a (p.restrict T) haOsc ⟨t,t.property,ht'⟩
    obtain ⟨r,hr,hPr⟩ := Set.mem_iUnion₂.mp (hcover hP)
    have ht := @dist_triangle _ L.toPseudoMetricSpace p P r
    exact Set.mem_iUnion₂.mpr ⟨r,hr,show @dist _ L.toDist p r < ε by
      have hh : @dist _ L.toDist P r < ε/3 := hPr
      linarith⟩
  have hC : @IsCompact _ L.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@closure _ L.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F) := by
    let : UniformSpace (HalfLineCadlag E) := L.toPseudoMetricSpace.toUniformSpace
    let : CompleteSpace (HalfLineCadlag E) := completeSpace_averagedLogHalfLineMetric
    let : TopologicalSpace (HalfLineCadlag E) := L.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact hTot.closure.isCompact_of_isClosed isClosed_closure
  rw [averagedLogHalfLineUniformity_topology] at hC
  exact hC

theorem isCompact_closure_stateValues_until_of_isCompact_averagedHalfLine {E : Type*}
    [MetricSpace E] [CompleteSpace E] {F : Set (HalfLineCadlag E)}
    (hF : @IsCompact _ (averagedHalfLineTopology E) F) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closure {x : E | ∃ p ∈ F, ∃ t : ℝ≥0, (t : ℝ) ≤ R ∧ p.val t = x}) := by
  classical
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hex (p : HalfLineCadlag E) :
      ∃ U : Set (HalfLineCadlag E), IsOpen U ∧ p ∈ U ∧
      ∃ A : Set E, A.Finite ∧ ∀ q ∈ U, ∀ t : ℝ≥0, (t : ℝ) ≤ R →
        q.val t ∈ ⋃ x ∈ A, Metric.ball x ε := by
    obtain ⟨H,hRH,_,_,hpc⟩ := exists_later_continuityCut p hR
    have hH : 0 < H := hR.trans_lt hRH
    let f := p.restrict H
    let V := {q : D H E | compactJ1LogDist q f < ε/3}
    let U := interior ((fun q : HalfLineCadlag E => q.restrict H) ⁻¹' V)
    have hV : @IsOpen (D H E)
        (External.RandomTrees.Skorokhod.instMetricSpace (T := H) (E := E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace V := Eq.mp (congrArg (fun t => @IsOpen (D H E) t V)
      (compactJ1LogMetric_topology (E := E) hH.le))
      (@Metric.isOpen_ball _ (compactJ1LogMetric hH.le).toPseudoMetricSpace f (ε/3))
    have hfV : f ∈ V := by
      change compactJ1LogDist f f < ε/3
      rw [compactJ1LogDist_self]
      positivity
    have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr
      ((continuousAt_averagedHalfLine_restrict hH hpc) (hV.mem_nhds hfV))
    let C := closure {x : E | ∃ q ∈ ({f} : Set (D H E)), ∃ t, q t = x}
    have hC : IsCompact C := isCompact_closure_stateValues_of_isCompact hH isCompact_singleton
    obtain ⟨A,hA,hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded (ε/3) (by positivity)
    refine ⟨U,isOpen_interior,hpU,A,hA,?_⟩
    intro q hq t ht
    have hqV : q.restrict H ∈ V := by
      have hp' : q ∈ (fun q : HalfLineCadlag E => q.restrict H) ⁻¹' V := interior_subset hq
      exact hp'
    obtain ⟨d,hd,hb⟩ := exists_logBudget_lt_of_logDist_lt
      (show compactJ1LogDist (q.restrict H) f < ε/3 from hqV)
    obtain ⟨_,σ,_,_,hσ⟩ := hb
    let s : Set.Icc (0 : ℝ) H := ⟨t,t.property,ht.trans hRH.le⟩
    have hr : f (σ s) ∈ C := subset_closure ⟨f,rfl,σ s,rfl⟩
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hcover hr)
    have hpoint : dist (q.val t) (f (σ s)) ≤ d := hσ s
    exact Set.mem_iUnion₂.mpr ⟨x,hx,show dist (q.val t) x < ε by
      have hbd : dist (f (σ s)) x < ε/3 := hx'
      linarith [dist_triangle (q.val t) (f (σ s)) x]⟩
  choose U hU hpU A hA hm using hex
  obtain ⟨s,hs⟩ := hF.elim_finite_subcover U hU (fun p _ => Set.mem_iUnion.mpr ⟨p,hpU p⟩)
  let K := ⋃ p ∈ (s : Set (HalfLineCadlag E)), A p
  have hK : K.Finite := s.finite_toSet.biUnion fun p _ => hA p
  refine ⟨K,hK,?_⟩
  rintro _ ⟨p,hp,t,ht,rfl⟩
  obtain ⟨q,hq,hq'⟩ := Set.mem_iUnion₂.mp (hs hp)
  obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hm q p hq' t ht)
  exact Set.mem_iUnion₂.mpr ⟨x,Set.mem_iUnion₂.mpr ⟨q,hq,hx⟩,hx'⟩

theorem isCompact_closure_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] (F : Set (HalfLineCadlag E)) :
    @IsCompact _ (averagedHalfLineTopology E) (@closure _ (averagedHalfLineTopology E) F) ↔
      (∀ R : ℝ, 0 ≤ R → ∃ B : Set E, IsCompact B ∧
        ∀ p ∈ F, ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ p ∈ F,
        halfLineFlexibleMeshOscillationBound p R δ ε) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  constructor
  · intro hc
    refine ⟨fun R hR => ?_,fun R hR ε hε => ?_⟩
    · refine ⟨_,isCompact_closure_stateValues_until_of_isCompact_averagedHalfLine hc hR,
        fun p hp t ht => subset_closure ⟨p,subset_closure hp,t,ht,rfl⟩⟩
    · obtain ⟨δ,hδ,hm⟩ := uniform_flexibleMeshOscillation_of_isCompact_averagedHalfLine hc hR hε
      exact ⟨δ,hδ,fun p hp => hm p (subset_closure hp)⟩
  · rintro ⟨hB,hm⟩
    exact isCompact_closure_averagedHalfLine_of_cofinal_flexibleMeshOscillation F hB
      (fun R hR ε hε => ⟨R,le_rfl,hm R hR ε hε⟩)

theorem isTight_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace (HalfLineCadlag E)]
    (M : Set (Measure (HalfLineCadlag E))) :
    @IsTightMeasureSet (HalfLineCadlag E) _ (averagedHalfLineTopology E) M ↔
      (∀ R : ℝ, 0 ≤ R → ∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
        ∀ μ ∈ M, μ {p : HalfLineCadlag E | ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B}ᶜ ≤ η) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
        ∀ μ ∈ M, μ {p | halfLineFlexibleMeshOscillationBound p R δ ε}ᶜ ≤ η) := by
  classical
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h
    constructor
    · intro R hR η hη
      obtain ⟨K,hK,hKμ⟩ := h η hη
      let B := closure {x : E | ∃ p ∈ K, ∃ t : ℝ≥0, (t : ℝ) ≤ R ∧ p.val t = x}
      refine ⟨B,isCompact_closure_stateValues_until_of_isCompact_averagedHalfLine hK hR,fun μ hμ => ?_⟩
      have hsub : K ⊆ {p : HalfLineCadlag E | ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B} := by
        intro p hp t ht
        exact subset_closure ⟨p,hp,t,ht,rfl⟩
      exact (measure_mono (Set.compl_subset_compl.2 hsub)).trans (hKμ μ hμ)
    · intro R hR ε hε η hη
      obtain ⟨K,hK,hKμ⟩ := h η hη
      obtain ⟨δ,hδ,hm⟩ := uniform_flexibleMeshOscillation_of_isCompact_averagedHalfLine hK hR hε
      exact ⟨δ,hδ,fun μ hμ => (measure_mono (Set.compl_subset_compl.2 hm)).trans (hKμ μ hμ)⟩
  · rintro ⟨hcontain,hmesh⟩ η hη
    let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
    have hr : 0 < r := by simp [r]
    let ζ := min η 1
    have hζ : 0 < ζ := lt_min hη zero_lt_one
    let b (n : ℕ) := (ζ*r*r) * r^n
    have hb (n : ℕ) : 0 < b n := by positivity
    let e (n : ℕ) : ℝ := 1/((n : ℝ)+1)
    have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    choose B hB hBμ using fun n : ℕ => hcontain (windowEnd n) (windowEnd_pos n).le (b n) (hb n)
    choose δ hδ hδμ using fun n : ℕ =>
      hmesh (windowEnd n) (windowEnd_pos n).le (e n) (he n) (b n) (hb n)
    let A (n : ℕ) := {p : HalfLineCadlag E | ∀ t : ℝ≥0, (t : ℝ) ≤ windowEnd n → p.val t ∈ B n}
    let G (n : ℕ) := {p : HalfLineCadlag E | halfLineFlexibleMeshOscillationBound p (windowEnd n) (δ n) (e n)}
    let F := (⋂ n, A n) ∩ ⋂ n, G n
    have hF : IsCompact (closure F) := by
      apply isCompact_closure_averagedHalfLine_of_cofinal_flexibleMeshOscillation
      · intro R hR
        obtain ⟨n,hn⟩ := exists_nat_gt R
        have hn' : R ≤ windowEnd n := by unfold windowEnd; linarith
        exact ⟨B n,hB n,fun p hp t ht => Set.mem_iInter.mp hp.1 n t (ht.trans hn')⟩
      · intro R hR ε hε
        obtain ⟨n₁,hn₁⟩ := exists_nat_gt R
        obtain ⟨n₂,hn₂⟩ := exists_nat_one_div_lt hε
        let n := max n₁ n₂
        have hn₁' : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        have hn₂' : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
        have hnR : R ≤ windowEnd n := by unfold windowEnd; linarith
        have hen : e n ≤ ε :=
          (one_div_le_one_div_of_le (by positivity : 0 < (n₂ : ℝ)+1) (by linarith)).trans hn₂.le
        refine ⟨windowEnd n,hnR,δ n,hδ n,fun p hp => ?_⟩
        obtain ⟨H,h₁,h₂,m,a,hsep,hosc⟩ := Set.mem_iInter.mp hp.2 n
        exact ⟨H,h₁,h₂,m,a,hsep,fun t i hi ht => (hosc t i hi ht).trans hen⟩
    refine ⟨closure F,hF,fun μ hμ => ?_⟩
    have hFc : Fᶜ = (⋃ n, (A n)ᶜ) ∪ ⋃ n, (G n)ᶜ := by
      change ((⋂ n, A n) ∩ ⋂ n, G n)ᶜ = (⋃ n, (A n)ᶜ) ∪ ⋃ n, (G n)ᶜ
      rw [Set.compl_inter,Set.compl_iInter,Set.compl_iInter]
    have hsum : ∑' n, b n = ζ*r := by
      have hone : r * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      have hrSum : ∑' j : ℕ, r^j = 2 := ENNReal.tsum_geometric_two
      rw [show (∑' n, b n) = (ζ*r*r)*∑' j : ℕ, r^j from ENNReal.tsum_mul_left,
        hrSum,mul_assoc (ζ*r),hone,mul_one]
    have hone : ζ*r + ζ*r = ζ := by
      rw [← mul_add,← mul_two,ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,mul_one]
    calc
      μ (closure F)ᶜ ≤ μ Fᶜ := measure_mono (Set.compl_subset_compl.2 subset_closure)
      _ = μ ((⋃ n, (A n)ᶜ) ∪ ⋃ n, (G n)ᶜ) := by rw [hFc]
      _ ≤ μ (⋃ n, (A n)ᶜ) + μ (⋃ n, (G n)ᶜ) := measure_union_le _ _
      _ ≤ (∑' n, b n) + ∑' n, b n := add_le_add
        ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => hBμ n μ hμ))
        ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => hδμ n μ hμ))
      _ = ζ := by rw [hsum,hone]
      _ ≤ η := min_le_left _ _

end Rhone.MarkovChain
