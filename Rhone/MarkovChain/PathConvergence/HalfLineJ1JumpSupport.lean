/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1WeakCompactness

/-! # Open jump events and continuity of weak limits on half-line J1 -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal ENNReal

def compactPathHasJumpAbove {T : ℝ} {E : Type*} [MetricSpace E] (l u ε : ℝ) :
    Set (D T E) :=
  {p | ∃ t : Set.Icc (0 : ℝ) T, l < (t : ℝ) ∧ (t : ℝ) < u ∧
    ∃ y : E, Tendsto p (𝓝[<] t) (𝓝 y) ∧ ε < dist (p t) y}

theorem isOpen_compactPathHasJumpAbove {T : ℝ} {E : Type*} [MetricSpace E] (l u ε : ℝ)
    (hl : 0 ≤ l) : IsOpen (compactPathHasJumpAbove (T := T) (E := E) l u ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨t,htl,htu,z,hz,hjump⟩ := hp
  have hT : 0 ≤ T := t.property.1.trans t.property.2
  have hpos : 0 < (t : ℝ) := hl.trans_lt htl
  obtain ⟨κ,hm,hs⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T E → D T E) (𝓝 p) (𝓝 p))
  let a := min ((t : ℝ) - l) (min (u - t) ((dist (p t) z - ε) / 3))
  have ha : 0 < a := lt_min (sub_pos.mpr htl) (lt_min (sub_pos.mpr htu) (by linarith))
  filter_upwards [hm.eventually_lt_const ha,hs.eventually_lt_const ha] with q hq₁ hq₂
  let s := κ q t
  have hb : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) T => |(κ q x : ℝ) - x|) := by
    exact ⟨T,by rintro _ ⟨x,rfl⟩; exact TimeChange.abs_sub_le _ hT x⟩
  have hnear := (le_ciSup hb t).trans_lt hq₁
  change |(s : ℝ) - t| < a at hnear
  have hnear' := abs_lt.mp hnear
  have hav₁ : a ≤ (t : ℝ) - l := min_le_left _ _
  have hav₂ : a ≤ u - (t : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hav₃ : a ≤ (dist (p t) z - ε) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w,hw⟩ := (isCadlag q).tendsto_nhdsLT s
  have hsub : Tendsto (κ q) (𝓝[<] t) (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨(κ q).continuous.continuousWithinAt,
      (show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin).mono fun _ hx => (κ q).strictMono hx⟩
  have halign (x : Set.Icc (0 : ℝ) T) : dist (q (κ q x)) (p x) < a := by
    have hb' : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) T => dist (q (κ q x)) (p x)) := by
      simp_rw [dist_comm (q (κ q _))]
      exact bddAbove_range_dist p q (κ q)
    exact (le_ciSup hb' x).trans_lt hq₂
  have hnb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨⟨0,le_rfl,hT⟩,hpos⟩
  have hwz : dist w z ≤ a :=
    le_of_tendsto ((hw.comp hsub).dist hz) (Eventually.of_forall fun x => (halign x).le)
  refine ⟨s,by linarith,by linarith,w,hw,?_⟩
  have hval := halign t
  have htri := dist_triangle4 (p t) (q s) w z
  rw [dist_comm (p t) (q s)] at htri
  linarith

def halfLinePathHasJumpAbove {E : Type*} [MetricSpace E] (l u ε : ℝ) :
    Set (HalfLineCadlag E) :=
  {p | ∃ t : ℝ≥0, l < (t : ℝ) ∧ (t : ℝ) < u ∧
    ∃ y : E, Tendsto p.val (𝓝[<] t) (𝓝 y) ∧ ε < dist (p.val t) y}

theorem halfLineJump_meets_compactCut {E : Type*} [MetricSpace E] {H l u ε : ℝ}
    {p : HalfLineCadlag E} {t : ℝ≥0} (hT : (t : ℝ) ≤ H)
    (hl : l < (t : ℝ)) (hu : (t : ℝ) < u) {y : E}
    (hy : Tendsto p.val (𝓝[<] t) (𝓝 y)) (hε : ε < dist (p.val t) y) :
    p.restrict H ∈ compactPathHasJumpAbove l u ε := by
  let s : Set.Icc (0 : ℝ) H := ⟨t,t.property,hT⟩
  refine ⟨s,hl,hu,y,?_,hε⟩
  have h : Tendsto HalfLineCadlag.timeFromCompact (𝓝[<] s) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨HalfLineCadlag.continuous_timeFromCompact.continuousWithinAt,?_⟩
    exact (show ∀ᶠ x in 𝓝[<] s, x < s from self_mem_nhdsWithin).mono (fun _ hx => hx)
  exact hy.comp h

theorem compactCut_jump_lifts_halfLine {E : Type*} [MetricSpace E] {H l u ε : ℝ}
    {p : HalfLineCadlag E} (h : p.restrict H ∈ compactPathHasJumpAbove l u ε) :
    p ∈ halfLinePathHasJumpAbove l u ε := by
  obtain ⟨s,hl,hu,y,hy,hj⟩ := h
  let t := HalfLineCadlag.timeFromCompact s
  have hH := s.property.1.trans s.property.2
  let clip (v : ℝ≥0) : Set.Icc (0 : ℝ) H :=
    ⟨min (v : ℝ) H,le_min v.property hH,min_le_right _ _⟩
  have hc : Continuous clip := (continuous_subtype_val.min continuous_const).subtype_mk _
  have he (v : ℝ≥0) (hv : (v : ℝ) ≤ H) : HalfLineCadlag.timeFromCompact (clip v) = v :=
    Subtype.ext (min_eq_left hv)
  have hes : clip t = s := Subtype.ext (min_eq_left s.property.2)
  have hclip : Tendsto clip (𝓝[<] t) (𝓝[<] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_ ,?_⟩
    · rw [← hes]
      exact hc.continuousWithinAt
    · filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with v hv
      change min (v : ℝ) H < (s : ℝ)
      exact (min_le_left _ _).trans_lt hv
  refine ⟨t,hl,hu,y,(hy.comp hclip).congr' ?_,hj⟩
  filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with v hv
  rw [Function.comp_apply,HalfLineCadlag.restrict_apply]
  exact congrArg p.val (he v (hv.le.trans s.property.2))

theorem isOpen_halfLinePathHasJumpAbove {E : Type*} [MetricSpace E] (l u ε : ℝ) (hl : 0 ≤ l) :
    @IsOpen _ (averagedHalfLineTopology E) (halfLinePathHasJumpAbove (E := E) l u ε) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨t,htl,htu,y,hy,hj⟩ := hp
  let bad : Set ℝ := (fun t : ℝ≥0 => (t : ℝ)) '' {s | ¬ ContinuousAt p.val s}
  have hb : bad.Countable := (countable_not_continuousAt_of_rightContinuous
    p.property.isRightContinuous).image _
  obtain ⟨H,hH,hgood⟩ : ∃ H ∈ Set.Ioo (t : ℝ) ((t : ℝ)+1), H ∉ bad := by
    by_contra! hn
    have h := Cardinal.Real.Ioo_countable_iff.mp (hb.mono hn)
    linarith
  have hHp : 0 < H := t.property.trans_lt hH.1
  have hc : ContinuousAt p.val ⟨H,hHp.le⟩ := by
    by_contra hn
    exact hgood ⟨⟨H,hHp.le⟩,hn,rfl⟩
  have hcp := halfLineJump_meets_compactCut hH.1.le htl htu hy hj
  have hC := continuousAt_averagedHalfLine_restrict hHp hc
  have hA : compactPathHasJumpAbove l u ε ∈ 𝓝 (p.restrict H) :=
    (isOpen_compactPathHasJumpAbove l u ε hl).mem_nhds hcp
  exact Filter.mem_of_superset (hC hA) (fun q hq => compactCut_jump_lifts_halfLine (p := q) hq)

theorem halfLine_continuous_iff_no_large_jumps {E : Type*} [MetricSpace E]
    (p : HalfLineCadlag E) :
    Continuous p.val ↔ ∀ n : ℕ, p ∉ halfLinePathHasJumpAbove 0 ((n : ℝ)+1)
      (1 / ((n : ℝ)+1)) := by
  constructor
  · intro hp n ⟨t,ht,_,y,hy,hlarge⟩
    have hlt : (0 : ℝ≥0) < t := ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hlt⟩
    have hmatch := tendsto_nhds_unique hy (hp.continuousAt.continuousWithinAt (x := t))
    rw [hmatch,dist_self] at hlarge
    linarith [show 0 < (1 : ℝ) / ((n : ℝ)+1) by positivity]
  · intro hn
    apply continuous_iff_continuousAt.mpr
    intro t
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_,p.property.isRightContinuous t⟩
    by_cases ht : t = 0
    · have hbot : 𝓝[<] t = ⊥ := by simp [ht]
      rw [ContinuousWithinAt,hbot]
      exact tendsto_bot
    · obtain ⟨y,hy⟩ := p.property.tendsto_nhdsLT t
      have hty : y = p.val t := by
        by_contra hne
        have hd : 0 < dist (p.val t) y := dist_pos.mpr (Ne.symm hne)
        obtain ⟨n,hn₁⟩ := exists_nat_one_div_lt hd
        obtain ⟨m,hm⟩ := exists_nat_gt (t : ℝ)
        let j := max m n
        have hjm : (m : ℝ) ≤ j := by exact_mod_cast le_max_left m n
        have hjn : (n : ℝ) ≤ j := by exact_mod_cast le_max_right m n
        have hε : 1 / ((j : ℝ)+1) ≤ 1 / ((n : ℝ)+1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hn j ⟨t,by exact_mod_cast lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht),
          by linarith,y,hy,hε.trans_lt hn₁⟩
      change Tendsto p.val (𝓝[<] t) (𝓝 (p.val t))
      rwa [hty] at hy

theorem exists_adjacent_grid_jump_of_halfLinePathHasJumpAbove {E : Type*} [MetricSpace E]
    {c H ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (a : ℕ → E)
    (h : HalfLineCadlag.grid hc a ∈ halfLinePathHasJumpAbove 0 H ε) :
    ∃ k ≤ ⌊H / c⌋₊, ε < dist (a (k+1)) (a k) := by
  obtain ⟨t,ht,htH,y,hy,hj⟩ := h
  by_contra! hsmall
  let f := HalfLineCadlag.grid hc a
  let n := ⌊(t : ℝ) / c⌋₊
  have hnb : (𝓝[<] t).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0,show (0 : ℝ≥0) < t from ht⟩
  have htconv : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[<] t) (𝓝 (t : ℝ)) :=
    continuous_subtype_val.continuousAt.continuousWithinAt
  have hclose := (Metric.tendsto_nhds.mp htconv) c hc
  have hb : ∀ᶠ s in 𝓝[<] t, dist (f.val t) (f.val s) ≤ ε := by
    filter_upwards [hclose,(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hs hst
    let m := ⌊(s : ℝ) / c⌋₊
    have hm : m ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (show (s : ℝ) ≤ t from hst.le) hc.le)
    have hdiff : (t : ℝ) - s < c := by
      rw [Real.dist_eq, abs_lt] at hs
      linarith [hs.1]
    have hratio : (t : ℝ) / c < (s : ℝ) / c + 1 := by
      apply (div_lt_iff₀ hc).2
      rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul]
      linarith
    have hn_lt : (n : ℝ) < (m : ℝ) + 2 := by
      have hn := Nat.floor_le (div_nonneg t.property hc.le)
      have hm' := Nat.lt_floor_add_one ((s : ℝ) / c)
      exact hn.trans_lt (hratio.trans (by linarith only [hm']))
    have hn : n < m + 2 := by exact_mod_cast hn_lt
    have hmH : m ≤ ⌊H / c⌋₊ :=
      hm.trans (Nat.floor_mono (div_le_div_of_nonneg_right htH.le hc.le))
    change dist (a n) (a m) ≤ ε
    rcases (show n = m ∨ n = m + 1 by omega) with hnm | hnm
    · simpa [hnm] using hε
    · exact hnm ▸ hsmall m hmH
  have hbound := le_of_tendsto (tendsto_const_nhds.dist hy) hb
  exact (not_lt_of_ge hbound) hj

section PathLaws
variable {E : Type*} [MetricSpace E]

noncomputable local instance (priority := 2000) : MetricSpace (HalfLineCadlag E) :=
  averagedLogHalfLineMetric E
noncomputable local instance (priority := 2000) : TopologicalSpace (HalfLineCadlag E) :=
  (averagedLogHalfLineUniformity E).toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag E) :=
  @borel _ (averagedHalfLineTopology E)
local instance : BorelSpace (HalfLineCadlag E) := by
  constructor
  change @borel _ (averagedHalfLineTopology E) = @borel _ (averagedLogHalfLineUniformity E).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]

theorem FinChain.observedGridBorelLaw_jump_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (C : FinChain S) {c H ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (x : S) (y : S → E) :
    C.observedGridBorelLaw hc x y (halfLinePathHasJumpAbove 0 H ε) ≤
      C.pathLaw x {ω | ∃ k ≤ ⌊H / c⌋₊, ε < dist (y (ω (k+1))) (y (ω k))} := by
  let A := halfLinePathHasJumpAbove (E := E) 0 H ε
  have hOpen : IsOpen A := by
    change @IsOpen _ (averagedLogHalfLineUniformity E).toTopologicalSpace A
    rw [averagedLogHalfLineUniformity_topology]
    exact isOpen_halfLinePathHasJumpAbove 0 H ε le_rfl
  have hA : @MeasurableSet _ (@borel _ (averagedHalfLineTopology E)) A := hOpen.measurableSet
  rw [FinChain.observedGridBorelLaw, Measure.map_apply (FinChain.measurable_observed_grid_borel hc y) hA]
  exact measure_mono fun ω hω =>
    exists_adjacent_grid_jump_of_halfLinePathHasJumpAbove hc hε (fun n => y (ω n)) hω

theorem ae_continuous_of_weakLimit_of_vanishing_halfLineJ1_jumps
    {I : Type*} {L : Filter I} [L.NeBot]
    {p : I → ProbabilityMeasure (HalfLineCadlag E)} {q : ProbabilityMeasure (HalfLineCadlag E)}
    (h : Tendsto p L (𝓝 q))
    (hsmall : ∀ n : ℕ, Tendsto (fun i => (p i : Measure (HalfLineCadlag E))
      (halfLinePathHasJumpAbove 0 ((n : ℝ)+1) (1 / ((n : ℝ)+1)))) L (𝓝 0)) :
    ∀ᵐ x ∂(q : Measure (HalfLineCadlag E)), Continuous x.val := by
  let A (n : ℕ) : Set (HalfLineCadlag E) :=
    halfLinePathHasJumpAbove 0 ((n : ℝ)+1) (1 / ((n : ℝ)+1))
  have hm (n : ℕ) : (q : Measure (HalfLineCadlag E)) (A n) = 0 := by
    have ho : IsOpen (A n) := by
      change @IsOpen _ (averagedLogHalfLineUniformity E).toTopologicalSpace (A n)
      rw [averagedLogHalfLineUniformity_topology]
      exact isOpen_halfLinePathHasJumpAbove _ _ _ le_rfl
    exact le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho).trans_eq
      (hsmall n).liminf_eq) bot_le
  have ha (n : ℕ) : ∀ᵐ x ∂(q : Measure (HalfLineCadlag E)), x ∉ A n :=
    ae_iff.mpr (by simp only [not_not]; change (q : Measure (HalfLineCadlag E)) (A n) = 0; exact hm n)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact (halfLine_continuous_iff_no_large_jumps x).mpr hx

end PathLaws
end Rhone.MarkovChain
