/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineContinuousLawDetermination
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1JumpSupport
public import Rhone.Diffusion.PathSpace.HalfLineWFWeakLimit

/-! # Tightness and rational finite-dimensional identification on half-line J1 -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]

noncomputable local instance (priority := 2000) : MetricSpace (HalfLineCadlag E) :=
  averagedLogHalfLineMetric E
noncomputable local instance (priority := 2000) : UniformSpace (HalfLineCadlag E) :=
  (averagedLogHalfLineMetric E).toPseudoMetricSpace.toUniformSpace
noncomputable local instance (priority := 2000) : TopologicalSpace (HalfLineCadlag E) :=
  (averagedLogHalfLineUniformity E).toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag E) :=
  @borel _ (averagedHalfLineTopology E)
local instance : BorelSpace (HalfLineCadlag E) := by
  constructor
  change @borel _ (averagedHalfLineTopology E) = @borel _ (averagedLogHalfLineUniformity E).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]

omit [CompleteSpace E] in
private theorem measurable_halfLineJ1_rationals (A : Finset ℚ) :
    Measurable (fun (p : HalfLineCadlag E) (i : A) => p.rationalCoordinates i.val) := by
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  exact Measurable.of_eval fun i => measurable_eval_from_averagedHalfLineBorel
    (HalfLineCadlag.rationalTime i.val)

omit [CompleteSpace E] in
theorem halfLineJ1_probabilityMeasure_ext_of_rational_fdd
    {p q : ProbabilityMeasure (HalfLineCadlag E)}
    (h : ∀ A : Finset ℚ, p.map (fun x (i : A) => x.rationalCoordinates i.val) =
      q.map (fun x (i : A) => x.rationalCoordinates i.val)) : p = q := by
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let μ : Measure (HalfLineCadlag E) := p
  let ν : Measure (HalfLineCadlag E) := q
  let M := @borel (HalfLineCadlag E) (averagedHalfLineTopology E)
  let C := @Rhone.MarkovChain.instMeasurableSpaceHalfLineCadlag E _ _
  have hle : C ≤ M := cylindrical_le_averagedHalfLineBorel
  have heq : C = M := averagedHalfLineBorel_eq_cylindrical_of_separable.symm
  let μC := @Measure.trim _ C M μ hle
  let νC := @Measure.trim _ C M ν hle
  have hC : μC = νC := by
    apply HalfLineCadlag.cylindrical_ext_of_rational_fdd
    intro A
    ext s hs
    have hmeas : @Measurable _ _ C _ (fun (x : HalfLineCadlag E) (i : A) =>
        x.rationalCoordinates i.val) := Measurable.of_eval fun i =>
      HalfLineCadlag.measurable_eval (HalfLineCadlag.rationalTime i.val)
    have hmeas' := measurable_halfLineJ1_rationals (E := E) A
    rw [Measure.map_apply hmeas hs,Measure.map_apply hmeas hs,
      trim_measurableSet_eq hle (hmeas hs),trim_measurableSet_eq hle (hmeas hs)]
    have hmap := congrArg (fun z : ProbabilityMeasure (A → E) => (z : Measure (A → E)) s) (h A)
    simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hmeas' hs] using hmap
  apply @ProbabilityMeasure.toMeasure_injective _ M
  refine @Measure.ext _ M _ _ ?_
  intro s hs
  have hsC : @MeasurableSet _ C s := heq.symm ▸ hs
  exact (trim_measurableSet_eq hle hsC).symm.trans
    ((congrArg (fun ξ : @Measure (HalfLineCadlag E) C => ξ s) hC).trans
      (trim_measurableSet_eq hle hsC))

theorem halfLineJ1_tendsto_of_tight_rational_fdd
    (p : ℕ → ProbabilityMeasure (HalfLineCadlag E)) (q : ProbabilityMeasure (HalfLineCadlag E))
    (ht : IsTightMeasureSet (Set.range (fun n => (p n : Measure (HalfLineCadlag E)))))
    (hf : ∀ A : Finset ℚ,
      Tendsto (fun n => (p n).map (fun x (i : A) => x.rationalCoordinates i.val)) atTop
        (𝓝 (q.map (fun x (i : A) => x.rationalCoordinates i.val))))
    (hc : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ w : ProbabilityMeasure (HalfLineCadlag E),
      Tendsto (p ∘ k) atTop (𝓝 w) → ∀ r : ℚ, ∀ᵐ x ∂(w : Measure (HalfLineCadlag E)),
        ContinuousAt (fun z : HalfLineCadlag E => z.rationalCoordinates r) x) :
    Tendsto p atTop (𝓝 q) := by
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  apply halfLineJ1_tendsto_of_tight_of_unique_subseq p q ht
  intro k hk w hw
  apply halfLineJ1_probabilityMeasure_ext_of_rational_fdd
  intro A
  let e (x : HalfLineCadlag E) (i : A) := x.rationalCoordinates i.val
  have hcont : ∀ᵐ x ∂(w : Measure (HalfLineCadlag E)), ContinuousAt e x := by
    filter_upwards [eventually_all.mpr (fun i : A => hc k hk w hw i.val)] with x hx
    exact continuousAt_pi.mpr hx
  exact tendsto_nhds_unique
    (tendsto_probabilityMeasure_map_of_ae_continuousAt hw (measurable_halfLineJ1_rationals A) hcont)
    ((hf A).comp hk)

theorem halfLineJ1_tendsto_of_tight_rational_fdd_of_continuous_limits
    (p : ℕ → ProbabilityMeasure (HalfLineCadlag E)) (q : ProbabilityMeasure (HalfLineCadlag E))
    (ht : IsTightMeasureSet (Set.range (fun n => (p n : Measure (HalfLineCadlag E)))))
    (hf : ∀ A : Finset ℚ,
      Tendsto (fun n => (p n).map (fun x (i : A) => x.rationalCoordinates i.val)) atTop
        (𝓝 (q.map (fun x (i : A) => x.rationalCoordinates i.val))))
    (hc : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ w : ProbabilityMeasure (HalfLineCadlag E),
      Tendsto (p ∘ k) atTop (𝓝 w) → ∀ᵐ x ∂(w : Measure (HalfLineCadlag E)), Continuous x.val) :
    Tendsto p atTop (𝓝 q) := by
  apply halfLineJ1_tendsto_of_tight_rational_fdd p q ht hf
  intro k hk w hw r
  filter_upwards [hc k hk w hw] with x hx
  change @ContinuousAt _ _ (averagedLogHalfLineUniformity E).toTopologicalSpace _
    (HalfLineCadlag.eval (HalfLineCadlag.rationalTime r)) x
  rw [averagedLogHalfLineUniformity_topology]
  let t := HalfLineCadlag.rationalTime r
  by_cases ht : t = 0
  · change @ContinuousAt _ _ (averagedHalfLineTopology E) _ (HalfLineCadlag.eval t) x
    rw [ht]
    exact (@Continuous.continuousAt _ _ (averagedHalfLineTopology E) _ _ x
      continuous_averagedHalfLine_eval_zero)
  · have hpos : 0 < (t : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (show 0 ≤ t from zero_le) (Ne.symm ht)
    exact continuousAt_averagedHalfLine_eval hpos hx.continuousAt

theorem halfLineJ1_tendsto_of_tight_rational_fdd_vanishing_jumps
    (p : ℕ → ProbabilityMeasure (HalfLineCadlag E)) (q : ProbabilityMeasure (HalfLineCadlag E))
    (ht : IsTightMeasureSet (Set.range (fun n => (p n : Measure (HalfLineCadlag E)))))
    (hf : ∀ A : Finset ℚ,
      Tendsto (fun n => (p n).map (fun x (i : A) => x.rationalCoordinates i.val)) atTop
        (𝓝 (q.map (fun x (i : A) => x.rationalCoordinates i.val))))
    (hj : ∀ n : ℕ, Tendsto (fun i => (p i : Measure (HalfLineCadlag E))
      (halfLinePathHasJumpAbove 0 ((n : ℝ)+1) (1 / ((n : ℝ)+1)))) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 q) := by
  apply halfLineJ1_tendsto_of_tight_rational_fdd_of_continuous_limits p q ht hf
  intro k hk w hw
  exact ae_continuous_of_weakLimit_of_vanishing_halfLineJ1_jumps hw (fun n => (hj n).comp hk)

theorem wfChain_halfLineJ1_vanishing_jumps
    (i : ∀ N : ℕ, Fin (N+1)) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    Tendsto (fun N => (Rhone.Diffusion.wfChain_halfLineJ1_pathLaw N (i N) :
      Measure (HalfLineCadlag ℝ)) (halfLinePathHasJumpAbove 0 H ε)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  let δ := min ζ 1
  have hδ : 0 < δ := lt_min hζ zero_lt_one
  have hfinite : δ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hfinite
  filter_upwards [eventually_ge_atTop 1,
    Rhone.Diffusion.wfChain_eventually_small_maxJump i hH hε hpos] with N hN hprob
  let y (j : Fin (N+1)) := ((j : ℕ) : ℝ) / N
  have hb := (wfChain N).observedGridBorelLaw_jump_le
    (Rhone.Diffusion.positiveWFStep_pos N) hε.le (i N) y (H := H)
  have hs : H / Rhone.Diffusion.positiveWFStep N = (N : ℝ) * H := by
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Rhone.Diffusion.positiveWFStep,show 0 < N by omega,mul_comm]
  rw [hs] at hb
  refine hb.trans ((measure_mono ?_).trans (hprob.trans ?_))
  · rintro ω ⟨k,hk,hjump⟩
    exact ⟨k,hk,(by simpa only [Real.dist_eq,y] using hjump.le)⟩
  · rw [ENNReal.ofReal_toReal hfinite]
    exact min_le_left _ _

theorem moranChain_halfLineJ1_vanishing_jumps
    (i : ∀ N : ℕ, Fin (N+1)) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (Rhone.Diffusion.moranChain_halfLineJ1_pathLaw N (i N) :
      Measure (HalfLineCadlag ℝ)) (halfLinePathHasJumpAbove 0 H ε)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε
  filter_upwards [eventually_ge_atTop 1,hsmall] with N hN hsm
  let C := moranChain N 1 one_pos
  let y (j : Fin (N+1)) := ((j : ℕ) : ℝ) / N
  let A := {ω : ℕ → Fin (N+1) | ∃ k ≤ ⌊H / Rhone.Diffusion.positiveMoranStep N⌋₊,
    ε < dist (y (ω (k+1))) (y (ω k))}
  have hae : ∀ᵐ ω ∂C.pathLaw (i N), ω ∉ A := by
    filter_upwards [C.ae_pathLaw_step_ne_zero (i N)] with ω hω
    rintro ⟨k,_,hk⟩
    have hh := Rhone.Diffusion.moranChain_abs_freq_change_le_of_ne_zero hN (hω k)
    rw [Real.dist_eq] at hk
    exact (not_lt_of_ge (hh.trans hsm.le)) hk
  have ha : C.pathLaw (i N) A = 0 := by
    have hnull := ae_iff.mp hae
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  have hb := C.observedGridBorelLaw_jump_le (Rhone.Diffusion.positiveMoranStep_pos N)
    hε.le (i N) y (H := H)
  change C.observedGridBorelLaw _ (i N) y (halfLinePathHasJumpAbove 0 H ε) ≤ C.pathLaw (i N) A at hb
  rw [ha] at hb
  exact (le_antisymm hb bot_le).symm

end Rhone.MarkovChain
