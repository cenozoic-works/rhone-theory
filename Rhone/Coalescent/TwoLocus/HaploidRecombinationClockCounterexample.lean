/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.RecombinationCensusLaw
public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Rhone.Diffusion.TwoLocus.DurrettFourGameteClock

/-! # Failure of the doubled haploid clock at positive recombination -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory MvPolynomial Topology
open Diffusion MarkovChain MarkovChain.WFAllocationLD Probability
open scoped NNReal BoundedContinuousFunction

local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)
local notation "focal" => (margA (KB := 2) (0 : Fin 2))

def durrettFourGameteGeneratorAt (R : ℝ) (f : MvPolynomial (Fin 2 × Fin 2) ℝ)
    (z : Fin 2 × Fin 2 → ℝ) : ℝ :=
  (∑ g, (-durrettRecombinationSign g * R * durrettFourGameteLD z) * eval z (pderiv g f)) +
  (1 / 2 : ℝ) * ∑ g, ∑ h, z g * ((if h = g then 1 else 0) - z h) *
    eval z (pderiv g (pderiv h f))

def durrettHalfTimePath (w : GametePath) : GametePath :=
  w.comp ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩

private theorem continuous_durrettHalfTimePath : Continuous durrettHalfTimePath :=
  ContinuousMap.continuous_precomp _

structure IsDurrettFourGameteProcessLaw (R : ℝ) (x : gameteSimplex 2 2)
    (Q : Measure GametePath) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  initial : Q.map (fun w => w 0) = Measure.dirac x.val
  mem : ∀ᵐ w ∂Q, ∀ t, w t ∈ gameteSimplex 2 2
  martingale : ∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
    ∫ w, (eval (w t) f - eval (w s) f -
        ∫ u in (s : ℝ)..t, durrettFourGameteGeneratorAt R f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂Q = 0

/-- Source: durrett2008, sec. 8.2, Thm. 8.6, pp. 322–323. -/
theorem IsTwoLocusProcessLaw.toDurrettFourGameteProcessLaw
    {R : ℝ} {πA πB : Fin 2 → ℝ} {x : gameteSimplex 2 2} {P : Measure GametePath}
    (hP : IsTwoLocusProcessLaw 0 0 (2 * R) πA πB 0 0 (Measure.dirac x) P) :
    IsDurrettFourGameteProcessLaw R x (P.map durrettHalfTimePath) := by
  let a : ℝ≥0 := 1 / 2
  have hc := continuous_durrettHalfTimePath.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hP.isProbabilityMeasure,
    ?_, ?_, ?_⟩
  · have he : (fun w : GametePath => w 0) ∘ durrettHalfTimePath = fun w => w 0 := by
      funext w
      change w (a * 0) = w 0
      rw [mul_zero]
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) hc, he, hP.initial,
      Measure.map_dirac' measurable_subtype_coe]
  · have hmeas : MeasurableSet {w : GametePath | ∀ t, w t ∈ gameteSimplex 2 2} := by
      have he : {w : GametePath | ∀ t, w t ∈ gameteSimplex 2 2} =
          ⋂ t : ℝ≥0, (fun w : GametePath => w t) ⁻¹' gameteSimplex 2 2 := by
        ext w
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [he]
      exact (isClosed_iInter fun t : ℝ≥0 =>
        isCompact_gameteSimplex.isClosed.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hc.aemeasurable hmeas).2
    filter_upwards [hP.mem] with w hw
    exact fun t => hw (a * t)
  · intro f s t hst k r hr h
    let A := durrettFourGameteGeneratorAt R f
    let p := twoLocusGenerator 0 0 (2 * R) πA πB 0 0 f
    have hA : Continuous A := by
      unfold A durrettFourGameteGeneratorAt
      apply Continuous.add
      · refine continuous_finsetSum _ fun g _ => ?_
        have hg : Continuous (fun z : Fin 2 × Fin 2 → ℝ =>
            -durrettRecombinationSign g * R * durrettFourGameteLD z) := by
          unfold durrettFourGameteLD
          fun_prop
        exact hg.mul (MvPolynomial.continuous_eval _)
      · apply continuous_const.mul
        refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun h _ => ?_
        have hg : Continuous (fun z : Fin 2 × Fin 2 → ℝ =>
            z g * ((if h = g then 1 else 0) - z h)) := by fun_prop
        exact hg.mul (MvPolynomial.continuous_eval _)
    have hI (w : GametePath) (hw : ∀ t, w t ∈ gameteSimplex 2 2) :
        (∫ u in (s : ℝ)..t, A (w (a * u.toNNReal))) =
        ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ), eval (w u.toNNReal) p := by
      let g : ℝ → ℝ := fun u => eval (w u.toNNReal) p
      have he (u : ℝ) : A (w (a * u.toNNReal)) = g ((1 / 2 : ℝ) * u) / 2 := by
        have hn : ((1 / 2 : ℝ) * u).toNNReal = a * u.toNNReal := by
          rw [Real.toNNReal_mul (by norm_num)]
          congr 1
          norm_num [a, Real.toNNReal_div]
        calc
          _ = (1 / 2 : ℝ) * eval (w (a * u.toNNReal)) p :=
            (durrettFourGamete_clock_generator R πA πB _ (hw _).2 f).symm
          _ = _ := by
            simp only [g, hn]
            ring
      simp_rw [he]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left g (by norm_num)]
      norm_num [a, smul_eq_mul]
      congr 1
    let D : GametePath → ℝ := fun w =>
      (eval (w t) f - eval (w s) f - ∫ u in (s : ℝ)..t, A (w u.toNNReal)) *
        h (fun j => w (r j))
    have hDc : Continuous D := by
      have hj : Continuous (fun z : GametePath × ℝ => A (z.1 z.2.toNNReal)) :=
        hA.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ w, D w ∂P.map durrettHalfTimePath) = 0
    rw [integral_map hc.aemeasurable hDc.aestronglyMeasurable]
    calc
      (∫ w, D (durrettHalfTimePath w) ∂P) =
          ∫ w, (eval (w (a * t)) f - eval (w (a * s)) f -
            ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ), eval (w u.toNNReal) p) *
          h (fun j => w (a * r j)) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.mem] with w hw
        change (eval (w (a * t)) f - eval (w (a * s)) f -
          ∫ u in (s : ℝ)..t, A (w (a * u.toNNReal))) * h (fun j => w (a * r j)) = _
        rw [hI w hw]
      _ = 0 := hP.martingale f (a * s) (a * t)
        (mul_le_mul_of_nonneg_left hst (by positivity)) k (fun j => a * r j)
        (fun j => mul_le_mul_of_nonneg_left (hr j) (by positivity)) h

def haploidRecombinationCensus (n : ℕ) : ℕ := 2 * (n + 1)

theorem haploidRecombinationCensus_pos (n : ℕ) : 0 < haploidRecombinationCensus n := by
  unfold haploidRecombinationCensus
  omega

theorem haploidRecombinationCensus_tendsto :
    Tendsto haploidRecombinationCensus atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  unfold haploidRecombinationCensus
  omega

def haploidPositiveRecombinationRate (n : ℕ) : ℝ :=
  1 / (2 * (haploidRecombinationCensus n : ℝ))

private theorem haploidRecombinationCensus_real_pos (n : ℕ) :
    0 < (haploidRecombinationCensus n : ℝ) := by
  exact_mod_cast haploidRecombinationCensus_pos n

theorem haploidPositiveRecombinationRate_pos (n : ℕ) : 0 < haploidPositiveRecombinationRate n :=
  div_pos zero_lt_one (mul_pos (by norm_num) (haploidRecombinationCensus_real_pos n))

theorem haploidPositiveRecombinationRate_le_one (n : ℕ) :
    haploidPositiveRecombinationRate n ≤ 1 := by
  have hC : (1 : ℝ) ≤ (haploidRecombinationCensus n : ℝ) := by
    exact_mod_cast (show 1 ≤ haploidRecombinationCensus n from haploidRecombinationCensus_pos n)
  unfold haploidPositiveRecombinationRate
  apply (div_le_iff₀ (mul_pos (by norm_num) (haploidRecombinationCensus_real_pos n))).2
  linarith

theorem haploidPositiveRecombinationRate_scaled (n : ℕ) :
    2 * (haploidRecombinationCensus n : ℝ) * haploidPositiveRecombinationRate n = 1 := by
  have hC := haploidRecombinationCensus_real_pos n
  unfold haploidPositiveRecombinationRate
  field_simp [ne_of_gt hC]

def haploidPositiveRecombinationStart : gameteSimplex 2 2 :=
  ⟨fun g => if g.1 = g.2 then 1 / 2 else 0, by
    constructor
    · intro g
      change 0 ≤ (if g.1 = g.2 then (1 : ℝ) / 2 else 0)
      split <;> norm_num
    · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

def haploidPositiveRecombinationCounts (n : ℕ) :
    AlleleCounts (haploidRecombinationCensus n) 4 :=
  censusClockCouplingStart (n + 1)

def durrettFourGameteVector (z : Fin 2 × Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z (0, 0), z (0, 1), z (1, 0), z (1, 1)]

theorem haploidPositiveRecombinationCounts_frequency (n : ℕ) :
    (fun i => (((haploidPositiveRecombinationCounts n).val i : ℕ) : ℝ) /
      (haploidRecombinationCensus n : ℝ)) =
    durrettFourGameteVector haploidPositiveRecombinationStart.val := by
  have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    norm_num [haploidPositiveRecombinationCounts, haploidRecombinationCensus,
      censusClockCouplingStart, haploidPositiveRecombinationStart, durrettFourGameteVector,
      hN, Nat.cast_mul] <;> field_simp

private theorem eval_focal_fourGametes (z : Fin 2 × Fin 2 → ℝ) :
    eval z focal = z (0, 0) + z (0, 1) := by
  simp [margA, Fin.sum_univ_two]

private theorem haploidPositiveRecombinationStart_diversity :
    0 < eval haploidPositiveRecombinationStart.val focal *
      (1 - eval haploidPositiveRecombinationStart.val focal) := by
  rw [eval_focal_fourGametes]
  norm_num [haploidPositiveRecombinationStart]

private theorem haploidPositiveRecombinationCounts_diversity (n : ℕ) :
    ldMarginalH (countGametes (haploidRecombinationCensus n)
      (haploidPositiveRecombinationCounts n)) =
    eval haploidPositiveRecombinationStart.val focal *
      (1 - eval haploidPositiveRecombinationStart.val focal) := by
  have h0 := congrFun (haploidPositiveRecombinationCounts_frequency n) (0 : Fin 4)
  have h1 := congrFun (haploidPositiveRecombinationCounts_frequency n) (1 : Fin 4)
  change (((haploidPositiveRecombinationCounts n).val 0 : ℕ) : ℝ) /
    (haploidRecombinationCensus n : ℝ) = haploidPositiveRecombinationStart.val (0, 0) at h0
  change (((haploidPositiveRecombinationCounts n).val 1 : ℕ) : ℝ) /
    (haploidRecombinationCensus n : ℝ) = haploidPositiveRecombinationStart.val (0, 1) at h1
  have hp : (countGametes (haploidRecombinationCensus n)
      (haploidPositiveRecombinationCounts n)).pA =
      haploidPositiveRecombinationStart.val (0, 0) + haploidPositiveRecombinationStart.val (0, 1) := by
    change
      (((haploidPositiveRecombinationCounts n).val 0 : ℕ) : ℝ) /
        (haploidRecombinationCensus n : ℝ) +
      (((haploidPositiveRecombinationCounts n).val 1 : ℕ) : ℝ) /
        (haploidRecombinationCensus n : ℝ) = _
    rw [h0, h1]
  rw [ldMarginalH, hp, eval_focal_fourGametes]

def haploidRecombinationUniform (_ : Fin 2) : ℝ := 1 / 2

private theorem haploidRecombinationUniform_sum : ∑ i, haploidRecombinationUniform i = 1 := by
  norm_num [haploidRecombinationUniform, Fin.sum_univ_two]

theorem haploidPositiveRecombinationDiffusion_existsUnique :
    ∃! P : Measure GametePath, IsTwoLocusProcessLaw 0 0 2
      haploidRecombinationUniform haploidRecombinationUniform 0 0
      (Measure.dirac haploidPositiveRecombinationStart) P := by
  have hπ : ∀ i, 0 ≤ haploidRecombinationUniform i := by
    intro i
    norm_num [haploidRecombinationUniform]
  exact existsUnique_isTwoLocusProcessLaw le_rfl le_rfl (by norm_num)
    hπ hπ haploidRecombinationUniform_sum haploidRecombinationUniform_sum 0 0
    (Measure.dirac haploidPositiveRecombinationStart)

def haploidDoubledPath (n : ℕ)
    (ω : ℕ → AlleleCounts (haploidRecombinationCensus n) 4) : C(ℝ≥0, Fin 4 → ℝ) :=
  vecPath ((haploidRecombinationCensus n * 2 : ℕ) : ℝ)
    (fun m i => (((ω m).val i : ℕ) : ℝ) / (haploidRecombinationCensus n : ℝ))

theorem measurable_haploidDoubledUnit (n : ℕ) :
    Measurable (fun ω => haploidDoubledPath n ω 1) := by
  exact (ContinuousMap.measurable_eval 1).comp (measurable_vecPath
    (fun (z : AlleleCounts (haploidRecombinationCensus n) 4) (i : Fin 4) =>
      (((z.val i : ℕ) : ℝ) / (haploidRecombinationCensus n : ℝ)))
    ((haploidRecombinationCensus n * 2 : ℕ) : ℝ))

def haploidPositiveRecombinationChain (n : ℕ) :
    FinChain (AlleleCounts (haploidRecombinationCensus n) 4) :=
  ldWFChain (haploidRecombinationCensus n) (haploidRecombinationCensus_pos n)
    (haploidPositiveRecombinationRate n) 0 (haploidPositiveRecombinationRate_pos n).le
    (haploidPositiveRecombinationRate_le_one n) le_rfl (by norm_num)

def haploidDoubledUnitLaw (n : ℕ) : ProbabilityMeasure (Fin 4 → ℝ) :=
  ⟨((haploidPositiveRecombinationChain n).pathLaw (haploidPositiveRecombinationCounts n)).map
    (fun ω => haploidDoubledPath n ω 1),
    (Measure.isProbabilityMeasure_map_iff (measurable_haploidDoubledUnit n).aemeasurable).mpr
      inferInstance⟩

def durrettUnitState (w : GametePath) : Fin 4 → ℝ :=
  durrettFourGameteVector (w (1 / 2 : ℝ≥0))

theorem measurable_durrettUnitState : Measurable durrettUnitState := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply (0, 0)).comp (continuous_eval_const (1 / 2 : ℝ≥0))
  · exact (continuous_apply (0, 1)).comp (continuous_eval_const (1 / 2 : ℝ≥0))
  · exact (continuous_apply (1, 0)).comp (continuous_eval_const (1 / 2 : ℝ≥0))
  · exact (continuous_apply (1, 1)).comp (continuous_eval_const (1 / 2 : ℝ≥0))

def haploidDiffusionUnitLaw {P : Measure GametePath} (hP : IsProbabilityMeasure P) :
    ProbabilityMeasure (Fin 4 → ℝ) :=
  ⟨P.map durrettUnitState,
    (Measure.isProbabilityMeasure_map_iff measurable_durrettUnitState.aemeasurable).mpr hP⟩

def durrettUnitFocalScore (z : Fin 4 → ℝ) : ℝ :=
  let p := z 0 + z 1
  p * (1 - p)

def haploidFocalUnitTest : (Fin 4 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => clampUnit (durrettUnitFocalScore z), by
      apply continuous_clampUnit.comp
      unfold durrettUnitFocalScore
      fun_prop⟩ 1
    (fun z v => by
      have hz := clampUnit_mem (durrettUnitFocalScore z)
      have hv := clampUnit_mem (durrettUnitFocalScore v)
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1, hz.2, hv.1, hv.2])

private theorem haploidDoubledUnitLaw_integral (n : ℕ) :
    (∫ z, haploidFocalUnitTest z ∂(haploidDoubledUnitLaw n : Measure (Fin 4 → ℝ))) =
    ∫ ω, recombinationFocalPathTest (haploidDoubledPath n ω)
      ∂((haploidPositiveRecombinationChain n).pathLaw (haploidPositiveRecombinationCounts n)) := by
  change (∫ z, haploidFocalUnitTest z
    ∂(((haploidPositiveRecombinationChain n).pathLaw (haploidPositiveRecombinationCounts n)).map
      (fun ω => haploidDoubledPath n ω 1))) = _
  exact integral_map (measurable_haploidDoubledUnit n).aemeasurable
    haploidFocalUnitTest.continuous.aestronglyMeasurable

private theorem haploidDiffusionUnitLaw_integral {P : Measure GametePath}
    (hP : IsTwoLocusProcessLaw 0 0 2 haploidRecombinationUniform haploidRecombinationUniform 0 0
      (Measure.dirac haploidPositiveRecombinationStart) P) :
    (∫ z, haploidFocalUnitTest z
      ∂(haploidDiffusionUnitLaw hP.isProbabilityMeasure : Measure (Fin 4 → ℝ))) =
    ∫ w, eval (w (1 / 2 : ℝ≥0)) focal * (1 - eval (w (1 / 2 : ℝ≥0)) focal) ∂P := by
  change (∫ z, haploidFocalUnitTest z ∂(P.map durrettUnitState)) = _
  rw [integral_map measurable_durrettUnitState.aemeasurable
    haploidFocalUnitTest.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hP.mem] with w hw
  let z := w (1 / 2 : ℝ≥0)
  have hEq : durrettUnitFocalScore (durrettUnitState w) = eval z focal * (1 - eval z focal) := by
    rw [eval_focal_fourGametes]
    rfl
  change clampUnit (durrettUnitFocalScore (durrettUnitState w)) = _
  rw [hEq]
  apply clampUnit_of_mem
  have hp := eval_margA_mem_unitInterval (⟨z, hw _⟩ : gameteSimplex 2 2) (0 : Fin 2)
  exact ⟨mul_nonneg hp.1 (sub_nonneg.mpr hp.2), by
    nlinarith [sq_nonneg (eval z focal - 1 / 2)]⟩

/-- Source: durrett2008, sec. 8.2, Thms. 8.6, 8.8, pp. 322–325. -/
theorem haploid_positive_recombination_doubled_clock_not_weakly_convergent
    {P : Measure GametePath}
    (hP : IsTwoLocusProcessLaw 0 0 2 haploidRecombinationUniform haploidRecombinationUniform 0 0
      (Measure.dirac haploidPositiveRecombinationStart) P) :
    ¬ Tendsto haploidDoubledUnitLaw atTop (𝓝 (haploidDiffusionUnitLaw hP.isProbabilityMeasure)) := by
  intro h
  have hConv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h haploidFocalUnitTest
  simp only [haploidDoubledUnitLaw_integral, haploidDiffusionUnitLaw_integral hP] at hConv
  have hStart : Tendsto (fun n => ldMarginalH (countGametes (haploidRecombinationCensus n)
      (haploidPositiveRecombinationCounts n))) atTop
      (𝓝 (eval haploidPositiveRecombinationStart.val focal *
        (1 - eval haploidPositiveRecombinationStart.val focal))) := by
    simp only [haploidPositiveRecombinationCounts_diversity]
    exact tendsto_const_nhds
  have hNot := doubled_haploid_clock_separates_focal_path_mean
    haploidRecombinationCensus haploidRecombinationCensus_pos haploidRecombinationCensus_tendsto
    haploidPositiveRecombinationRate (fun n => (haploidPositiveRecombinationRate_pos n).le)
    haploidPositiveRecombinationRate_le_one haploidPositiveRecombinationCounts
    haploidPositiveRecombinationStart hStart haploidPositiveRecombinationStart_diversity
    haploidRecombinationUniform_sum (R := 1) (by simpa using hP)
  exact hNot hConv

theorem measurable_durrettFourGameteVector : Measurable durrettFourGameteVector := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply (0, 0)
  · exact continuous_apply (0, 1)
  · exact continuous_apply (1, 0)
  · exact continuous_apply (1, 1)

def durrettUnitVector (w : GametePath) : Fin 4 → ℝ :=
  durrettFourGameteVector (w (1 : ℝ≥0))

theorem measurable_durrettUnitVector : Measurable durrettUnitVector :=
  measurable_durrettFourGameteVector.comp (ContinuousMap.measurable_eval (1 : ℝ≥0))

def durrettFourGameteUnitLaw {Q : Measure GametePath} (hQ : IsProbabilityMeasure Q) :
    ProbabilityMeasure (Fin 4 → ℝ) :=
  ⟨Q.map durrettUnitVector,
    (Measure.isProbabilityMeasure_map_iff measurable_durrettUnitVector.aemeasurable).mpr hQ⟩

/-- Source: durrett2008, sec. 8.2, Thms. 8.6, 8.8, pp. 322–325. -/
theorem exists_durrettFourGameteLaw_haploid_doubled_clock_not_weakly_convergent :
    ∃ (Q : Measure GametePath)
      (hQ : IsDurrettFourGameteProcessLaw 1 haploidPositiveRecombinationStart Q),
      ¬ Tendsto haploidDoubledUnitLaw atTop (𝓝 (durrettFourGameteUnitLaw hQ.isProbabilityMeasure)) := by
  obtain ⟨P, hP, _⟩ := haploidPositiveRecombinationDiffusion_existsUnique
  have hP' : IsTwoLocusProcessLaw 0 0 (2 * (1 : ℝ)) haploidRecombinationUniform
      haploidRecombinationUniform 0 0 (Measure.dirac haploidPositiveRecombinationStart) P := by
    simpa using hP
  have hQ := hP'.toDurrettFourGameteProcessLaw
  refine ⟨P.map durrettHalfTimePath, hQ, ?_⟩
  have heq : durrettFourGameteUnitLaw hQ.isProbabilityMeasure =
      haploidDiffusionUnitLaw hP.isProbabilityMeasure := by
    apply Subtype.ext
    change (P.map durrettHalfTimePath).map durrettUnitVector = P.map durrettUnitState
    rw [Measure.map_map measurable_durrettUnitVector continuous_durrettHalfTimePath.measurable]
    congr 1
    funext w
    change durrettFourGameteVector (w ((1 / 2 : ℝ≥0) * 1)) =
      durrettFourGameteVector (w (1 / 2 : ℝ≥0))
    rw [mul_one]
  rw [heq]
  exact haploid_positive_recombination_doubled_clock_not_weakly_convergent hP

end Rhone.Coalescent
