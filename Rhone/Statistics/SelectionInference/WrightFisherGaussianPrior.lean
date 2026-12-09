/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.Probability.Fisher.VanTrees
public import Rhone.Statistics.QuantitativeGenetics.GaussianBreederStandardDensity
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Rhone.Statistics.SelectionInference.WrightFisherBayesBound
/-! # Standard-normal prior for selected Wright-Fisher observations -/

@[expose] public section
namespace Rhone.Statistics.WrightFisherGaussianPrior
open MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Probability.Fisher
open scoped BigOperators

noncomputable def gaussianWrightFisherJoint (N n : ℕ) (i : Fin (N + 1))
    (s : ℝ) (ω : Fin n → Fin (N + 1)) : ℝ :=
  gaussianPDFReal 0 1 s * (wfSelectedChain N s).finitePathMass n i ω

noncomputable def gaussianWrightFisherRisk (N n : ℕ) (i : Fin (N + 1))
    (T : (Fin n → Fin (N + 1)) → ℝ) : ℝ :=
  ∫ ω, (∫ s : ℝ, (T ω - s) ^ 2 * gaussianWrightFisherJoint N n i s ω)
    ∂(Measure.count : Measure (Fin n → Fin (N + 1)))

theorem wfPathSelectionScore_abs_le (N n : ℕ) (s : ℝ) (i : Fin (N + 1))
    (ω : Fin n → Fin (N + 1)) :
    |wfPathSelectionScore N s n i ω| ≤ (n : ℝ) * (N : ℝ) := by
  induction n generalizing i with
  | zero => simp [wfPathSelectionScore]
  | succ n ih =>
    have hi : ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · by_cases hN : N = 0
        · simp [hN]
        · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).2
          exact_mod_cast i.is_le
    have hq := wfSelectedFrequency_mem s hi
    have hj0 : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _
    have hj1 : (ω 0 : ℝ) ≤ N := by exact_mod_cast (ω 0).is_le
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hstep : |(ω 0 : ℝ) - N * wfSelectedFrequency s ((i : ℝ) / N)| ≤ N := by
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hN hq.1,
        mul_le_mul_of_nonneg_left hq.2 hN]
    calc
      _ ≤ |(ω 0 : ℝ) - N * wfSelectedFrequency s ((i : ℝ) / N)| +
          |wfPathSelectionScore N s n (ω 0) (fun k => ω k.succ)| := abs_add_le _ _
      _ ≤ (N : ℝ) + n * N :=
        add_le_add hstep (ih (ω 0) (fun k => ω k.succ))
      _ = ((n + 1 : ℕ) : ℝ) * N := by push_cast; ring

theorem exists_gaussianWrightFisherBayesianDensity (N n : ℕ) (i : Fin (N + 1)) :
    ∃ M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))),
      (∀ s ω, M.density s ω = gaussianWrightFisherJoint N n i s ω) ∧
      (∀ s ω, M.derivative s ω = gaussianWrightFisherJoint N n i s ω *
        (wfPathSelectionScore N s n i ω - s)) := by
  classical
  let L (s : ℝ) (ω : Fin n → Fin (N + 1)) :=
    (wfSelectedChain N s).finitePathMass n i ω
  let S (s : ℝ) (ω : Fin n → Fin (N + 1)) := wfPathSelectionScore N s n i ω
  let q := gaussianWrightFisherJoint N n i
  let d (s : ℝ) (ω : Fin n → Fin (N + 1)) := q s ω * (S s ω - s)
  let C : ℝ := (n : ℝ) * (N : ℝ)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hLnn (s : ℝ) (ω : Fin n → Fin (N + 1)) : 0 ≤ L s ω :=
    FinChain.finitePathMass_nonneg _ _ _ _
  have hLone (s : ℝ) (ω : Fin n → Fin (N + 1)) : L s ω ≤ 1 := by
    have h := Finset.single_le_sum (fun a _ => hLnn s a) (Finset.mem_univ ω)
    simpa only [L, FinChain.sum_finitePathMass] using h
  have hLD (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun t => L t ω) (L s ω * S s ω) s := by
    have h := ((hasDerivAt_wfPathLogRatio N s n i ω).exp).const_mul
      ((wfChain N).finitePathMass n i ω)
    convert h using 1
    · funext t
      exact wf_finitePathMass_tilt N t n i ω
    · dsimp [L, S]
      rw [wf_finitePathMass_tilt]
      ring
  have hLm (ω : Fin n → Fin (N + 1)) : Measurable (fun s => L s ω) :=
    (continuous_iff_continuousAt.mpr fun s => (hLD s ω).continuousAt).measurable
  have hqnn (s : ℝ) (ω : Fin n → Fin (N + 1)) : 0 ≤ q s ω :=
    mul_nonneg (gaussianPDFReal_nonneg 0 1 s) (hLnn s ω)
  have hqle (s : ℝ) (ω : Fin n → Fin (N + 1)) : q s ω ≤ gaussianPDFReal 0 1 s := by
    change gaussianPDFReal 0 1 s * L s ω ≤ _
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hLone s ω)
  have hqm (ω : Fin n → Fin (N + 1)) : Measurable (fun s => q s ω) :=
    (measurable_gaussianPDFReal 0 1).mul (hLm ω)
  have hD (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun t => q t ω) (d s ω) s := by
    have h := (GaussianBreeder.standardGaussianPDF_hasDerivAt s).fun_mul (hLD s ω)
    convert h using 1 <;> dsimp [d, q, gaussianWrightFisherJoint, L]
    ring
  have hdm (ω : Fin n → Fin (N + 1)) : Measurable (fun s => d s ω) := by
    convert measurable_deriv (fun s => q s ω) using 1
    funext s
    exact (hD s ω).deriv.symm
  have hmass (ω : Fin n → Fin (N + 1)) : Integrable (fun s => q s ω) := by
    apply (integrable_gaussianPDFReal 0 1).mono' (hqm ω).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hqnn s ω)] using hqle s ω
  have hpoly : Integrable (fun s : ℝ => (C + |s|) ^ 2) (gaussianReal 0 1) := by
    have hc : MemLp (fun _ : ℝ => C) 2 (gaussianReal 0 1) := memLp_const C
    have hx : MemLp (fun s : ℝ => |s|) 2 (gaussianReal 0 1) := by
      simpa only [Real.norm_eq_abs, id_eq] using
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).norm
    exact (hc.add hx).integrable_sq
  have henv : Integrable (fun s : ℝ => gaussianPDFReal 0 1 s * (C + |s|) ^ 2) :=
    (GaussianBreeder.standardGaussian_integrable_iff _).mp hpoly
  have hquot (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      d s ω ^ 2 / q s ω = q s ω * (S s ω - s) ^ 2 := by
    dsimp [d]
    by_cases hz : q s ω = 0
    · simp [hz]
    · field_simp
  have hinfo (ω : Fin n → Fin (N + 1)) :
      Integrable (fun s => d s ω ^ 2 / q s ω) := by
    apply henv.mono' ((hdm ω).pow_const 2 |>.div (hqm ω)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro s
    change ‖d s ω ^ 2 / q s ω‖ ≤ _
    rw [Real.norm_eq_abs, hquot, abs_of_nonneg (mul_nonneg (hqnn s ω) (sq_nonneg _))]
    have hs := wfPathSelectionScore_abs_le N n s i ω
    have hb : |S s ω - s| ≤ C + |s| :=
      (abs_sub _ _).trans (add_le_add hs le_rfl)
    have hsq : (S s ω - s) ^ 2 ≤ (C + |s|) ^ 2 := by
      have hh := sq_le_sq₀ (abs_nonneg (S s ω - s)) (by positivity : 0 ≤ C + |s|)
      have hh' := hh.mpr hb
      simpa only [sq_abs] using hh'
    exact (mul_le_mul_of_nonneg_left hsq (hqnn s ω)).trans
      (mul_le_mul_of_nonneg_right (hqle s ω) (sq_nonneg _))
  refine ⟨{
    density := q
    derivative := d
    nonneg := hqnn
    measurable := measurable_from_prod_countable_left hqm
    hasDeriv := hD
    mass_inner_integrable := hmass
    marginal_integrable := Integrable.of_finite
    normalization := ?_
    information_inner_integrable := hinfo
    information_integrable := Integrable.of_finite }, ?_, ?_⟩
  · rw [integral_count, ← integral_finsetSum _ (fun ω _ => hmass ω)]
    have hsum (s : ℝ) : ∑ ω, q s ω = gaussianPDFReal 0 1 s := by
      dsimp [q, gaussianWrightFisherJoint]
      rw [← Finset.mul_sum, FinChain.sum_finitePathMass, mul_one]
    simp_rw [hsum]
    exact integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem gaussianWrightFisherEstimatorRegular (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (_hfactor : ∀ s ω, M.density s ω = gaussianWrightFisherJoint N n i s ω)
    (T : (Fin n → Fin (N + 1)) → ℝ) :
    BayesianEstimatorRegular M T := by
  classical
  let C : ℝ := (n : ℝ) * (N : ℝ)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨B, hB, hBd⟩ := exists_gaussianWrightFisherBayesianDensity N n i
  have hderiv (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      M.derivative s ω = M.density s ω * (wfPathSelectionScore N s n i ω - s) := by
    have he : (fun t => M.density t ω) = (fun t => B.density t ω) :=
      funext fun t => (_hfactor t ω).trans (hB t ω).symm
    have hh := B.hasDeriv s ω
    rw [← he] at hh
    rw [(M.hasDeriv s ω).unique hh, hBd, ← _hfactor]
  have hqle (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      M.density s ω ≤ gaussianPDFReal 0 1 s := by
    have hLnn (ω' : Fin n → Fin (N + 1)) :
        0 ≤ (wfSelectedChain N s).finitePathMass n i ω' :=
      FinChain.finitePathMass_nonneg _ _ _ _
    have hLone : (wfSelectedChain N s).finitePathMass n i ω ≤ 1 := by
      have hh := Finset.single_le_sum (fun a _ => hLnn a) (Finset.mem_univ ω)
      simpa only [FinChain.sum_finitePathMass] using hh
    rw [_hfactor]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) hLone
  have hqm (ω : Fin n → Fin (N + 1)) : Measurable (fun s => M.density s ω) :=
    (show Differentiable ℝ (fun s => M.density s ω) from
      fun s => (M.hasDeriv s ω).differentiableAt).continuous.measurable
  have hdm (ω : Fin n → Fin (N + 1)) : Measurable (fun s => M.derivative s ω) := by
    convert measurable_deriv (fun s => M.density s ω) using 1
    funext s
    exact (M.hasDeriv s ω).deriv.symm
  have hregular (ω : Fin n → Fin (N + 1)) :
      Integrable (fun s => (T ω - s) * M.density s ω) ∧
        Integrable (fun s => (T ω - s) * M.derivative s ω) ∧
        Integrable (fun s => (T ω - s) ^ 2 * M.density s ω) := by
    let K : ℝ := |T ω| + C + 1
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hpoly : Integrable (fun s : ℝ => (K + |s|) ^ 2) (gaussianReal 0 1) := by
      have hc : MemLp (fun _ : ℝ => K) 2 (gaussianReal 0 1) := memLp_const K
      have hx : MemLp (fun s : ℝ => |s|) 2 (gaussianReal 0 1) := by
        simpa only [Real.norm_eq_abs, id_eq] using
          (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).norm
      exact (hc.add hx).integrable_sq
    have henv : Integrable (fun s : ℝ => gaussianPDFReal 0 1 s * (K + |s|) ^ 2) :=
      (GaussianBreeder.standardGaussian_integrable_iff _).mp hpoly
    have hA (s : ℝ) : 1 ≤ K + |s| := by dsimp [K]; linarith [abs_nonneg (T ω), abs_nonneg s]
    have hTbound (s : ℝ) : |T ω - s| ≤ K + |s| := by
      have hh := abs_sub (T ω) s
      dsimp [K]
      linarith
    have hSbound (s : ℝ) : |wfPathSelectionScore N s n i ω - s| ≤ K + |s| := by
      have hh := (abs_sub (wfPathSelectionScore N s n i ω) s).trans
        (add_le_add (wfPathSelectionScore_abs_le N n s i ω) le_rfl)
      change |wfPathSelectionScore N s n i ω - s| ≤ |T ω| + C + 1 + |s|
      linarith [abs_nonneg (T ω)]
    have he : Integrable (fun s => (T ω - s) * M.density s ω) := by
      apply henv.mono' (((measurable_const.sub measurable_id).mul (hqm ω)).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro s
      change ‖(T ω - s) * M.density s ω‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.nonneg s ω)]
      have ha : K + |s| ≤ (K + |s|) ^ 2 := by nlinarith [hA s]
      have hh := (hTbound s).trans ha
      calc
        |T ω - s| * M.density s ω ≤ (K + |s|) ^ 2 * M.density s ω :=
          mul_le_mul_of_nonneg_right hh (M.nonneg s ω)
        _ ≤ gaussianPDFReal 0 1 s * (K + |s|) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left (hqle s ω) (sq_nonneg (K + |s|))]
    have hc : Integrable (fun s => (T ω - s) * M.derivative s ω) := by
      apply henv.mono' (((measurable_const.sub measurable_id).mul (hdm ω)).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro s
      change ‖(T ω - s) * M.derivative s ω‖ ≤ _
      rw [Real.norm_eq_abs, hderiv, abs_mul, abs_mul, abs_of_nonneg (M.nonneg s ω)]
      have hh : |T ω - s| * |wfPathSelectionScore N s n i ω - s| ≤ (K + |s|) ^ 2 := by
        simpa only [sq] using mul_le_mul (hTbound s) (hSbound s)
          (abs_nonneg _) (by positivity : 0 ≤ K + |s|)
      calc
        |T ω - s| * (M.density s ω * |wfPathSelectionScore N s n i ω - s|) =
            M.density s ω * (|T ω - s| * |wfPathSelectionScore N s n i ω - s|) := by ring
        _ ≤ M.density s ω * (K + |s|) ^ 2 := mul_le_mul_of_nonneg_left hh (M.nonneg s ω)
        _ ≤ gaussianPDFReal 0 1 s * (K + |s|) ^ 2 :=
          mul_le_mul_of_nonneg_right (hqle s ω) (sq_nonneg _)
    have hr : Integrable (fun s => (T ω - s) ^ 2 * M.density s ω) := by
      apply henv.mono' ((((measurable_const.sub measurable_id).pow_const 2).mul
        (hqm ω)).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro s
      change ‖(T ω - s) ^ 2 * M.density s ω‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (M.nonneg s ω))]
      have hh : (T ω - s) ^ 2 ≤ (K + |s|) ^ 2 := by
        have hsq := (sq_le_sq₀ (abs_nonneg (T ω - s)) (by positivity : 0 ≤ K + |s|)).2
          (hTbound s)
        simpa only [sq_abs] using hsq
      exact (mul_le_mul_of_nonneg_right hh (M.nonneg s ω)).trans (by
        have hg := mul_le_mul_of_nonneg_right (hqle s ω) (sq_nonneg (K + |s|))
        nlinarith only [hg])
    exact ⟨he, hc, hr⟩
  exact {
    measurable := measurable_of_countable T
    error_integrable := fun ω => (hregular ω).1
    cross_integrable := fun ω => (hregular ω).2.1
    risk_inner_integrable := fun ω => (hregular ω).2.2
    risk_integrable := Integrable.of_finite }

theorem gaussianWrightFisherRisk_lower (N n : ℕ) (i : Fin (N + 1))
    (T : (Fin n → Fin (N + 1)) → ℝ) :
    1 / (1 + (n : ℝ) * (N : ℝ) / 4) ≤ gaussianWrightFisherRisk N n i T := by
  classical
  obtain ⟨M, hM, _⟩ := exists_gaussianWrightFisherBayesianDensity N n i
  have hT := gaussianWrightFisherEstimatorRegular N n i M hM T
  have hp : (∫ s : ℝ, (deriv (gaussianPDFReal 0 1) s) ^ 2 /
      gaussianPDFReal 0 1 s) = 1 := by
    have hpoint (s : ℝ) : (deriv (gaussianPDFReal 0 1) s) ^ 2 /
        gaussianPDFReal 0 1 s = gaussianPDFReal 0 1 s * s ^ 2 := by
      rw [(GaussianBreeder.standardGaussianPDF_hasDerivAt s).deriv]
      have hz : gaussianPDFReal 0 1 s ≠ 0 :=
        (gaussianPDFReal_pos 0 1 s (one_ne_zero : (1 : NNReal) ≠ 0)).ne'
      field_simp
    simp_rw [hpoint]
    have hconvert := integral_gaussianReal_eq_integral_smul
      (E := ℝ) (f := fun s : ℝ => s ^ 2) (μ := 0) (v := 1)
      (one_ne_zero : (1 : NNReal) ≠ 0)
    simp only [smul_eq_mul] at hconvert
    rw [← hconvert]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa only [sub_zero, NNReal.coe_one] using hv
  have h := WrightFisherBayesBound.wf_vanTrees_lower N n i M
    (gaussianPDFReal 0 1) hM T hT
  have hrisk : bayesRisk M T = gaussianWrightFisherRisk N n i T := by
    unfold bayesRisk gaussianWrightFisherRisk
    simp_rw [hM]
  simpa only [hp, hrisk] using h.2

end Rhone.Statistics.WrightFisherGaussianPrior
