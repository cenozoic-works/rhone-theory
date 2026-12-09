/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.QuantitativeGenetics.ThresholdLiability
public import Rhone.Dynamics.TraitBalance
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bulmer effect: truncation variance reduction, equilibrium, and rebound

Source: bulmer1971, eq. (17)–(24), pp. 206–209; bulmer1974, eq. (4)–(12), pp. 282–285. -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.BulmerEffect

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ProbabilityTheory

/-- Source: bulmer1971, eq. (19), p. 207. -/
theorem normal_tail_prob_pos (x : ℝ) :
    0 < (gaussianReal 0 1).real (Ioi x) := by
  have hsub : Icc (x + 1) (x + 2) ⊆ Ioi x := fun z hz => mem_Ioi.mpr (by linarith [hz.1])
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (|x| + 2) :=
    gaussianPDFReal_pos 0 (1 : ℝ≥0) (|x| + 2) (by norm_num)
  have hmono : ∀ z ∈ Icc (x + 1) (x + 2),
      gaussianPDF 0 1 (|x| + 2) ≤ gaussianPDF 0 1 z := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    have hzabs : |z| ≤ |x| + 2 := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le x, hz.1]
      · linarith [le_abs_self x, hz.2]
    have hsq : z ^ 2 ≤ (|x| + 2) ^ 2 := by
      nlinarith [sq_abs z, abs_nonneg z, abs_nonneg x]
    linarith
  have hmeas_pos : 0 < gaussianReal 0 1 (Ioi x) := by
    calc
      (0 : ℝ≥0∞) < gaussianPDF 0 1 (|x| + 2) :=
        ENNReal.ofReal_pos.mpr hpdf_pos
      _ = gaussianPDF 0 1 (|x| + 2) * volume (Icc (x + 1) (x + 2)) := by
        rw [Real.volume_Icc]
        have h1 : x + 2 - (x + 1) = 1 := by ring
        rw [h1, ENNReal.ofReal_one, mul_one]
      _ = ∫⁻ _ in Icc (x + 1) (x + 2), gaussianPDF 0 1 (|x| + 2) ∂volume := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Icc (x + 1) (x + 2), gaussianPDF 0 1 z ∂volume :=
        setLIntegral_mono' measurableSet_Icc hmono
      _ = gaussianReal 0 1 (Icc (x + 1) (x + 2)) := by
        rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
          withDensity_apply _ measurableSet_Icc]
      _ ≤ gaussianReal 0 1 (Ioi x) := measure_mono hsub
  exact ENNReal.toReal_pos (ne_of_gt hmeas_pos) (measure_ne_top _ _)

/-- Source: bulmer1971, eq. (19)–(20), p. 207. -/
theorem normal_tail_second_moment (x : ℝ) :
    (∫ z in Ioi x, z ^ 2 ∂gaussianReal 0 1) =
      x * gaussianPDFReal 0 1 x + (gaussianReal 0 1).real (Ioi x) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hPDF (z : ℝ) : gaussianPDFReal 0 1 z = c * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, c]
    congr 1
    congr 1
    ring
  have hder (z : ℝ) : HasDerivAt
      (fun y : ℝ => -y * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      ((z ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) z := by
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2))
        (-z * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) z := by
      convert (((hasDerivAt_pow 2 z).const_mul (-(1 / 2 : ℝ))).exp) using 1
      ring
    convert h1.mul h2 using 1
    ring
  have ht_pos : Tendsto (fun z : ℝ => z * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (f := fun z : ℝ => z * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      (g := fun z : ℝ => 2 / z) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      exact mul_nonneg (by linarith) (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hz0 : 0 < z := by linarith
      have hexp : z ^ 2 / 2 ≤ Real.exp ((1 / 2 : ℝ) * z ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * z ^ 2)]
      have hpos : 0 < Real.exp ((1 / 2 : ℝ) * z ^ 2) := Real.exp_pos _
      have hinv : Real.exp (-(1 / 2 : ℝ) * z ^ 2) = (Real.exp ((1 / 2 : ℝ) * z ^ 2))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hinv, le_div_iff₀ hz0]
      have h2 : z ^ 2 * (Real.exp ((1 / 2 : ℝ) * z ^ 2))⁻¹ ≤ 2 := by
        rw [mul_inv_le_iff₀ hpos]
        linarith
      nlinarith
    · simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  have ht : Tendsto (fun z : ℝ => -z * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) atTop (𝓝 0) := by
    simpa only [neg_mul, neg_zero] using ht_pos.neg
  have hsq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hsub_int : Integrable (fun z : ℝ => z ^ 2 - 1) (gaussianReal 0 1) :=
    hsq_int.sub (integrable_const (1 : ℝ))
  have hvol_int : Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * (z ^ 2 - 1)) volume := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)] at hsub_int
    have h1 := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)).mp hsub_int
    refine h1.congr (ae_of_all _ fun z => ?_)
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), mul_comm]
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hexp_int : Integrable (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      volume := by
    refine (hvol_int.const_mul c⁻¹).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hPDF]
    field_simp [ne_of_gt hc_pos]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun z _ => hder z)
    hexp_int.integrableOn ht
  have hdiff : (∫ z in Ioi x, (z ^ 2 - 1) ∂gaussianReal 0 1) = x * gaussianPDFReal 0 1 x := by
    rw [← integral_indicator measurableSet_Ioi,
      integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hmove :
        (fun z : ℝ => gaussianPDFReal 0 1 z • (Ioi x).indicator (fun y => y ^ 2 - 1) z) =
          (Ioi x).indicator (fun z => c * ((z ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))) := by
      ext z
      by_cases hz : z ∈ Ioi x
      · simp only [hz, indicator_of_mem, smul_eq_mul, hPDF]
        ring
      · simp only [indicator_of_notMem hz, smul_zero]
    rw [hmove, integral_indicator measurableSet_Ioi, integral_const_mul, hftc, hPDF]
    ring
  have hsplit : (∫ z in Ioi x, (z ^ 2 - 1) ∂gaussianReal 0 1) =
      (∫ z in Ioi x, z ^ 2 ∂gaussianReal 0 1) - (gaussianReal 0 1).real (Ioi x) := by
    rw [integral_sub hsq_int.integrableOn (integrable_const (1 : ℝ)).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
  linarith

/-- Source: bulmer1971, eq. (19), p. 207. -/
def selectionIntensity (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x / (gaussianReal 0 1).real (Ioi x)

/-- Source: bulmer1971, eq. (20), p. 207. -/
def truncationK (x : ℝ) : ℝ :=
  selectionIntensity x * (selectionIntensity x - x)

/-- Source: bulmer1971, eq. (20), p. 207. -/
def truncatedStdNormalLaw (x : ℝ) : Measure ℝ :=
  (gaussianReal 0 1)[|Ioi x]

/-- Source: bulmer1971, eq. (20), p. 207. -/
def truncatedStdNormalVar (x : ℝ) : ℝ :=
  Var[id; truncatedStdNormalLaw x]

/-- Source: bulmer1971, eq. (20), p. 207. -/
theorem truncatedStdNormalLaw_probability (x : ℝ) :
    IsProbabilityMeasure (truncatedStdNormalLaw x) := by
  have hpos : 0 < (gaussianReal 0 1).real (Ioi x) := normal_tail_prob_pos x
  have hne : gaussianReal 0 1 (Ioi x) ≠ 0 := by
    intro h0
    simp only [Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact cond_isProbabilityMeasure hne

/-- Source: bulmer1971, eq. (19), p. 207. -/
theorem selectionIntensity_pos (x : ℝ) : 0 < selectionIntensity x :=
  div_pos (gaussianPDFReal_pos 0 (1 : ℝ≥0) x (by norm_num)) (normal_tail_prob_pos x)

/-- Source: bulmer1971, eq. (19)–(20), p. 207. -/
theorem lt_selectionIntensity (x : ℝ) : x < selectionIntensity x := by
  have hp : 0 < (gaussianReal 0 1).real (Ioi x) := normal_tail_prob_pos x
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hdiff : gaussianPDFReal 0 1 x - x * (gaussianReal 0 1).real (Ioi x) =
      ∫ z in Ioi x, (z - x) ∂gaussianReal 0 1 := by
    rw [integral_sub hid.integrableOn (integrable_const x).integrableOn,
      ThresholdLiability.normal_tail_first_moment, setIntegral_const, smul_eq_mul, mul_comm]
  have hsub : Ioi (x + 1) ⊆ Ioi x := fun z hz =>
    mem_Ioi.mpr (by linarith [mem_Ioi.mp hz])
  have hpos_int : 0 < ∫ z in Ioi x, (z - x) ∂gaussianReal 0 1 := by
    calc
      0 < (gaussianReal 0 1).real (Ioi (x + 1)) := normal_tail_prob_pos (x + 1)
      _ = ∫ _ in Ioi (x + 1), (1 : ℝ) ∂gaussianReal 0 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ z in Ioi (x + 1), (z - x) ∂gaussianReal 0 1 := by
        refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
          (hid.sub (integrable_const x)).integrableOn measurableSet_Ioi ?_
        intro z hz
        linarith [mem_Ioi.mp hz]
      _ ≤ ∫ z in Ioi x, (z - x) ∂gaussianReal 0 1 := by
        refine setIntegral_mono_set (hid.sub (integrable_const x)).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => by
            change 0 ≤ z - x
            linarith [mem_Ioi.mp hz])
          (Eventually.of_forall hsub)
  rw [selectionIntensity, lt_div_iff₀ hp]
  linarith

private theorem truncatedStdNormalLaw_memLp_id (x : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (truncatedStdNormalLaw x) := by
  have hpos : 0 < (gaussianReal 0 1).real (Ioi x) := normal_tail_prob_pos x
  have hne : gaussianReal 0 1 (Ioi x) ≠ 0 := by
    intro h0
    simp only [Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hle : truncatedStdNormalLaw x ≤ (gaussianReal 0 1 (Ioi x))⁻¹ • gaussianReal 0 1 := by
    rw [truncatedStdNormalLaw, ProbabilityTheory.cond]
    gcongr
    exact Measure.restrict_le_self
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).of_measure_le_smul
    (ENNReal.inv_ne_top.mpr hne) hle

/-- Source: bulmer1971, eq. (19), p. 207. -/
theorem truncated_normal_mean (x : ℝ) :
    (∫ z, z ∂truncatedStdNormalLaw x) = selectionIntensity x := by
  rw [truncatedStdNormalLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, ThresholdLiability.normal_tail_first_moment, selectionIntensity, div_eq_inv_mul]
  rfl

/-- Source: bulmer1971, eq. (19)–(20), p. 207. -/
theorem truncated_normal_second_moment (x : ℝ) :
    (∫ z, z ^ 2 ∂truncatedStdNormalLaw x) = x * selectionIntensity x + 1 := by
  have hp : (gaussianReal 0 1).real (Ioi x) ≠ 0 := ne_of_gt (normal_tail_prob_pos x)
  rw [truncatedStdNormalLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, normal_tail_second_moment, selectionIntensity]
  change ((gaussianReal 0 1).real (Ioi x))⁻¹ *
      (x * gaussianPDFReal 0 1 x + (gaussianReal 0 1).real (Ioi x)) =
    x * (gaussianPDFReal 0 1 x / (gaussianReal 0 1).real (Ioi x)) + 1
  field_simp [hp]

/-- Source: bulmer1971, eq. (20), p. 207. -/
theorem truncated_normal_variance (x : ℝ) :
    truncatedStdNormalVar x = 1 - truncationK x := by
  have := truncatedStdNormalLaw_probability x
  rw [truncatedStdNormalVar, variance_eq_sub (truncatedStdNormalLaw_memLp_id x)]
  change (∫ z, z ^ 2 ∂truncatedStdNormalLaw x) - (∫ z, z ∂truncatedStdNormalLaw x) ^ 2 =
    1 - truncationK x
  rw [truncated_normal_second_moment, truncated_normal_mean, truncationK]
  ring

/-- Source: bulmer1971, eq. (20), p. 207. -/
theorem truncatedStdNormalVar_pos (x : ℝ) : 0 < truncatedStdNormalVar x := by
  have := truncatedStdNormalLaw_probability x
  have hp : 0 < (gaussianReal 0 1).real (Ioi x) := normal_tail_prob_pos x
  have hmem : MemLp (id : ℝ → ℝ) 2 (truncatedStdNormalLaw x) := truncatedStdNormalLaw_memLp_id x
  rw [truncatedStdNormalVar, variance_eq_integral hmem.aemeasurable]
  change 0 < ∫ z, (z - ∫ w, w ∂truncatedStdNormalLaw x) ^ 2 ∂truncatedStdNormalLaw x
  rw [truncated_normal_mean, truncatedStdNormalLaw, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  change 0 < ((gaussianReal 0 1).real (Ioi x))⁻¹ *
    ∫ z in Ioi x, (z - selectionIntensity x) ^ 2 ∂gaussianReal 0 1
  apply mul_pos (inv_pos.mpr hp)
  let m := selectionIntensity x
  let a := max x m + 1
  have hsub : Ioi a ⊆ Ioi x := fun z hz => by
    have : a < z := mem_Ioi.mp hz
    have : x ≤ max x m := le_max_left x m
    exact mem_Ioi.mpr (by linarith)
  have hint : Integrable (fun z : ℝ => (z - m) ^ 2) (gaussianReal 0 1) := by
    have h1 : MemLp (fun z : ℝ => z - m) 2 (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).sub (memLp_const m)
    exact h1.integrable_sq
  calc
    0 < (gaussianReal 0 1).real (Ioi a) := normal_tail_prob_pos a
    _ = ∫ _ in Ioi a, (1 : ℝ) ∂gaussianReal 0 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ z in Ioi a, (z - m) ^ 2 ∂gaussianReal 0 1 := by
      refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
        hint.integrableOn measurableSet_Ioi ?_
      intro z hz
      have hza : a < z := mem_Ioi.mp hz
      have hzm : 1 < z - m := by linarith [le_max_right x m]
      nlinarith
    _ ≤ ∫ z in Ioi x, (z - m) ^ 2 ∂gaussianReal 0 1 := by
      refine setIntegral_mono_set hint.integrableOn
        (ae_of_all _ fun z => sq_nonneg (z - m))
        (Eventually.of_forall hsub)

/-- Source: bulmer1971, eq. (20), p. 207. -/
theorem truncation_variance_reduction_factor_mem_Ioo (x : ℝ) :
    truncationK x ∈ Ioo 0 1 := by
  constructor
  · exact mul_pos (selectionIntensity_pos x) (sub_pos.mpr (lt_selectionIntensity x))
  · have hvar : 0 < truncatedStdNormalVar x := truncatedStdNormalVar_pos x
    rw [truncated_normal_variance] at hvar
    linarith

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
def stabilizingK (VP ωSq : ℝ) : ℝ :=
  VP / (VP + ωSq)

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
theorem stabilizingK_mem_Ioo {VP ωSq : ℝ} (hVP : 0 < VP) (hω : 0 < ωSq) :
    stabilizingK VP ωSq ∈ Ioo 0 1 := by
  constructor
  · exact div_pos hVP (by linarith)
  · rw [stabilizingK, div_lt_one (by linarith)]
    linarith

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
theorem stabilizing_selected_variance_eq (VP ωSq : ℝ≥0) (hVP : 0 < VP) (hω : 0 < ωSq) :
    (Dynamics.TraitBalance.selectedVariance VP ωSq : ℝ) =
      (1 - stabilizingK (VP : ℝ) (ωSq : ℝ)) * (VP : ℝ) := by
  have hv : 0 < (VP : ℝ) := NNReal.coe_pos.mpr hVP
  have hs : 0 < (ωSq : ℝ) := NNReal.coe_pos.mpr hω
  simp only [Dynamics.TraitBalance.selectedVariance, stabilizingK, NNReal.coe_div,
    NNReal.coe_mul, NNReal.coe_add]
  field_simp [ne_of_gt (add_pos hv hs)]
  ring

private theorem gaussian_orthogonal_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E : Ω → ℝ} {vA vE : ℝ≥0}
    (hP : 0 < vA + vE) (hA : HasLaw A (gaussianReal 0 vA) μ)
    (hE : HasLaw E (gaussianReal 0 vE) μ) (hAE : A ⟂ᵢ[μ] E) :
    let P := A + E
    let h2 : ℝ := (vA : ℝ) / ((vA : ℝ) + (vE : ℝ))
    let U := A - h2 • P
    HasLaw P (gaussianReal 0 (vA + vE)) μ ∧ U ⟂ᵢ[μ] P ∧
      MemLp U 2 μ ∧ Var[U; μ] = (1 - h2) * (vA : ℝ) := by
  dsimp
  let P := A + E
  let h2 : ℝ := (vA : ℝ) / ((vA : ℝ) + (vE : ℝ))
  let U := A - h2 • P
  have hVP_pos : 0 < (vA : ℝ) + (vE : ℝ) := by exact_mod_cast hP
  have hP_law : HasLaw P (gaussianReal 0 (vA + vE)) μ :=
    ⟨hA.aemeasurable.add hE.aemeasurable, by
      simpa only [P, zero_add] using gaussianReal_add_gaussianReal_of_indepFun hAE hA hE⟩
  have ha := hA.memLp (memLp_id_gaussianReal 2)
  have he := hE.memLp (memLp_id_gaussianReal 2)
  have hp := hP_law.memLp (memLp_id_gaussianReal 2)
  have hu : MemLp U 2 μ := ha.sub (hp.const_smul _)
  have hva : Var[A; μ] = vA := by
    rw [← variance_id_map hA.aemeasurable, hA.map_eq, variance_id_gaussianReal]
  have hvp : Var[P; μ] = (vA : ℝ) + (vE : ℝ) := by
    rw [← variance_id_map hP_law.aemeasurable, hP_law.map_eq, variance_id_gaussianReal,
      NNReal.coe_add]
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let total := fst + snd
  have hJoint : HasGaussianLaw (fun ω => (U ω, P ω)) μ := by
    simpa [U, P, fst, snd, total, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
      (IndepFun.hasGaussianLaw hA.hasGaussianLaw hE.hasGaussianLaw hAE).map_fun
        ((fst - h2 • total).prod total)
  have hcovAP : cov[A, P; μ] = vA := by
    change cov[A, A + E; μ] = vA
    rw [covariance_add_right ha ha he, covariance_self hA.aemeasurable, hva,
      hAE.covariance_eq_zero ha he, add_zero]
  have hUP_cov : cov[U, P; μ] = 0 := by
    change cov[A - h2 • P, P; μ] = 0
    rw [covariance_sub_left ha (hp.const_smul _) hp, covariance_smul_left,
      covariance_self hP_law.aemeasurable, hvp, hcovAP]
    dsimp [h2]
    field_simp [ne_of_gt hVP_pos]
    ring
  have hUP : U ⟂ᵢ[μ] P := hJoint.indepFun_of_covariance_eq_zero hUP_cov
  have hvarU : Var[U; μ] = (1 - h2) * (vA : ℝ) := by
    have hrec : A = U + h2 • P := by
      dsimp [U]
      abel
    have hvsum : Var[A; μ] = Var[U; μ] + Var[h2 • P; μ] := by
      rw [hrec]
      exact (hUP.comp measurable_id (measurable_const.mul measurable_id)).variance_add
        hu (hp.const_smul h2)
    rw [hva, variance_smul, hvp] at hvsum
    dsimp [h2] at hvsum ⊢
    field_simp [ne_of_gt hVP_pos] at hvsum ⊢
    nlinarith
  exact ⟨hP_law, hUP, hu, hvarU⟩

private theorem map_pair_cond_snd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U P : Ω → ℝ} (hU : AEMeasurable U μ) (hP : AEMeasurable P μ)
    (hUP : U ⟂ᵢ[μ] P) {S : Set ℝ} (hS : MeasurableSet S) (hPS : μ (P ⁻¹' S) ≠ 0) :
    (μ[|P ⁻¹' S]).map (fun ω => (U ω, P ω)) = (μ.map U).prod ((μ.map P)[|S]) := by
  have hpair : AEMeasurable (fun ω => (U ω, P ω)) μ := hU.prodMk hP
  have hpair_cond : AEMeasurable (fun ω => (U ω, P ω)) (μ[|P ⁻¹' S]) :=
    hpair.mono_ac cond_absolutelyContinuous
  have := cond_isProbabilityMeasure hPS
  have hPS_map : (μ.map P) S ≠ 0 := by
    rwa [Measure.map_apply_of_aemeasurable hP hS]
  have := cond_isProbabilityMeasure hPS_map
  have := (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hP).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hpair_cond).mpr inferInstance
  refine (Measure.prod_eq fun A C hA hC => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hpair_cond (hA.prod hC),
    ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' (hP.nullMeasurableSet_preimage hS)]
  have hinter : (fun ω => (U ω, P ω)) ⁻¹' (A ×ˢ C) ∩ P ⁻¹' S =
      U ⁻¹' A ∩ P ⁻¹' (C ∩ S) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod, and_assoc]
  rw [hinter, hUP.measure_inter_preimage_eq_mul A (C ∩ S) hA (hC.inter hS),
    ← Measure.map_apply_of_aemeasurable hU hA,
    ← Measure.map_apply_of_aemeasurable hP (hC.inter hS),
    ← Measure.map_apply_of_aemeasurable hP hS,
    ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hC]
  ring

private theorem map_pair_withDensity_snd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U P : Ω → ℝ} (hU : AEMeasurable U μ) (hP : AEMeasurable P μ)
    (hUP : U ⟂ᵢ[μ] P) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (c : ℝ≥0∞)
    (hprob : IsProbabilityMeasure (c • (μ.map P).withDensity w)) :
    (c • μ.withDensity (fun ω => w (P ω))).map (fun ω => (U ω, P ω)) =
      (μ.map U).prod (c • (μ.map P).withDensity w) := by
  have hpair : AEMeasurable (fun ω => (U ω, P ω)) μ := hU.prodMk hP
  have hac : c • μ.withDensity (fun ω => w (P ω)) ≪ μ :=
    (withDensity_absolutelyContinuous _ _).smul_left c
  have hpair_w : AEMeasurable (fun ω => (U ω, P ω))
      (c • μ.withDensity (fun ω => w (P ω))) := hpair.mono_ac hac
  have hprod : μ.map (fun ω => (U ω, P ω)) = (μ.map U).prod (μ.map P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU hP).mp hUP
  have := (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hP).mpr inferInstance
  have htot : (c • μ.withDensity (fun ω => w (P ω))) univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have h1 : ∫⁻ ω, w (P ω) ∂μ = ∫⁻ y, w y ∂(μ.map P) :=
      (lintegral_map' hw.aemeasurable hP).symm
    rw [h1]
    have h2 := hprob.measure_univ
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h2
    exact h2
  have : IsProbabilityMeasure (c • μ.withDensity (fun ω => w (P ω))) := ⟨htot⟩
  have := (Measure.isProbabilityMeasure_map_iff hpair_w).mpr inferInstance
  refine (Measure.prod_eq fun A C hA hC => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hpair_w (hA.prod hC),
    Measure.smul_apply, smul_eq_mul,
    withDensity_apply₀ _ (hpair.nullMeasurableSet_preimage (hA.prod hC))]
  let g : ℝ × ℝ → ℝ≥0∞ := (A ×ˢ C).indicator (w ∘ Prod.snd)
  have hg : Measurable g := (hw.comp measurable_snd).indicator (hA.prod hC)
  have hlin : ∫⁻ ω in (fun ω => (U ω, P ω)) ⁻¹' (A ×ˢ C), w (P ω) ∂μ =
      ∫⁻ p, g p ∂((μ.map U).prod (μ.map P)) := by
    rw [← lintegral_indicator₀ (hpair.nullMeasurableSet_preimage (hA.prod hC))]
    have hcomp : ((fun ω => (U ω, P ω)) ⁻¹' (A ×ˢ C)).indicator (fun ω => w (P ω)) =
        fun ω => g (U ω, P ω) := by
      ext ω
      by_cases hω : (U ω, P ω) ∈ A ×ˢ C
      · have hmem : ω ∈ (fun ω => (U ω, P ω)) ⁻¹' (A ×ˢ C) := hω
        simp only [g, indicator_of_mem hω, indicator_of_mem hmem, Function.comp_apply]
      · have hnot : ω ∉ (fun ω => (U ω, P ω)) ⁻¹' (A ×ˢ C) := hω
        simp only [g, indicator_of_notMem hω, indicator_of_notMem hnot]
    rw [hcomp, ← lintegral_map' hg.aemeasurable hpair, hprod]
  rw [hlin, lintegral_prod g hg.aemeasurable]
  have hinner : ∀ x : ℝ,
      (∫⁻ y, g (x, y) ∂(μ.map P)) =
        A.indicator (fun _ => ∫⁻ y in C, w y ∂(μ.map P)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator hC]
      congr 1
      ext y
      by_cases hy : y ∈ C
      · have hxy : (x, y) ∈ A ×ˢ C := ⟨hx, hy⟩
        simp only [g, indicator_of_mem hxy, indicator_of_mem hy, Function.comp_apply]
      · have hxy : (x, y) ∉ A ×ˢ C := fun h => hy h.2
        simp only [g, indicator_of_notMem hxy, indicator_of_notMem hy]
    · rw [indicator_of_notMem hx]
      have hzero : (fun y => g (x, y)) = fun _ => 0 := by
        ext y
        have hxy : (x, y) ∉ A ×ˢ C := fun h => hx h.1
        simp only [g, indicator_of_notMem hxy]
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator_const hA, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hC]
  ring

private theorem variance_prod_linear_comb (ν1 ν2 : Measure ℝ)
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2]
    (h1 : MemLp (id : ℝ → ℝ) 2 ν1) (h2 : MemLp (id : ℝ → ℝ) 2 ν2) (a : ℝ) :
    Var[fun p : ℝ × ℝ => p.1 + a * p.2; ν1.prod ν2] =
      Var[id; ν1] + a ^ 2 * Var[id; ν2] := by
  have hf_mem : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν1.prod ν2) := h1.comp_fst ν2
  have hs_mem : MemLp (fun p : ℝ × ℝ => p.2) 2 (ν1.prod ν2) := h2.comp_snd ν1
  have hcov : cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; ν1.prod ν2] = 0 :=
    covariance_fst_snd_prod (X := fun z : ℝ => z) (Y := fun z : ℝ => z) h1 h2
  change Var[(fun p : ℝ × ℝ => p.1) + a • (fun p : ℝ × ℝ => p.2); ν1.prod ν2] = _
  rw [variance_add hf_mem (hs_mem.const_smul a), covariance_smul_right,
    hcov, mul_zero, mul_zero, add_zero, variance_smul]
  have hf : Var[fun p : ℝ × ℝ => p.1; ν1.prod ν2] = Var[id; ν1] := by
    change Var[id ∘ Prod.fst; ν1.prod ν2] = Var[id; ν1]
    rw [← variance_map aemeasurable_id measurable_fst.aemeasurable, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hs : Var[fun p : ℝ × ℝ => p.2; ν1.prod ν2] = Var[id; ν2] := by
    change Var[id ∘ Prod.snd; ν1.prod ν2] = Var[id; ν2]
    rw [← variance_map aemeasurable_id measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [hf, hs]

private theorem scaled_gaussian_map (vP : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => Real.sqrt (vP : ℝ) * z) = gaussianReal 0 vP := by
  have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt (vP : ℝ))
  rw [mul_zero] at h
  rw [h]
  congr 1
  ext
  change (Real.sqrt (vP : ℝ)) ^ 2 * 1 = (vP : ℝ)
  rw [mul_one, Real.sq_sqrt (NNReal.coe_nonneg vP)]

private theorem scaled_gaussian_cond_Ioi (vP : ℝ≥0) (hvP : 0 < vP) (x : ℝ) :
    (gaussianReal 0 vP)[|Ioi (x * Real.sqrt (vP : ℝ))] =
      (truncatedStdNormalLaw x).map (fun z => Real.sqrt (vP : ℝ) * z) := by
  let σ : ℝ := Real.sqrt (vP : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hvP)
  have hm : Measurable (fun z : ℝ => σ * z) := by fun_prop
  have hmap : (gaussianReal 0 1).map (fun z => σ * z) = gaussianReal 0 vP :=
    scaled_gaussian_map vP
  have hpre : (fun z => σ * z) ⁻¹' Ioi (x * σ) = Ioi x := by
    ext z
    simp only [mem_preimage, mem_Ioi]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  ext s hs
  rw [Measure.map_apply hm hs,
    truncatedStdNormalLaw, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply hs, Measure.restrict_apply (hm hs),
    ← hmap, Measure.map_apply hm measurableSet_Ioi,
    Measure.map_apply hm (hs.inter measurableSet_Ioi),
    preimage_inter, hpre]

/-- Source: bulmer1971, eq. (1)–(3), (17)–(20), pp. 201–207. -/
theorem breeding_value_truncation_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E : Ω → ℝ} {vA vE : ℝ≥0}
    (hP : 0 < vA + vE) (hA : HasLaw A (gaussianReal 0 vA) μ)
    (hE : HasLaw E (gaussianReal 0 vE) μ) (hAE : A ⟂ᵢ[μ] E) (x : ℝ) :
    let P := A + E
    let VP : ℝ := (vA : ℝ) + (vE : ℝ)
    let h2 : ℝ := (vA : ℝ) / VP
    Var[A; μ[|P ⁻¹' Ioi (x * Real.sqrt VP)]] - (vA : ℝ) =
      -truncationK x * h2 * (vA : ℝ) := by
  dsimp
  let P := A + E
  let VP : ℝ := (vA : ℝ) + (vE : ℝ)
  let h2 : ℝ := (vA : ℝ) / VP
  let U := A - h2 • P
  have hVP_pos : 0 < VP := by exact_mod_cast hP
  have hσ_pos : 0 < Real.sqrt VP := Real.sqrt_pos.mpr hVP_pos
  have ⟨hP_law, hUP, hu, hvarU⟩ := gaussian_orthogonal_decomposition hP hA hE hAE
  have hU_meas : AEMeasurable U μ := hu.aemeasurable
  have hPS_pos : (gaussianReal 0 (vA + vE)) (Ioi (x * Real.sqrt VP)) ≠ 0 := by
    have h1 : (gaussianReal 0 (vA + vE)) (Ioi (x * Real.sqrt VP)) =
        (gaussianReal 0 1) (Ioi x) := by
      have hm : Measurable (fun z : ℝ => Real.sqrt VP * z) := by fun_prop
      have hmap : (gaussianReal 0 1).map (fun z => Real.sqrt VP * z) =
          gaussianReal 0 (vA + vE) := by
        simpa only [NNReal.coe_add, VP] using scaled_gaussian_map (vA + vE)
      rw [← hmap, Measure.map_apply hm measurableSet_Ioi]
      congr 1
      ext z
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> nlinarith
    rw [h1]
    intro h0
    have hp := normal_tail_prob_pos x
    simp only [Measure.real, h0, ENNReal.toReal_zero] at hp
    exact lt_irrefl 0 hp
  have hPS_ne : μ (P ⁻¹' Ioi (x * Real.sqrt VP)) ≠ 0 := by
    rwa [← Measure.map_apply_of_aemeasurable hP_law.aemeasurable measurableSet_Ioi, hP_law.map_eq]
  have := cond_isProbabilityMeasure hPS_ne
  have := cond_isProbabilityMeasure hPS_pos
  have := truncatedStdNormalLaw_probability x
  have := (Measure.isProbabilityMeasure_map_iff hU_meas).mpr inferInstance
  have hmap_pair : (μ[|P ⁻¹' Ioi (x * Real.sqrt VP)]).map (fun ω => (U ω, P ω)) =
      (μ.map U).prod ((gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)]) := by
    rw [← hP_law.map_eq]
    exact map_pair_cond_snd hU_meas hP_law.aemeasurable hUP measurableSet_Ioi hPS_ne
  have hrec : A = (fun p : ℝ × ℝ => p.1 + h2 * p.2) ∘ (fun ω => (U ω, P ω)) := by
    ext ω
    simp only [Function.comp_apply, U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpair_cond : AEMeasurable (fun ω => (U ω, P ω)) (μ[|P ⁻¹' Ioi (x * Real.sqrt VP)]) :=
    (hU_meas.prodMk hP_law.aemeasurable).mono_ac cond_absolutelyContinuous
  have hvarA : Var[A; μ[|P ⁻¹' Ioi (x * Real.sqrt VP)]] =
      Var[fun p : ℝ × ℝ => p.1 + h2 * p.2;
        (μ.map U).prod ((gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)])] := by
    rw [hrec, ← variance_map (by fun_prop) hpair_cond, hmap_pair]
  have hU_mem : MemLp (id : ℝ → ℝ) 2 (μ.map U) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hU_meas).mpr hu
  have hP_cond_eq : (gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)] =
      (truncatedStdNormalLaw x).map (fun z => Real.sqrt VP * z) := by
    simpa only [NNReal.coe_add, VP] using scaled_gaussian_cond_Ioi (vA + vE) hP x
  have hP_cond_mem : MemLp (id : ℝ → ℝ) 2
      ((gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)]) := by
    rw [hP_cond_eq]
    refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr ?_
    exact (truncatedStdNormalLaw_memLp_id x).const_mul (Real.sqrt VP)
  have hvar_prod := variance_prod_linear_comb (μ.map U)
    ((gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)]) hU_mem hP_cond_mem h2
  have hvarP_cond : Var[id; (gaussianReal 0 (vA + vE))[|Ioi (x * Real.sqrt VP)]] =
      (1 - truncationK x) * VP := by
    rw [hP_cond_eq, variance_map aemeasurable_id (by fun_prop)]
    change Var[Real.sqrt VP • (id : ℝ → ℝ); truncatedStdNormalLaw x] = (1 - truncationK x) * VP
    rw [variance_smul, Real.sq_sqrt hVP_pos.le, ← truncatedStdNormalVar, truncated_normal_variance]
    ring
  rw [hvarA, hvar_prod, variance_id_map hU_meas, hvarU, hvarP_cond]
  dsimp [h2, VP]
  field_simp [ne_of_gt hVP_pos]
  ring

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
theorem breeding_value_stabilizing_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E : Ω → ℝ} {vA vE ωSq : ℝ≥0}
    (hP : 0 < vA + vE) (hω : 0 < ωSq)
    (hA : HasLaw A (gaussianReal 0 vA) μ)
    (hE : HasLaw E (gaussianReal 0 vE) μ) (hAE : A ⟂ᵢ[μ] E) :
    let P := A + E
    let VP : ℝ := (vA : ℝ) + (vE : ℝ)
    let h2 : ℝ := (vA : ℝ) / VP
    let μStab : Measure Ω :=
      (Dynamics.TraitBalance.selectionMass (vA + vE) ωSq)⁻¹ •
        μ.withDensity (fun ω => Dynamics.TraitBalance.stabilizingFitness ωSq (P ω))
    Var[A; μStab] - (vA : ℝ) =
      -stabilizingK VP (ωSq : ℝ) * h2 * (vA : ℝ) := by
  dsimp
  let P := A + E
  let VP : ℝ := (vA : ℝ) + (vE : ℝ)
  let h2 : ℝ := (vA : ℝ) / VP
  let U := A - h2 • P
  let c := (Dynamics.TraitBalance.selectionMass (vA + vE) ωSq)⁻¹
  let w := Dynamics.TraitBalance.stabilizingFitness ωSq
  let μStab : Measure Ω := c • μ.withDensity (fun ω => w (P ω))
  have hVP_pos : 0 < VP := by exact_mod_cast hP
  have ⟨hP_law, hUP, hu, hvarU⟩ := gaussian_orthogonal_decomposition hP hA hE hAE
  have hU_meas : AEMeasurable U μ := hu.aemeasurable
  have hw_meas : Measurable w := by
    unfold w Dynamics.TraitBalance.stabilizingFitness
    fun_prop
  have hsel_eq : c • (μ.map P).withDensity w =
      Dynamics.TraitBalance.selectedTraitLaw (vA + vE) ωSq := by
    rw [hP_law.map_eq]
    rfl
  have hsel_prob : IsProbabilityMeasure (c • (μ.map P).withDensity w) := by
    rw [hsel_eq]
    exact Dynamics.TraitBalance.selected_trait_probability (vA + vE) ωSq hP hω
  have hsel_gauss : c • (μ.map P).withDensity w =
      gaussianReal 0 (Dynamics.TraitBalance.selectedVariance (vA + vE) ωSq) := by
    rw [hsel_eq]
    exact Dynamics.TraitBalance.selected_trait_gaussian (vA + vE) ωSq hP hω
  have hmap_pair : μStab.map (fun ω => (U ω, P ω)) =
      (μ.map U).prod (c • (μ.map P).withDensity w) :=
    map_pair_withDensity_snd hU_meas hP_law.aemeasurable hUP hw_meas c hsel_prob
  have hac : μStab ≪ μ := (withDensity_absolutelyContinuous _ _).smul_left c
  have hpair_stab : AEMeasurable (fun ω => (U ω, P ω)) μStab :=
    (hU_meas.prodMk hP_law.aemeasurable).mono_ac hac
  have hrec : A = (fun p : ℝ × ℝ => p.1 + h2 * p.2) ∘ (fun ω => (U ω, P ω)) := by
    ext ω
    simp only [Function.comp_apply, U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := (Measure.isProbabilityMeasure_map_iff hU_meas).mpr inferInstance
  have hvarA : Var[A; μStab] =
      Var[fun p : ℝ × ℝ => p.1 + h2 * p.2;
        (μ.map U).prod (c • (μ.map P).withDensity w)] := by
    rw [hrec, ← variance_map (by fun_prop) hpair_stab, hmap_pair]
  have hU_mem : MemLp (id : ℝ → ℝ) 2 (μ.map U) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hU_meas).mpr hu
  have hP_sel_mem : MemLp (id : ℝ → ℝ) 2 (c • (μ.map P).withDensity w) := by
    rw [hsel_gauss]
    exact memLp_id_gaussianReal 2
  have hvar_prod := variance_prod_linear_comb (μ.map U)
    (c • (μ.map P).withDensity w) hU_mem hP_sel_mem h2
  have hvarP_sel : Var[id; c • (μ.map P).withDensity w] =
      (1 - stabilizingK VP (ωSq : ℝ)) * VP := by
    rw [hsel_gauss, variance_id_gaussianReal]
    simpa only [NNReal.coe_add, VP] using stabilizing_selected_variance_eq (vA + vE) ωSq hP hω
  change Var[A; μStab] - (vA : ℝ) = -stabilizingK VP (ωSq : ℝ) * h2 * (vA : ℝ)
  rw [hvarA, hvar_prod, variance_id_map hU_meas, hvarU, hvarP_sel]
  dsimp [h2, VP]
  field_simp [ne_of_gt hVP_pos]
  ring

/-- Source: bulmer1971, eq. (17)–(18), p. 206; bulmer1974, eq. (11), p. 285. -/
def bulmerStep (Vg VE k r d : ℝ) : ℝ :=
  (1 - r) * d - (k / 2) * (Vg + d) ^ 2 / (Vg + d + VE)

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
def bulmerEquilibriumVA (Vg VE k r : ℝ) : ℝ :=
  (r * (Vg - VE) + Real.sqrt (r ^ 2 * (Vg + VE) ^ 2 + 2 * r * k * Vg * VE)) / (2 * r + k)

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
def bulmerEquilibriumD (Vg VE k r : ℝ) : ℝ :=
  bulmerEquilibriumVA Vg VE k r - Vg

/-- Source: bulmer1971, eq. (17)–(18), p. 206. -/
theorem free_assortment_bulmer_step (Vg VE k d : ℝ) :
    (Vg + d - k * (Vg + d) ^ 2 / (Vg + d + VE)) / 2 + Vg / 2 =
      Vg + bulmerStep Vg VE k (1 / 2) d := by
  unfold bulmerStep
  ring

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_strict_reduction {Vg VE k r : ℝ}
    (hVg : 0 < Vg) (hVE : 0 ≤ VE) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2)) :
    bulmerEquilibriumD Vg VE k r < 0 ∧
      Vg + bulmerEquilibriumD Vg VE k r = bulmerEquilibriumVA Vg VE k r ∧
      0 < bulmerEquilibriumVA Vg VE k r ∧
      bulmerEquilibriumVA Vg VE k r < Vg := by
  have hk0 : 0 < k := hk.1
  have hr0 : 0 < r := hr.1
  have hden : 0 < 2 * r + k := by linarith
  let D : ℝ := r ^ 2 * (Vg + VE) ^ 2 + 2 * r * k * Vg * VE
  have hD_ge : (r * (Vg + VE)) ^ 2 ≤ D := by
    dsimp [D]
    have hterm : 0 ≤ 2 * r * k * Vg * VE := by positivity
    nlinarith
  have hsqrt_ge : r * (Vg + VE) ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hD_ge
  have hD_nonneg : 0 ≤ D := le_trans (sq_nonneg _) hD_ge
  have hVA_pos : 0 < bulmerEquilibriumVA Vg VE k r := by
    unfold bulmerEquilibriumVA
    apply div_pos _ hden
    nlinarith
  have hVA_lt : bulmerEquilibriumVA Vg VE k r < Vg := by
    unfold bulmerEquilibriumVA
    rw [div_lt_iff₀ hden]
    have h1 : Real.sqrt D < (r + k) * Vg + r * VE := by
      have hrhs : 0 ≤ (r + k) * Vg + r * VE := by positivity
      rw [Real.sqrt_lt' (by positivity)]
      dsimp [D]
      have hkk : 0 < k ^ 2 * Vg ^ 2 := by positivity
      have hkr : 0 < 2 * r * k * Vg ^ 2 := by positivity
      nlinarith
    linarith
  have hD_neg : bulmerEquilibriumD Vg VE k r < 0 := by
    unfold bulmerEquilibriumD
    linarith
  have hsum : Vg + bulmerEquilibriumD Vg VE k r = bulmerEquilibriumVA Vg VE k r := by
    unfold bulmerEquilibriumD
    ring
  exact ⟨hD_neg, hsum, hVA_pos, hVA_lt⟩

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_iff {Vg VE k r d : ℝ}
    (hVg : 0 < Vg) (hVE : 0 ≤ VE) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2))
    (hd : -Vg < d) :
    bulmerStep Vg VE k r d = d ↔ d = bulmerEquilibriumD Vg VE k r := by
  have hk0 : 0 < k := hk.1
  have hr0 : 0 < r := hr.1
  have hden : 0 < 2 * r + k := by linarith
  have hV_pos : 0 < Vg + d := by linarith
  have hVP_pos : 0 < Vg + d + VE := by linarith
  let D : ℝ := r ^ 2 * (Vg + VE) ^ 2 + 2 * r * k * Vg * VE
  have hD_ge : (r * (Vg + VE)) ^ 2 ≤ D := by
    dsimp [D]
    have : 0 ≤ 2 * r * k * Vg * VE := by positivity
    nlinarith
  have hD_nonneg : 0 ≤ D := le_trans (sq_nonneg _) hD_ge
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hsqrt_ge : r * (Vg + VE) ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hD_ge
  have hquad : bulmerStep Vg VE k r d = d ↔
      (2 * r + k) * (Vg + d) ^ 2 + 2 * r * (VE - Vg) * (Vg + d) - 2 * r * Vg * VE = 0 := by
    unfold bulmerStep
    constructor
    · intro h
      have h1 : r * d + (k / 2) * (Vg + d) ^ 2 / (Vg + d + VE) = 0 := by linarith
      field_simp [ne_of_gt hVP_pos] at h1
      nlinarith
    · intro h
      have h1 : (1 - r) * d - d = (k / 2) * (Vg + d) ^ 2 / (Vg + d + VE) := by
        field_simp [ne_of_gt hVP_pos]
        nlinarith
      linarith
  rw [hquad]
  have hfactor :
      ((2 * r + k) * (Vg + d) - r * (Vg - VE)) ^ 2 - D =
        (2 * r + k) *
          ((2 * r + k) * (Vg + d) ^ 2 + 2 * r * (VE - Vg) * (Vg + d) - 2 * r * Vg * VE) := by
    dsimp [D]
    ring
  constructor
  · intro h
    have hsq_eq : ((2 * r + k) * (Vg + d) - r * (Vg - VE)) ^ 2 = Real.sqrt D ^ 2 := by
      rw [h, mul_zero] at hfactor
      rw [hsq]
      linarith [hfactor]
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    rcases hcases with hpos | hneg
    · unfold bulmerEquilibriumD bulmerEquilibriumVA
      have hsol : Vg + d = (r * (Vg - VE) + Real.sqrt D) / (2 * r + k) := by
        rw [eq_div_iff (ne_of_gt hden)]
        linarith
      linarith
    · exfalso
      have hle : (2 * r + k) * (Vg + d) ≤ 0 := by
        nlinarith [hsqrt_ge, hr0, hVE]
      have hgt : 0 < (2 * r + k) * (Vg + d) := mul_pos hden hV_pos
      linarith
  · intro h
    have hVg_d : Vg + d = bulmerEquilibriumVA Vg VE k r := by
      rw [h, bulmerEquilibriumD]
      ring
    have hlin : (2 * r + k) * (Vg + d) - r * (Vg - VE) = Real.sqrt D := by
      rw [hVg_d, bulmerEquilibriumVA, mul_div_cancel₀ _ (ne_of_gt hden)]
      ring
    have hprod : (2 * r + k) *
        ((2 * r + k) * (Vg + d) ^ 2 + 2 * r * (VE - Vg) * (Vg + d) - 2 * r * Vg * VE) = 0 := by
      rw [← hfactor, hlin, hsq, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hden)

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_unique {Vg VE k r : ℝ}
    (hVg : 0 < Vg) (hVE : 0 ≤ VE) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2)) :
    ∃! d, -Vg < d ∧ bulmerStep Vg VE k r d = d := by
  have ⟨_, hsum, hVA_pos, _⟩ := bulmer_equilibrium_strict_reduction hVg hVE hk hr
  have hd_gt : -Vg < bulmerEquilibriumD Vg VE k r := by linarith
  refine ⟨bulmerEquilibriumD Vg VE k r,
    ⟨hd_gt, (bulmer_equilibrium_iff hVg hVE hk hr hd_gt).mpr rfl⟩, ?_⟩
  intro d ⟨hd, hfix⟩
  exact (bulmer_equilibrium_iff hVg hVE hk hr hd).mp hfix

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_zero_env {Vg k r : ℝ}
    (hVg : 0 < Vg) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2)) :
    bulmerEquilibriumVA Vg 0 k r = 2 * r / (2 * r + k) * Vg := by
  have hr0 : 0 < r := hr.1
  have hk0 : 0 < k := hk.1
  have hden : 0 < 2 * r + k := by linarith
  unfold bulmerEquilibriumVA
  have hrad : r ^ 2 * (Vg + 0) ^ 2 + 2 * r * k * Vg * 0 = (r * Vg) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by positivity : 0 ≤ r * Vg)]
  field_simp [ne_of_gt hden]
  ring

/-- Source: bulmer1971, eq. (21), p. 207. -/
theorem bulmer_equilibrium_free_assortment_zero_env {Vg k : ℝ}
    (hVg : 0 < Vg) (hk : k ∈ Ioo 0 1) :
    bulmerEquilibriumD Vg 0 k (1 / 2) = -(k / (1 + k)) * Vg := by
  have hk0 : 0 < k := hk.1
  have hr : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩
  unfold bulmerEquilibriumD
  rw [bulmer_equilibrium_zero_env hVg hk hr]
  field_simp [ne_of_gt (by linarith : 0 < 1 + k)]
  ring

/-- Source: bulmer1971, eq. (17), p. 206; bulmer1974, eq. (11), p. 285. -/
theorem bulmer_rebound_closed_form (Vg VE r d0 : ℝ) (t : ℕ) :
    (bulmerStep Vg VE 0 r)^[t] d0 = (1 - r) ^ t * d0 := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, bulmerStep]
    ring

/-- Source: bulmer1971, eq. (17), p. 206; bulmer1974, eq. (11), p. 285. -/
theorem bulmer_rebound_tendsto {Vg VE r d0 : ℝ}
    (hr : r ∈ Ioc 0 (1 / 2)) (hd0 : d0 < 0) :
    Tendsto (fun t : ℕ => (bulmerStep Vg VE 0 r)^[t] d0) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => Vg + (bulmerStep Vg VE 0 r)^[t] d0) atTop (𝓝 Vg) ∧
      StrictMono (fun t : ℕ => Vg + (bulmerStep Vg VE 0 r)^[t] d0) := by
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  have h1r_lt : 1 - r < 1 := by linarith [hr.1]
  have hpow : Tendsto (fun t : ℕ => (1 - r) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1r_pos.le h1r_lt
  have hd_lim : Tendsto (fun t : ℕ => (bulmerStep Vg VE 0 r)^[t] d0) atTop (𝓝 0) := by
    have h := hpow.mul_const d0
    simp only [zero_mul] at h
    exact h.congr fun t => (bulmer_rebound_closed_form Vg VE r d0 t).symm
  have hVA_lim : Tendsto (fun t : ℕ => Vg + (bulmerStep Vg VE 0 r)^[t] d0) atTop (𝓝 Vg) := by
    simpa only [add_zero] using hd_lim.const_add Vg
  have hmono : StrictMono (fun t : ℕ => Vg + (bulmerStep Vg VE 0 r)^[t] d0) := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    rw [bulmer_rebound_closed_form, bulmer_rebound_closed_form, pow_succ]
    have hpt : 0 < (1 - r) ^ t := pow_pos h1r_pos t
    have hlt : (1 - r) ^ t * (1 - r) < (1 - r) ^ t := by nlinarith
    nlinarith
  exact ⟨hd_lim, hVA_lim, hmono⟩

/-- Source: bulmer1971, eq. (17), p. 206. -/
theorem bulmer_rebound_half_tendsto {Vg VE d0 : ℝ} (hd0 : d0 < 0) :
    (∀ t : ℕ, (bulmerStep Vg VE 0 (1 / 2))^[t] d0 = d0 / 2 ^ t) ∧
      Tendsto (fun t : ℕ => (bulmerStep Vg VE 0 (1 / 2))^[t] d0) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => Vg + (bulmerStep Vg VE 0 (1 / 2))^[t] d0) atTop (𝓝 Vg) ∧
      StrictMono (fun t : ℕ => Vg + (bulmerStep Vg VE 0 (1 / 2))^[t] d0) := by
  have hr : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩
  have ⟨h1, h2, h3⟩ := bulmer_rebound_tendsto (Vg := Vg) (VE := VE) hr hd0
  refine ⟨fun t => ?_, h1, h2, h3⟩
  rw [bulmer_rebound_closed_form]
  have hhalf : (1 - (1 / 2 : ℝ)) ^ t = (2 ^ t : ℝ)⁻¹ := by
    rw [← inv_pow]
    congr 1
    norm_num
  rw [hhalf, div_eq_mul_inv, mul_comm]

end Rhone.Statistics.BulmerEffect
