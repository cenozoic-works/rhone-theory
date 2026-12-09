/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SpatialPairDesign.Laplace
public import Rhone.Coalescent.IslandPairLumping
public import Mathlib.Probability.Moments.Variance

/-!
# First and second moments of the symmetric island pair time

Source: Hobolth, Siri-Jégousse and Bladt (2019), Section 2.2. -/

@[expose] public section

open scoped Matrix Topology
open Set Filter MeasureTheory
open Rhone.MarkovChain.Identifiability
open Rhone.Statistics.Identifiability

namespace Rhone.Statistics.SpatialPairDesign

theorem pairGenerator_eq_island_projection (k : ℕ) (c q : ℝ) (i j : Fin 2) :
    pairGenerator k c q i j =
      Rhone.Coalescent.IslandPair.projectedGenerator (k+2) (((k : ℝ)+1)*q) c
        (some (decide (i = 0))) (some (decide (j = 0))) := by
  have hn : k+2-1 = k+1 := by omega
  have hp : ((k : ℝ)+1) ≠ 0 := by positivity
  have hDest : Rhone.Coalescent.IslandPair.destinationRate (k+2) (((k : ℝ)+1)*q) = q := by
    unfold Rhone.Coalescent.IslandPair.destinationRate
    rw [hn, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ q hp
  fin_cases i <;> fin_cases j <;>
    simp [pairGenerator, totalMigration, Rhone.Coalescent.IslandPair.projectedGenerator,
      hDest]
  ring

noncomputable def secondPotential (k : ℕ) (c q : ℝ) : Fin 2 → ℝ :=
  let d : ℝ := k + 2
  let same := 2*d^2/c^2 + ((k : ℝ)+1)/(c*q)
  ![same, same + (d/c + 1/(2*q))/q]

theorem secondPotential_equation (k : ℕ) {c q : ℝ} (hc : c ≠ 0) (hq : q ≠ 0) :
    pairGenerator k c q *ᵥ secondPotential k c q = -(2 : ℝ) • pairMeanPotential k c q := by
  ext i
  fin_cases i <;>
    simp [pairGenerator, totalMigration, secondPotential, pairMeanPotential,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> field_simp [hc, hq] <;> ring

theorem twice_integrated_mean_reward (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (i : Fin 2) :
    (∫ t in Ioi 0, flowOutput (pairGenerator k c q) i ((2 : ℝ) • pairMeanPotential k c q) 0 t) =
      secondPotential k c q i := by
  apply reward_integral_eq_potential _ (pairGenerator_metzler k hq.le)
    i (secondPotential k c q) ((2 : ℝ) • pairMeanPotential k c q)
  · simpa only [neg_smul, neg_neg] using secondPotential_equation k hc.ne' hq.ne'
  · intro j
    fin_cases j <;> simp [pairMeanPotential] <;> positivity
  · exact pair_survival_tendsto_zero k hc hq i

private theorem pair_weighted_flow_decay (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (i : Fin 2) (v : Fin 2 → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ j, v j ≤ pairLyapunov k c q j) (n : ℕ) :
    Tendsto (fun t => t ^ n * flowOutput (pairGenerator k c q) i v 0 t) atTop (𝓝 0) := by
  let Q := pairGenerator k c q
  let w := pairLyapunov k c q
  have hQ : IsMetzler Q := pairGenerator_metzler k hq.le
  have hw : ∀ j, 1 ≤ w j := pairLyapunov_ge_one k hc hq
  let M : ℝ := w 0 + w 1
  have hM : 0 < M := by dsimp [M]; linarith [hw 0, hw 1]
  have hjM (j : Fin 2) : w j ≤ M := by
    fin_cases j <;> dsimp [M] <;> linarith [hw 0, hw 1]
  let e := 1 / M
  have he : 0 < e := div_pos one_pos hM
  have hd (j : Fin 2) : (Q *ᵥ w) j ≤ -e * w j := by
    have hb : e * w j ≤ 1 := by
      dsimp [e]
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hM).2 (by simpa using hjM j)
    calc
      (Q *ᵥ w) j ≤ -1 := by
        change (pairGenerator k c q *ᵥ pairLyapunov k c q) j ≤ _
        rw [pairLyapunov_drift k hc.ne' hq.ne']
        fin_cases j
        · change -c-1 ≤ -(1 : ℝ)
          linarith
        · exact le_rfl
      _ ≤ -e * w j := by linarith
  have hdec {t : ℝ} (ht : 0 ≤ t) :
      flowOutput Q i w 0 t ≤ w i * Real.exp (-e * t) := by
    have h := exponential_decay_bound (flowOutput Q i w 0)
      (flowOutput Q i (Q *ᵥ w) 0) e (flowOutput_hasDerivAt_right Q i w)
      (fun t ht => by
        have hp := flowOutput_mono Q hQ i hd ht
        rwa [flowOutput_scale] at hp) ht
    simpa using h
  have hbound : Tendsto (fun t : ℝ => t ^ n * (w i * Real.exp (-e*t))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop he)).const_mul (w i / e ^ n)
    convert h using 1
    · ext t
      simp [Function.comp_apply, mul_pow, neg_mul]
      field_simp [he.ne']
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hv' : 0 ≤ flowOutput Q i v 0 t := by
      simp only [flowOutput, pow_zero, Matrix.one_mul]
      exact matrix_mulVec_nonneg _ _ (exp_generator_nonneg Q hQ ht) hv0 i
    exact mul_nonneg (pow_nonneg ht _) hv'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left ((flowOutput_mono Q hQ i hv ht).trans (hdec ht))
      (pow_nonneg ht _)

private theorem pairMeanFlow_derivative (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (flowOutput (pairGenerator k c q) i (pairMeanPotential k c q) 0)
      (-flowOutput (pairGenerator k c q) i (fun _ => 1) 0 t) t := by
  have h := flowOutput_hasDerivAt_right (pairGenerator k c q) i (pairMeanPotential k c q) t
  rw [pairMeanPotential_equation k hc.ne' hq.ne'] at h
  convert h using 1
  simp [flowOutput, Matrix.mulVec_neg]
  rfl

theorem pairLaw_integral (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    (∫ t, t ∂pairLaw k c q i) = pairMeanPotential k c q i := by
  let Q := pairGenerator k c q
  let S := flowOutput Q i (fun _ => 1) 0
  let F := flowOutput Q i (pairMeanPotential k c q) 0
  let density := flowOutput Q i (exitRate Q) 0
  let anti := fun t : ℝ => -(t * S t) - F t
  have hd (t : ℝ) : HasDerivAt anti (t * density t) t := by
    have hS : HasDerivAt S (-density t) t := survival_hasDerivAt_exit Q i t
    have hF : HasDerivAt F (-S t) t := pairMeanFlow_derivative k hc hq i t
    convert (((hasDerivAt_id t).mul hS).neg).sub hF using 1
    · funext x
      simp [anti, S, F, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
    · simp
  have hS : Tendsto (fun t => t * S t) atTop (𝓝 0) := by
    simpa [S] using pair_weighted_flow_decay k hc hq i _ (fun _ => zero_le_one)
      (pairLyapunov_ge_one k hc hq) 1
  have hF : Tendsto F atTop (𝓝 0) :=
    flowOutput_tendsto_zero Q (pairGenerator_metzler k hq.le) i _
      (pair_survival_tendsto_zero k hc hq i)
  have htail : Tendsto anti atTop (𝓝 0) := by simpa [anti] using hS.neg.sub hF
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) (fun t ht =>
    mul_nonneg ht.le (firstExit_density_nonneg Q (pairGenerator_metzler k hq.le)
      (pair_rows_nonpos k hc.le) i ht.le)) htail
  have hi' : (∫ t in Ioi 0, t * density t) = pairMeanPotential k c q i := by
    simpa [anti, F] using hi
  unfold pairLaw firstExitLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (flowOutput_continuous Q i (exitRate Q) 0).measurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← hi']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hn := firstExit_density_nonneg Q (pairGenerator_metzler k hq.le)
    (pair_rows_nonpos k hc.le) i ht.le
  simp [density, ENNReal.toReal_ofReal hn, mul_comm]

theorem pairLaw_integral_sq (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    (∫ t, t^2 ∂pairLaw k c q i) =
      secondPotential k c q i := by
  let Q := pairGenerator k c q
  let S := flowOutput Q i (fun _ => 1) 0
  let F := flowOutput Q i (pairMeanPotential k c q) 0
  let G := flowOutput Q i (secondPotential k c q) 0
  let density := flowOutput Q i (exitRate Q) 0
  have hdS (t : ℝ) : HasDerivAt S (-density t) t := survival_hasDerivAt_exit Q i t
  have hdF (t : ℝ) : HasDerivAt F (-S t) t := pairMeanFlow_derivative k hc hq i t
  have hdG (t : ℝ) : HasDerivAt G (-(2*F t)) t := by
    have h := (reward_potential_derivative Q i (secondPotential k c q)
      ((2 : ℝ) • pairMeanPotential k c q)
      (by simpa only [neg_smul, neg_neg] using secondPotential_equation k hc.ne' hq.ne') t).neg
    change HasDerivAt _ (-flowOutput Q i (fun j => 2 * pairMeanPotential k c q j) 0 t) t at h
    rw [flowOutput_scale] at h
    simpa [G, F, Pi.neg_def] using h
  let antiderivative := fun t : ℝ => -(t^2 * S t) - (2*t)*F t - G t
  have hd (t : ℝ) : HasDerivAt antiderivative (t^2 * density t) t := by
    have hS := (((hasDerivAt_id t).pow 2).mul (hdS t)).neg
    have hF := (((hasDerivAt_id t).const_mul 2).mul (hdF t))
    convert (hS.sub hF).sub (hdG t) using 1
    · funext x
      simp [antiderivative, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp
  have hS : Tendsto (fun t => t^2 * S t) atTop (𝓝 0) :=
    pair_weighted_flow_decay k hc hq i _ (fun _ => zero_le_one) (pairLyapunov_ge_one k hc hq) 2
  have hF : Tendsto (fun t => t * F t) atTop (𝓝 0) := by
    have h0 : ∀ j, 0 ≤ pairMeanPotential k c q j := by
      intro j
      fin_cases j <;> simp [pairMeanPotential] <;> positivity
    have hle : ∀ j, pairMeanPotential k c q j ≤ pairLyapunov k c q j := by
      intro j
      fin_cases j <;> simp [pairMeanPotential, pairLyapunov]
    simpa [F] using pair_weighted_flow_decay k hc hq i _ h0 hle 1
  have hG : Tendsto G atTop (𝓝 0) :=
    flowOutput_tendsto_zero Q (pairGenerator_metzler k hq.le) i _
      (pair_survival_tendsto_zero k hc hq i)
  have htail : Tendsto antiderivative atTop (𝓝 0) := by
    simpa [antiderivative, mul_assoc] using (hS.neg.sub (hF.const_mul (2 : ℝ))).sub hG
  have hpos {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ t^2*density t :=
    mul_nonneg (sq_nonneg _) (firstExit_density_nonneg Q
      (pairGenerator_metzler k hq.le)
      (pair_rows_nonpos k hc.le) i ht.le)
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) (fun t ht => hpos ht) htail
  have hi' : (∫ t in Ioi 0, t^2 * density t) = secondPotential k c q i := by
    simpa [antiderivative, G] using hi
  unfold pairLaw firstExitLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (flowOutput_continuous Q i (exitRate Q) 0).measurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← hi']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hn := firstExit_density_nonneg Q (pairGenerator_metzler k hq.le)
    (pair_rows_nonpos k hc.le) i ht.le
  simp [density, ENNReal.toReal_ofReal hn, mul_comm]

theorem centered_same (k : ℕ) {c q : ℝ} (hc : c ≠ 0) (hq : q ≠ 0) :
    secondPotential k c q 0 - (pairMeanPotential k c q 0)^2 =
      ((k : ℝ)+2)^2/c^2 + ((k : ℝ)+1)/(c*q) := by
  simp [secondPotential, pairMeanPotential]
  field_simp [hc, hq]
  ring

theorem centered_different (k : ℕ) {c q : ℝ} (hc : c ≠ 0) (hq : q ≠ 0) :
    secondPotential k c q 1 - (pairMeanPotential k c q 1)^2 =
      ((k : ℝ)+2)^2/c^2 + ((k : ℝ)+1)/(c*q) + 1/(4*q^2) := by
  simp [secondPotential, pairMeanPotential]
  field_simp [hc, hq]
  ring

theorem pairLaw_variance_eq_centered (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    ProbabilityTheory.variance (fun t : ℝ => t)
      (pairLaw k c q i) =
      secondPotential k c q i - (pairMeanPotential k c q i)^2 := by
  let μ := pairLaw k c q i
  let _ : IsProbabilityMeasure μ := pair_law_probability k hc hq i
  have he := pairLaw_integral_sq k hc hq i
  have hp : 0 < secondPotential k c q i := by
    fin_cases i <;> simp [secondPotential] <;> positivity
  have hLp : MemLp (fun t : ℝ => t) 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (Integrable.of_integral_ne_zero (he.trans_ne hp.ne'))
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change (∫ t, t^2 ∂μ) - (∫ t, t ∂μ)^2 = _
  rw [he, pairLaw_integral k hc hq i]

theorem pairLaw_variance_same (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ProbabilityTheory.variance (fun t : ℝ => t)
      (pairLaw k c q 0) =
      ((k : ℝ)+2)^2/c^2 + ((k : ℝ)+1)/(c*q) := by
  rw [pairLaw_variance_eq_centered k hc hq, centered_same k hc.ne' hq.ne']

theorem pairLaw_variance_different (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ProbabilityTheory.variance (fun t : ℝ => t)
      (pairLaw k c q 1) =
      ((k : ℝ)+2)^2/c^2 + ((k : ℝ)+1)/(c*q) + 1/(4*q^2) := by
  rw [pairLaw_variance_eq_centered k hc hq, centered_different k hc.ne' hq.ne']

end Rhone.Statistics.SpatialPairDesign
