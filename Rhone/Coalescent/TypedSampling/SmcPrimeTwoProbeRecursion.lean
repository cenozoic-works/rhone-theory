/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.SmcPrimeTwoLocusMutation
public import Rhone.Coalescent.TwoLocus.PairLaplace

/-! # ARG calibration of the two-probe mutation channel for a typed pair -/

@[expose] public section

namespace Rhone.Coalescent.SmcPrime

open IntervalProcess MeasureTheory Analysis.ExpNegMoment TwoLocusGenealogy
open Rhone.LinearAlgebra.Recursion Rhone.MarkovChain.ClosedForms Rhone.Probability
open Rhone.Probability.Denominator Finset SmcBound
open scoped ENNReal

noncomputable def twoProbeConfiguration {KA KB : ℕ} (w : TwoProbeTypes KA KB) : Config KA KB :=
  cSample ![w.1.1, w.1.2] ![w.2.1, w.2.2]

private theorem twoProbeConfiguration_c {KA KB : ℕ} (w : TwoProbeTypes KA KB)
    (i : Fin KA) (j : Fin KB) :
    (twoProbeConfiguration w).c i j =
      (if i = w.1.1 then if j = w.2.1 then 1 else 0 else 0) +
      (if i = w.1.2 then if j = w.2.2 then 1 else 0 else 0) := by
  change (univ.filter fun k : Fin 2 =>
    (![w.1.1, w.1.2] : Fin 2 → Fin KA) k = i ∧ (![w.2.1, w.2.2] : Fin 2 → Fin KB) k = j).card = _
  rw [card_filter, Fin.sum_univ_two]
  simp [eq_comm, ite_and]

private theorem twoProbeConfiguration_t {KA KB : ℕ} (w : TwoProbeTypes KA KB) :
    (twoProbeConfiguration w).t = 2 := by
  simp only [Config.t, twoProbeConfiguration_c, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

private theorem twoProbeConfiguration_mA {KA KB : ℕ} (w : TwoProbeTypes KA KB) :
    (twoProbeConfiguration w).mA = incf (incf (fun _ => 0) w.1.1) w.1.2 := by
  funext i
  simp only [Config.mA, Config.cRow, show (twoProbeConfiguration w).a i = 0 from rfl, zero_add,
    twoProbeConfiguration_c, sum_add_distrib, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true,
    sum_const_zero, incf, Function.update_apply]
  split_ifs <;> simp_all

private theorem twoProbeConfiguration_mB {KA KB : ℕ} (w : TwoProbeTypes KA KB) :
    (twoProbeConfiguration w).mB = incf (incf (fun _ => 0) w.2.1) w.2.2 := by
  funext j
  simp only [Config.mB, Config.cCol, show (twoProbeConfiguration w).b j = 0 from rfl, zero_add,
    twoProbeConfiguration_c, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    incf, Function.update_apply]
  split_ifs <;> simp_all

private theorem pairGval {K : ℕ} (π : Fin K → ℝ) {θ : ℝ} (hθ : 0 < θ) (a b : Fin K) :
    Gval θ π (incf (incf (fun _ => 0) a) b) = -(θ * Uval π a b) / (θ + 1) := by
  by_cases hab : a = b
  · subst b
    exact G_twoSame hθ a
  · exact G_twoDiff hθ hab

private theorem persistence_ofReal_eq_expNeg {θ : ℝ} (hθ : 0 ≤ θ)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    ENNReal.ofReal (pimPairPersistence θ t) = expNeg (ENNReal.ofReal θ * t) := by
  have he : ENNReal.ofReal θ * t = ENNReal.ofReal (θ * t.toReal) := by
    rw [ENNReal.ofReal_mul hθ, ENNReal.ofReal_toReal ht]
  rw [he, expNeg_ofReal (mul_nonneg hθ ENNReal.toReal_nonneg)]
  by_cases hz : θ = 0 <;> simp [pimPairPersistence, hz, ht, neg_mul]

private theorem integral_pair_persistence (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ g, pimPairPersistence a (g x 0 1) * pimPairPersistence b (g y 0 1)
      ∂fullARGGenealogyLaw 2 R =
        (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b (R * ((y.val : ℝ) - (x.val : ℝ))) 2 := by
  set ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.2 (by exact_mod_cast hxy.le))
  have he : 0 < Eblock a b ρ := by unfold Eblock; positivity
  have hk : 0 ≤ kappa a b ρ 2 := by unfold kappa wn; positivity
  let f : Genealogy 2 → ℝ≥0∞ := fun g =>
    expNeg (ENNReal.ofReal a * g x 0 1 + ENNReal.ofReal b * g y 0 1)
  have hev (q : GenomicProbe) : Measurable (fun g : Genealogy 2 => g q 0 1) :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp (measurable_pi_apply q))
  have hf : Measurable f := measurable_expNeg.comp
    (((hev x).const_mul _).add ((hev y).const_mul _))
  have hfin := fullARGGenealogyLaw_ae_finite 2 R hR
  have hcongr : (fun g : Genealogy 2 => pimPairPersistence a (g x 0 1) *
      pimPairPersistence b (g y 0 1)) =ᵐ[fullARGGenealogyLaw 2 R] fun g => (f g).toReal := by
    filter_upwards [hfin] with g hg
    dsimp only [f]
    rw [expNeg_add, ENNReal.toReal_mul, ← persistence_ofReal_eq_expNeg ha _ (hg x 0 1).ne,
      ← persistence_ofReal_eq_expNeg hb _ (hg y 0 1).ne, ENNReal.toReal_ofReal,
      ENNReal.toReal_ofReal]
    all_goals
      first | rfl | unfold pimPairPersistence; split_ifs <;> positivity
  rw [integral_congr_ae hcongr, integral_toReal hf.aemeasurable
    (ae_of_all _ fun g => lt_of_le_of_lt (expNeg_le_one _) ENNReal.one_lt_top)]
  change (∫⁻ g, expNeg (ENNReal.ofReal a * g x 0 1 + ENNReal.ofReal b * g y 0 1)
    ∂fullARGGenealogyLaw 2 R).toReal = _
  rw [fullARG_two_probe_pair_laplace R hR x y hxy ha hb, ENNReal.toReal_ofReal]
  positivity

private theorem centered_pairWeight {K : ℕ} (π : Fin K → ℝ) (a b : Fin K) (r : ℝ) :
    pimPairWeight π r a b = π a * π b + Uval π a b * r := by
  unfold pimPairWeight Uval
  ring

private theorem integrable_persistence (R : ℝ) (x : GenomicProbe) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun g : Genealogy 2 => pimPairPersistence θ (g x 0 1))
      (fullARGGenealogyLaw 2 R) := by
  have hev : Measurable (fun g : Genealogy 2 => g x 0 1) :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp (measurable_pi_apply x))
  have hm : Measurable (pimPairPersistence θ) := by
    unfold pimPairPersistence
    split_ifs with h
    · exact measurable_const
    · exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
        (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul (-θ)))
  refine Integrable.of_bound (hm.comp hev).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
  unfold pimPairPersistence
  split_ifs with h0 htop
  · norm_num
  · norm_num
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ENNReal.toReal_nonneg

private theorem fullARG_twoProbeMutation_singleton {KA KB : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (w : TwoProbeTypes KA KB) :
    ((fullARGGenealogyLaw 2 R).bind (twoProbeMutationKernel x y a b πA πB)).real {w} =
      pimPairWeight πA (1+a)⁻¹ w.1.1 w.1.2 * pimPairWeight πB (1+b)⁻¹ w.2.1 w.2.2 +
      kappa a b (R * ((y.val : ℝ) - (x.val : ℝ))) 2 *
        (Uval πA w.1.1 w.1.2 * Uval πB w.2.1 w.2.2) := by
  let μ := fullARGGenealogyLaw 2 R
  let p : Genealogy 2 → ℝ := fun g => pimPairPersistence a (g x 0 1)
  let q : Genealogy 2 → ℝ := fun g => pimPairPersistence b (g y 0 1)
  have hbound {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0∞) : 0 ≤ pimPairPersistence θ t ∧
      pimPairPersistence θ t ≤ 1 := by
    unfold pimPairPersistence
    split_ifs with h0 ht
    · norm_num
    · norm_num
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ENNReal.toReal_nonneg)⟩
  have hIp : Integrable p μ := integrable_persistence R x ha
  have hIq : Integrable q μ := integrable_persistence R y hb
  have hIpq : Integrable (fun g => p g * q g) μ := by
    apply Integrable.of_bound (hIp.aestronglyMeasurable.mul hIq.aestronglyMeasurable) 1
    refine ae_of_all _ fun g => ?_
    have hpg := hbound ha (g x 0 1)
    have hqg := hbound hb (g y 0 1)
    change ‖pimPairPersistence a (g x 0 1) * pimPairPersistence b (g y 0 1)‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg hpg.1 hqg.1)]
    simpa only [mul_one] using mul_le_mul hpg.2 hqg.2 hqg.1 zero_le_one
  have hP : ∫ g, p g ∂μ = (1 + a)⁻¹ := by
    simpa [μ, p, pimPairPersistence, kappa] using
      integral_pair_persistence R hR x y hxy ha (b := 0) le_rfl
  have hQ : ∫ g, q g ∂μ = (1 + b)⁻¹ := by
    simpa [μ, q, pimPairPersistence, kappa] using
      integral_pair_persistence R hR x y hxy (a := 0) le_rfl hb
  have hPQ := integral_pair_persistence R hR x y hxy ha hb
  let cA := πA w.1.1 * πA w.1.2
  let cB := πB w.2.1 * πB w.2.2
  let uA := Uval πA w.1.1 w.1.2
  let uB := Uval πB w.2.1 w.2.2
  let F : Genealogy 2 → ℝ := fun g =>
    cA * cB + (cB * uA) * p g + (cA * uB) * q g + (uA * uB) * (p g * q g)
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton w)
    (twoProbeMutationKernel x y a b πA πB).measurable.aemeasurable]
  simp_rw [twoProbeMutationKernel_singleton]
  have hFeq (g : Genealogy 2) : twoProbeMutationWeight x y a b πA πB g w = F g := by
    simp only [twoProbeMutationWeight, centered_pairWeight, F, cA, cB, uA, uB, p, q]
    ring
  have hFint : Integrable F μ :=
    (((integrable_const _).add (hIp.const_mul _)).add (hIq.const_mul _)).add (hIpq.const_mul _)
  have hnn : 0 ≤ᵐ[μ] F := ae_of_all _ fun g => by
    rw [← hFeq]
    unfold twoProbeMutationWeight pimPairWeight
    have hdis (i j : Fin KA) : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hdis' (i j : Fin KB) : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h0 := (hbound ha (g x 0 1)).1
    have h1 := sub_nonneg.mpr (hbound ha (g x 0 1)).2
    have h2 := (hbound hb (g y 0 1)).1
    have h3 := sub_nonneg.mpr (hbound hb (g y 0 1)).2
    exact mul_nonneg
      (mul_nonneg (hπA _) (add_nonneg (mul_nonneg h0 (hdis _ _)) (mul_nonneg h1 (hπA _))))
      (mul_nonneg (hπB _) (add_nonneg (mul_nonneg h2 (hdis' _ _)) (mul_nonneg h3 (hπB _))))
  simp_rw [hFeq]
  change (∫⁻ g, ENNReal.ofReal (F g) ∂μ).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hFint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  unfold F
  have hI1 : Integrable (fun g => cA * cB + cB * uA * p g) μ :=
    (integrable_const _).add (hIp.const_mul _)
  have hI2 : Integrable (fun g => cA * cB + cB * uA * p g + cA * uB * q g) μ :=
    hI1.add (hIq.const_mul _)
  rw [integral_add hI2 (hIpq.const_mul (uA * uB)), integral_add hI1 (hIq.const_mul (cA * uB)),
    integral_add (integrable_const (cA * cB)) (hIp.const_mul (cB * uA)), integral_const]
  simp only [probReal_univ, one_smul, integral_const_mul, hP, hQ]
  change _ + (uA * uB) * (∫ g, pimPairPersistence a (g x 0 1) *
    pimPairPersistence b (g y 0 1) ∂fullARGGenealogyLaw 2 R) = _
  rw [hPQ, centered_pairWeight, centered_pairWeight]
  dsimp only [cA, cB, uA, uB]
  ring

theorem qProb_twoObservedEach_eq_pairWeights {KA KB : ℕ} {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1)
    (ξ : Config KA KB) (i j : Fin KA) (k l : Fin KB)
    (hA : ξ.nA = 2) (hB : ξ.nB = 2)
    (hmA : ξ.mA = incf (incf (fun _ => 0) i) j)
    (hmB : ξ.mB = incf (incf (fun _ => 0) k) l) :
    qProb a b ρ πA πB ξ =
      pimPairWeight πA (1 + a)⁻¹ i j * pimPairWeight πB (1 + b)⁻¹ k l +
        kappa a b ρ ξ.t * (Uval πA i j * Uval πB k l) := by
  have hsol := qProb_isSolution ha hb hρ hπA hsA hπB hsB
  rw [Rhone.MarkovChain.BilinearForm.block22_closed_form' ha hb hρ hsol hA hB, qHat,
    hmA, hmB, ← pimPairWeight_eq_qOne πA ha, ← pimPairWeight_eq_qOne πB hb,
    pairGval πA ha, pairGval πB hb, G_mul_G ha hb, kappa_mul ha hb (Eblock_pos ha hb hρ).ne']

theorem fullARG_twoProbeMutation_eq_qProb {KA KB : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) (w : TwoProbeTypes KA KB) :
    ((fullARGGenealogyLaw 2 R).bind (twoProbeMutationKernel x y a b πA πB)).real {w} =
      qProb a b (R * ((y.val : ℝ) - (x.val : ℝ))) πA πB (twoProbeConfiguration w) := by
  let ξ := twoProbeConfiguration w
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.2 (by exact_mod_cast hxy.le))
  have ht : ξ.t = 2 := twoProbeConfiguration_t w
  have hA : ξ.nA = 2 := by rw [Config.nA, ht]; simp [Config.sumA, ξ, twoProbeConfiguration, cSample]
  have hB : ξ.nB = 2 := by rw [Config.nB, ht]; simp [Config.sumB, ξ, twoProbeConfiguration, cSample]
  rw [fullARG_twoProbeMutation_singleton R hR x y hxy ha.le hb.le hπA hπB,
    qProb_twoObservedEach_eq_pairWeights ha hb hρ hπA hπB hsA hsB ξ
      w.1.1 w.1.2 w.2.1 w.2.2 hA hB (twoProbeConfiguration_mA w) (twoProbeConfiguration_mB w),
    ht]

theorem smcPrime_twoProbe_qProb_error {KA KB : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) (w : TwoProbeTypes KA KB) :
    ENNReal.ofReal
      |qProb a b (R * ((y.val : ℝ) - (x.val : ℝ))) πA πB (twoProbeConfiguration w) -
        ((smcPrimeGenealogyLaw 2 R).bind (twoProbeMutationKernel x y a b πA πB)).real {w}| ≤
      ENNReal.ofReal (min 1 (R ^ 2 * quadraticCoefficient 1)) := by
  rw [← fullARG_twoProbeMutation_eq_qProb R hR x y hxy ha hb hπA hπB hsA hsB w]
  exact (eventTV_le_iff _ _ _).1 (twoProbeMutation_ARG_smcPrime_tv x y R hR ha.le hb.le
    hπA hπB hsA hsB) _ (measurableSet_singleton w)

end Rhone.Coalescent.SmcPrime
