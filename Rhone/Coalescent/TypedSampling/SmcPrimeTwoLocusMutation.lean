/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.SmcPrime.TVBound
public import Rhone.Coalescent.SmcPrime.TwoSampleAgreement
public import Rhone.Analysis.ExpLaplace
public import Rhone.Coalescent.TwoLocusSampling
public import Rhone.MarkovChain.ClosedForms.TwoSampleKappa
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Two-probe typed observations of ARG and SMC′ genealogies -/

@[expose] public section

namespace Rhone.Coalescent.SmcPrime

open IntervalProcess SmcBound Rhone.Probability MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

abbrev TwoProbeTypes (KA KB : ℕ) :=
  (Fin KA × Fin KA) × (Fin KB × Fin KB)

noncomputable def pimPairPersistence (θ : ℝ) (t : ℝ≥0∞) : ℝ :=
  if θ = 0 then 1 else if t = ⊤ then 0 else Real.exp (-θ * t.toReal)

private theorem measurable_pimPairPersistence (θ : ℝ) : Measurable (pimPairPersistence θ) := by
  unfold pimPairPersistence
  split_ifs with hθ
  · exact measurable_const
  · exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
      (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul (-θ)))

private theorem pimPairPersistence_mem {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0∞) :
    pimPairPersistence θ t ∈ Set.Icc 0 1 := by
  by_cases hz : θ = 0
  · simp [pimPairPersistence, hz]
  by_cases ht : t = ⊤
  · simp [pimPairPersistence, hz, ht]
  · refine ⟨by simp [pimPairPersistence, hz, ht, (Real.exp_pos _).le], ?_⟩
    change (if θ = 0 then 1 else if t = ⊤ then 0 else Real.exp (-θ * t.toReal)) ≤ 1
    rw [ite_eq_right hz, ite_eq_right ht, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ENNReal.toReal_nonneg

noncomputable def pimPairWeight {K : ℕ} (π : Fin K → ℝ) (v : ℝ) (a b : Fin K) : ℝ :=
  π a * (v * (if a = b then 1 else 0) + (1 - v) * π b)

theorem pimPairWeight_eq_shared_root {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (r : ℝ) (a b : Fin K) :
    pimPairWeight π (r ^ 2) a b =
      ∑ c, π c * (r * (if c = a then 1 else 0) + (1 - r) * π a) *
        (r * (if c = b then 1 else 0) + (1 - r) * π b) := by
  have hterm (c : Fin K) :
      π c * (r * (if c = a then 1 else 0) + (1 - r) * π a) *
          (r * (if c = b then 1 else 0) + (1 - r) * π b) =
        (if c = a then if c = b then r ^ 2 * π a else 0 else 0) +
        (if c = a then r * (1 - r) * π a * π b else 0) +
        (if c = b then r * (1 - r) * π a * π b else 0) +
        π c * ((1 - r) ^ 2 * π a * π b) := by
    split_ifs <;> subst_vars <;> ring
  simp_rw [hterm, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true, ← sum_mul, hs, one_mul, pimPairWeight]
  split_ifs <;> ring

private theorem pimPairWeight_nonneg {K : ℕ} {π : Fin K → ℝ} (hπ : ∀ a, 0 ≤ π a)
    {v : ℝ} (hv : v ∈ Set.Icc 0 1) (a b : Fin K) : 0 ≤ pimPairWeight π v a b := by
  unfold pimPairWeight
  exact mul_nonneg (hπ a) (add_nonneg (mul_nonneg hv.1 (by split_ifs <;> norm_num))
    (mul_nonneg (sub_nonneg.mpr hv.2) (hπ b)))

private theorem sum_pimPairWeight {K : ℕ} (π : Fin K → ℝ) (hs : ∑ a, π a = 1)
    (v : ℝ) : ∑ z : Fin K × Fin K, pimPairWeight π v z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pimPairWeight, ← mul_sum, sum_add_distrib]
  simp only [hs, sum_ite_eq, mem_univ, ite_true, mul_one, add_sub_cancel]

noncomputable def twoProbeMutationWeight {KA KB : ℕ} (x y : GenomicProbe)
    (θA θB : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (g : Genealogy 2) (w : TwoProbeTypes KA KB) : ℝ :=
  pimPairWeight πA (pimPairPersistence θA (g x 0 1)) w.1.1 w.1.2 *
    pimPairWeight πB (pimPairPersistence θB (g y 0 1)) w.2.1 w.2.2

private theorem measurable_twoProbeMutationWeight {KA KB : ℕ} (x y : GenomicProbe)
    (θA θB : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (w : TwoProbeTypes KA KB) :
    Measurable (fun g => twoProbeMutationWeight x y θA θB πA πB g w) := by
  have hev (p : GenomicProbe) : Measurable (fun g : Genealogy 2 => g p 0 1) :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp (measurable_pi_apply p))
  have hx := (measurable_pimPairPersistence θA).comp (hev x)
  have hy := (measurable_pimPairPersistence θB).comp (hev y)
  unfold twoProbeMutationWeight pimPairWeight
  fun_prop

noncomputable def twoProbeMutationKernel {KA KB : ℕ} (x y : GenomicProbe)
    (θA θB : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    Kernel (Genealogy 2) (TwoProbeTypes KA KB) where
  toFun g := ∑ w : TwoProbeTypes KA KB,
    ENNReal.ofReal (twoProbeMutationWeight x y θA θB πA πB g w) • Measure.dirac w
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun w _ =>
      ((measurable_twoProbeMutationWeight x y θA θB πA πB w).ennreal_ofReal).mul_const _

theorem twoProbeMutationKernel_singleton {KA KB : ℕ} (x y : GenomicProbe)
    (θA θB : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (g : Genealogy 2) (w : TwoProbeTypes KA KB) :
    twoProbeMutationKernel x y θA θB πA πB g {w} =
      ENNReal.ofReal (twoProbeMutationWeight x y θA θB πA πB g w) := by
  classical
  rw [twoProbeMutationKernel]
  simp [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply',
    Pi.single_apply, mul_ite]

theorem twoProbeMutationKernel_isMarkov {KA KB : ℕ} (x y : GenomicProbe)
    {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) :
    IsMarkovKernel (twoProbeMutationKernel x y θA θB πA πB) := by
  refine ⟨fun g => ⟨?_⟩⟩
  simp only [twoProbeMutationKernel, Kernel.coe_mk, Measure.finsetSum_apply,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hnn (w : TwoProbeTypes KA KB) : 0 ≤ twoProbeMutationWeight x y θA θB πA πB g w :=
    mul_nonneg (pimPairWeight_nonneg hπA (pimPairPersistence_mem hθA _) _ _)
      (pimPairWeight_nonneg hπB (pimPairPersistence_mem hθB _) _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hnn w)]
  rw [Fintype.sum_prod_type]
  simp only [twoProbeMutationWeight]
  rw [← Finset.sum_mul_sum, sum_pimPairWeight πA hsA, sum_pimPairWeight πB hsB, mul_one,
    ENNReal.ofReal_one]

theorem fullARG_smcPrime_observation_tv {β : Type*} [MeasurableSpace β]
    (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 ≤ R)
    (K : Kernel (Genealogy N) β) [IsMarkovKernel K] :
    eventTV ((fullARGGenealogyLaw N R).bind K) ((smcPrimeGenealogyLaw N R).bind K) ≤
      ENNReal.ofReal (min 1 (R ^ 2 * quadraticCoefficient (N - 1))) := by
  let ξ := fewSplitARGGenealogySector N R
  have hpos : 0 < N := by omega
  have hmono {ν : Measure (Genealogy N)} (h : ξ ≤ ν) : ξ.bind K ≤ ν.bind K := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.bind_apply hs K.measurable.aemeasurable,
      Measure.bind_apply hs K.measurable.aemeasurable]
    exact lintegral_mono' h le_rfl
  have huniv : (ξ.bind K).real Set.univ = ξ.real Set.univ := by
    rw [measureReal_def, Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
    simp [measureReal_def]
  have hprob (μ : Measure (Genealogy N)) [IsProbabilityMeasure μ] :
      IsProbabilityMeasure (μ.bind K) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
    simp
  let : _ := hprob (fullARGGenealogyLaw N R)
  let : _ := hprob (smcPrimeGenealogyLaw N R)
  calc
    _ ≤ ENNReal.ofReal (1 - (ξ.bind K).real Set.univ) :=
      eventTV_le_sub_common_mass _ _ _ (hmono (fewSplitARGGenealogySector_le N hpos R))
        (hmono (fewSplitARGGenealogySector_le_smcPrime N hpos R hR))
    _ ≤ ENNReal.ofReal (doubleBound R (N - 1)) := by
      rw [huniv]
      exact ENNReal.ofReal_le_ofReal (fewSplitARGGenealogySector_mass_defect N hpos R hR)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (doubleBound_le_min R hR (N - 1))

theorem twoProbeMutation_ARG_smcPrime_tv {KA KB : ℕ} (x y : GenomicProbe)
    (R : ℝ) (hR : 0 ≤ R) {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) :
    eventTV ((fullARGGenealogyLaw 2 R).bind (twoProbeMutationKernel x y θA θB πA πB))
      ((smcPrimeGenealogyLaw 2 R).bind (twoProbeMutationKernel x y θA θB πA πB)) ≤
      ENNReal.ofReal (min 1 (R ^ 2 * quadraticCoefficient 1)) := by
  let : _ := twoProbeMutationKernel_isMarkov x y hθA hθB hπA hπB hsA hsB
  exact fullARG_smcPrime_observation_tv 2 (by norm_num) R hR _

private theorem measurable_probe_pair (q : GenomicProbe) :
    Measurable (fun g : Genealogy 2 => g q 0 1) :=
  (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp (measurable_pi_apply q))

theorem smcPrime_pairTime_lintegral (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe)
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ t, f t ≤ 1) :
    ∫⁻ g, f (g q 0 1) ∂smcPrimeGenealogyLaw 2 R =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * f (ENNReal.ofReal t) := by
  let F : ℝ → ℝ≥0∞ := fun t => f (ENNReal.ofReal t)
  have hF : Measurable F := hf.comp ENNReal.measurable_ofReal
  have hEval : Measurable (fun g : Genealogy 2 => f (g q 0 1)) :=
    hf.comp (measurable_probe_pair q)
  rcases hR.eq_or_lt with hzero | hpos
  · subst R
    rw [smcPrimeGenealogyLaw_zero_eq_kingmanTree,
      lintegral_map hEval (treeConstantGenealogy_measurable 2)]
    simpa only [Function.comp_apply, twoSample_treePairMRCA] using
      kingmanTreeLaw_two_rootHeight_lintegral F hF
  have hq0 : (0 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
  have hq1 : (q.val : ℝ) < 1 := by exact_mod_cast q.property.2
  have hpoint : ∀ᵐ ω ∂(spatialProcess 2 R).law (spatialInitialLaw 2),
      f (spatialGenealogyObservation 2 ω q 0 1) =
        ∑' k, probeTerm (q.val : ℝ) F k ω := by
    filter_upwards [spatialProcess_law_position_ae 2 R,
      spatialProcess_two_probe_segment_ae R hq0 hq1] with ω hm hs
    obtain ⟨k, hk⟩ := hs
    have hmono : Monotone fun n => (ω n).1 :=
      monotone_nat_of_le_succ fun n => (hm n).2
    rw [spatialGenealogyObservation_two_eq ω (fun n => (hm n).2) q k hk]
    rw [tsum_eq_single k]
    · rw [probeTerm, ite_eq_left hk]
    intro j hj
    apply ite_eq_right
    intro hmain
    rcases lt_or_gt_of_ne hj with hjk | hkj
    · exact (not_le_of_gt hmain.2) ((hmono (Nat.succ_le_of_lt hjk)).trans hk.1)
    · exact (not_le_of_gt hk.2) ((hmono (Nat.succ_le_of_lt hkj)).trans hmain.1)
  rw [smcPrimeGenealogyLaw,
    lintegral_map hEval (spatialGenealogyObservation_measurable 2),
    lintegral_congr_ae hpoint, lintegral_tsum fun k => (measurable_probeTerm _ F hF k).aemeasurable]
  exact spatialProcess_two_fixed_position_lintegral hpos hq0 hq1 F hF fun t => hf1 _

private theorem lintegral_pimPairPersistence_exp (θ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ENNReal.ofReal (pimPairPersistence θ (ENNReal.ofReal t)) =
      ENNReal.ofReal (1 + θ)⁻¹ := by
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-max 0 (θ * t)))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (pimPairPersistence θ (ENNReal.ofReal t)) =
        ENNReal.ofReal (Real.exp (-t)) * f t := by
    intro t ht
    have ht' : 0 ≤ t := le_of_lt ht
    congr 1
    by_cases hz : θ = 0
    · simp [pimPairPersistence, f, hz]
    · simp [pimPairPersistence, f, hz, ENNReal.toReal_ofReal ht',
        max_eq_right (mul_nonneg hθ ht')]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    ← expMeasure_one_lintegral f hf]
  exact Rhone.Analysis.ExpLaplace.lintegral_exp_neg_expMeasure_one hθ

theorem smcPrime_lintegral_pimPairPersistence (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ g, ENNReal.ofReal (pimPairPersistence θ (g q 0 1)) ∂smcPrimeGenealogyLaw 2 R =
      ENNReal.ofReal (1 + θ)⁻¹ := by
  rw [smcPrime_pairTime_lintegral R hR q _ (measurable_pimPairPersistence θ).ennreal_ofReal
    (fun t => ENNReal.ofReal_le_one.mpr (pimPairPersistence_mem hθ t).2)]
  exact lintegral_pimPairPersistence_exp θ hθ

theorem fullARG_zero_lintegral_pimPairPersistence (q : GenomicProbe)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ g, ENNReal.ofReal (pimPairPersistence θ (g q 0 1)) ∂fullARGGenealogyLaw 2 0 =
      ENNReal.ofReal (1 + θ)⁻¹ := by
  have he := eq_of_eventTV_eq_zero _ _ (fullARG_smcPrime_tv_zero_recombination 2 (by norm_num))
  rw [he]
  exact smcPrime_lintegral_pimPairPersistence 0 le_rfl q θ hθ

private theorem twoProbeMutationKernel_left {KA KB : ℕ} (x y : GenomicProbe)
    {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsB : ∑ i, πB i = 1) (g : Genealogy 2) (a : Fin KA × Fin KA) :
    twoProbeMutationKernel x y θA θB πA πB g {w | w.1 = a} =
      ENNReal.ofReal (pimPairWeight πA (pimPairPersistence θA (g x 0 1)) a.1 a.2) := by
  classical
  let A : Set (TwoProbeTypes KA KB) := {w | w.1 = a}
  have hm : MeasurableSet A := MeasurableSet.of_discrete
  change twoProbeMutationKernel x y θA θB πA πB g A = _
  simp only [twoProbeMutationKernel, Kernel.coe_mk, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  rw [Fintype.sum_prod_type]
  have he (u : Fin KA × Fin KA) (v : Fin KB × Fin KB) :
      ENNReal.ofReal (twoProbeMutationWeight x y θA θB πA πB g (u, v)) *
        A.indicator 1 (u, v) =
      if u = a then ENNReal.ofReal
        (pimPairWeight πA (pimPairPersistence θA (g x 0 1)) a.1 a.2 *
          pimPairWeight πB (pimPairPersistence θB (g y 0 1)) v.1 v.2) else 0 := by
    by_cases h : u = a
    · subst u
      simp [A, twoProbeMutationWeight]
    · simp [A, h]
  simp_rw [he]
  rw [Finset.sum_eq_single a]
  swap
  · intro u _ hu
    simp [hu]
  swap
  · simp
  simp only [ite_true]
  have hΓ (b : Fin KB × Fin KB) : 0 ≤
      pimPairWeight πA (pimPairPersistence θA (g x 0 1)) a.1 a.2 *
        pimPairWeight πB (pimPairPersistence θB (g y 0 1)) b.1 b.2 :=
    mul_nonneg (pimPairWeight_nonneg hπA (pimPairPersistence_mem hθA _) _ _)
      (pimPairWeight_nonneg hπB (pimPairPersistence_mem hθB _) _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hΓ b),
    ← mul_sum, sum_pimPairWeight πB hsB, mul_one]

theorem twoProbeMutation_left_eq_pimPairWeight {KA KB : ℕ} (μ : Measure (Genealogy 2))
    [IsProbabilityMeasure μ] (x y : GenomicProbe) {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsB : ∑ i, πB i = 1) (a : Fin KA × Fin KA)
    (hL : ∫⁻ g, ENNReal.ofReal (pimPairPersistence θA (g x 0 1)) ∂μ =
      ENNReal.ofReal (1 + θA)⁻¹) :
    (μ.bind (twoProbeMutationKernel x y θA θB πA πB)).real {w | w.1 = a} =
      pimPairWeight πA (1 + θA)⁻¹ a.1 a.2 := by
  let p := fun g : Genealogy 2 => pimPairPersistence θA (g x 0 1)
  have hp : Measurable p := (measurable_pimPairPersistence θA).comp (measurable_probe_pair x)
  have hp0 : ∀ g, 0 ≤ p g := fun g => (pimPairPersistence_mem hθA _).1
  have hp1 : ∀ g, p g ≤ 1 := fun g => (pimPairPersistence_mem hθA _).2
  have hi : Integrable p μ :=
    Integrable.of_bound hp.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g => (Real.norm_of_nonneg (hp0 g)).symm ▸ hp1 g)
  have hmean : ∫ g, p g ∂μ = (1 + θA)⁻¹ := by
    have heq := (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp0)).trans hL
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp0) (by positivity)).1 heq
  let c : ℝ := πA a.1 * πA a.2
  let d : ℝ := πA a.1 * (if a.1 = a.2 then 1 else 0)
  have he (r : ℝ) : pimPairWeight πA r a.1 a.2 = c + (d - c) * r := by
    simp only [pimPairWeight, c, d]
    ring
  rw [measureReal_def, Measure.bind_apply MeasurableSet.of_discrete
    (twoProbeMutationKernel x y θA θB πA πB).measurable.aemeasurable]
  simp_rw [twoProbeMutationKernel_left x y hθA hθB hπA hπB hsB]
  have hint : Integrable (fun g => pimPairWeight πA (p g) a.1 a.2) μ := by
    simp_rw [he]
    exact (integrable_const _).add (hi.const_mul _)
  have hnn : 0 ≤ᵐ[μ] fun g => pimPairWeight πA (p g) a.1 a.2 :=
    Filter.Eventually.of_forall fun g => pimPairWeight_nonneg hπA (pimPairPersistence_mem hθA _) _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  simp_rw [he]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
    integral_const_mul, hmean]
  simp

/-- Source: ewens2004, eq. (5.70)–(5.71), p. 174. -/
theorem pimPairWeight_eq_qOne {K : ℕ} (π : Fin K → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (a b : Fin K) :
    pimPairWeight π (1 + θ)⁻¹ a b = Rhone.LinearAlgebra.Recursion.qOne θ π
      (Rhone.LinearAlgebra.Recursion.incf
        (Rhone.LinearAlgebra.Recursion.incf (fun _ => 0) a) b) := by
  have h1 : 1 + θ ≠ 0 := by positivity
  have h2 : θ + 1 ≠ 0 := by positivity
  by_cases hab : a = b
  · subst b
    change _ = Rhone.LinearAlgebra.Recursion.qOne θ π (Rhone.MarkovChain.ClosedForms.twoSame a)
    rw [Rhone.MarkovChain.ClosedForms.qOne_twoSame]
    simp only [pimPairWeight, ite_true, mul_one]
    field_simp [hθ.ne', h1, h2]
    ring
  · change _ = Rhone.LinearAlgebra.Recursion.qOne θ π (Rhone.MarkovChain.ClosedForms.twoDiff a b)
    rw [Rhone.MarkovChain.ClosedForms.qOne_twoDiff hab]
    simp only [pimPairWeight, ite_eq_right hab, mul_zero, zero_add]
    field_simp [hθ.ne', h1, h2]
    ring

theorem sum_pimPairWeight_diag {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (v : ℝ) : (∑ i, pimPairWeight π v i i) = v + (1 - v) * ∑ i, π i ^ 2 := by
  have he (i : Fin K) : pimPairWeight π v i i = v * π i + (1 - v) * π i ^ 2 := by
    simp only [pimPairWeight, ite_true, mul_one]
    ring
  simp_rw [he, sum_add_distrib, ← mul_sum, hs, mul_one]

open Rhone.LinearAlgebra.Recursion in
theorem smcPrime_twoProbe_left_eq_qProb {KA KB : ℕ} (R ρ : ℝ)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (x y : GenomicProbe)
    {θA θB : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) (a : Fin KA × Fin KA) :
    ((smcPrimeGenealogyLaw 2 R).bind (twoProbeMutationKernel x y θA θB πA πB)).real
        {w | w.1 = a} =
      TwoLocusGenealogy.qProb θA θB ρ πA πB
        ⟨incf (incf (fun _ => 0) a.1) a.2, fun _ => 0, fun _ _ => 0⟩ := by
  rw [twoProbeMutation_left_eq_pimPairWeight _ x y hθA.le hθB.le hπA hπB hsB a
    (smcPrime_lintegral_pimPairPersistence R hR x θA hθA.le),
    qProb_eq_qOne_of_nB hθA hθB hρ hπA hsA hπB hsB _ (by
      simp [Config.nB, Config.sumB, Config.t])]
  exact pimPairWeight_eq_qOne πA hθA a.1 a.2

open Rhone.LinearAlgebra.Recursion in
theorem fullARG_zero_twoProbe_left_eq_qProb {KA KB : ℕ} (ρ : ℝ)
    (hρ : 0 ≤ ρ) (x y : GenomicProbe)
    {θA θB : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) (a : Fin KA × Fin KA) :
    ((fullARGGenealogyLaw 2 0).bind (twoProbeMutationKernel x y θA θB πA πB)).real
        {w | w.1 = a} =
      TwoLocusGenealogy.qProb θA θB ρ πA πB
        ⟨incf (incf (fun _ => 0) a.1) a.2, fun _ => 0, fun _ _ => 0⟩ := by
  rw [eq_of_eventTV_eq_zero _ _ (fullARG_smcPrime_tv_zero_recombination 2 (by norm_num))]
  exact smcPrime_twoProbe_left_eq_qProb 0 ρ le_rfl hρ x y hθA hθB hπA hπB hsA hsB a

end Rhone.Coalescent.SmcPrime
