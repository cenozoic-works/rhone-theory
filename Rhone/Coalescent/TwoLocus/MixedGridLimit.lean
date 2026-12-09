/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Rhone.Diffusion.TwoLocus.MoranGridLimit

/-! # Weak convergence of two-locus Moran laws from mixed initial populations -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Filter Topology Set MarkovChain Probability Diffusion
open scoped NNReal ENNReal BoundedContinuousFunction

variable {KA KB : ℕ} {thetaA thetaB rho : ℝ}
variable (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB) (hRho : 0 ≤ rho)
variable {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
variable (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
variable (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1) (i0 : Fin KA) (sigma : ℝ)

theorem finite_probability_real_mass_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : ProbabilityMeasure S) :
    ∑ s, (p : Measure S).real {s} = 1 := by
  classical
  simp only [Measure.real_def, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

noncomputable def moranMixedScaledPathProbability (n : ℕ)
    (p : ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB)) :
    ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ) :=
  vecLaw (moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n)
    (moranFreq _) (((n + moranOffset thetaA thetaB rho sigma : ℕ) : ℝ) ^ 2)
    (π := fun v => (p : Measure _).real {v}) (fun _ => ENNReal.toReal_nonneg)
    (finite_probability_real_mass_sum p)

theorem moranMixedScaledPathProbability_tendsto
    (p : ∀ n, ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB))
    {ν : ProbabilityMeasure (gameteSimplex KA KB)}
    {P : ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw thetaA thetaB rho piA piB i0 sigma ν P)
    (hInitialSeq : Tendsto
      (fun n => (p n).map (moranFreq (n + moranOffset thetaA thetaB rho sigma)))
      atTop (𝓝 (ν.map Subtype.val))) :
    Tendsto (fun n => moranMixedScaledPathProbability hThetaA hThetaB hRho
      hPiA0 hPiB0 hPiA hPiB i0 sigma n (p n)) atTop (𝓝 P) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let K := gameteSimplex KA KB
  let M : ℕ → ℕ := fun n => n + moranOffset thetaA thetaB rho sigma
  let Cn := fun n => moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => moranFreq (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  let e : ℕ → ℝ := fun n => (tau n)⁻¹
  let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => (p n : Measure _).real {v}
  have hpi0 : ∀ n v, 0 ≤ pi n v := fun _ _ => ENNReal.toReal_nonneg
  have hpi1 : ∀ n, ∑ v, pi n v = 1 := fun n => finite_probability_real_mass_sum (p n)
  let mu0 := fun n => moranMixedScaledPathProbability hThetaA hThetaB hRho
    hPiA0 hPiB0 hPiA hPiB i0 sigma n (p n)
  have hM (n : ℕ) : 0 < M n := moranOffset_pos thetaA thetaB rho sigma n
  have hMr (n : ℕ) : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have hTau : Tendsto tau atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hMt
  have hDelta : Tendsto delta atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have he : Tendsto e atTop (𝓝 0) := hTau.inv_tendsto_atTop
  have hYK : ∀ n v, Y n v ∈ K := fun n v => moranFreq_mem_gameteSimplex (hM n) v
  have hKcube : K ⊆ cube G := by
    intro v hv g _
    have hs : v g ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ g)
    exact ⟨hv.1 g, hs.trans_eq hv.2⟩
  have hYcube : ∀ n v, Y n v ∈ cube G := fun n v => hKcube (hYK n v)
  have hKconv : Convex ℝ K := by
    have hp : Convex ℝ (Set.pi (univ : Set G) fun _ => Ici (0 : ℝ)) :=
      convex_pi fun _ _ => convex_Ici 0
    have hs : Convex ℝ {v : G → ℝ | ∑ g, v g = 1} := by
      convert (convex_singleton (1 : ℝ)).linear_preimage
        (∑ g : G, (LinearMap.proj g : (G → ℝ) →ₗ[ℝ] ℝ)) using 1
      ext v
      simp
    convert hp.inter hs using 1
    ext v
    simp only [K, gameteSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
    rfl
  have hKclosed : IsClosed K := isCompact_gameteSimplex.isClosed
  have hstep (n : ℕ) (v v' : Fin (M n) → G) (h : (Cn n).P v v' ≠ 0) (g : G) :
      |Y n v' g - Y n v g| ≤ delta n :=
    moranChain_step hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n h g
  have hStep : ∀ᶠ n in atTop, ∀ v v', (Cn n).P v v' ≠ 0 →
      dist (Y n v') (Y n v) ≤ delta n := by
    apply Eventually.of_forall
    intro n v v' hv
    apply (dist_pi_le_iff (by dsimp [delta]; positivity)).mpr
    intro g
    simpa only [Real.dist_eq] using hstep n v v' hv g
  obtain ⟨c0, hc0⟩ := exists_moranChain_drift_le
    hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma
  let c := max c0 1
  have hBeta : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      |(Cn n).expect (fun v' => Y n v' g) v - Y n v g| ≤ c / tau n := by
    intro g
    apply Eventually.of_forall
    intro n v
    exact (hc0 n v g).trans
      (div_le_div_of_nonneg_right (le_max_left c0 1) (sq_nonneg _))
  have hMoment (n : ℕ) (v : Fin (M n) → G) (g : G) (p : ℕ) :
      (Cn n).expect (fun v' => (Y n v' g - Y n v g) ^ p) v ≤ delta n ^ p :=
    expect_pow_le_of_step (Cn n) (fun v' => Y n v' g) v (fun v' hv => hstep n v v' hv g) p
  have hSecond : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' g - Y n v g) ^ 2) v ≤ c / tau n := by
    intro g
    apply Eventually.of_forall
    intro n v
    refine (hMoment n v g 2).trans ?_
    change (1 / (M n : ℝ)) ^ 2 ≤ c / (M n : ℝ) ^ 2
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right (le_max_right c0 1) (sq_nonneg _)
  have hFourth : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' g - Y n v g) ^ 4) v ≤ e n / tau n := by
    intro g
    apply Eventually.of_forall
    intro n v
    refine (hMoment n v g 4).trans (le_of_eq ?_)
    dsimp [delta, e, tau]
    simp only [div_eq_mul_inv]
    ring
  have hTight := isTightMeasureSet_vecLaw Cn Y tau hpi0 hpi1 hYcube hTau c e
    hBeta hSecond hFourth he
  have hCompact : IsCompact (closure (range mu0)) :=
    isCompact_closure_of_isTightMeasureSet hTight
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨Q, _, phi, hPhi, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (ns n)))
  let psi : ℕ → ℕ := ns ∘ phi
  have hPsi : Tendsto psi atTop atTop := hns.comp hPhi.tendsto_atTop
  change Tendsto (fun n => mu0 (psi n)) atTop (𝓝 Q) at hWeak
  have hCluster : MapClusterPt Q atTop mu0 := (hWeak.mapClusterPt).of_comp hPsi
  let EK : Set E := {w | ∀ t : ℝ≥0, w t ∈ K}
  have hEK : IsClosed EK := by
    have hSet : EK = ⋂ t : ℝ≥0, {w : E | w t ∈ K} := by
      ext w
      simp [EK]
    rw [hSet]
    exact isClosed_iInter fun t => hKclosed.preimage (continuous_eval_const t)
  have hFiniteMass (n : ℕ) : (mu0 n : Measure E) EK = 1 := by
    change ((mixLaw (Cn n) (pi n)).map
      (fun a => vecPath (tau n) fun k => Y n (a k))) EK = 1
    rw [Measure.map_apply (measurable_vecPath (Y n) (tau n)) hEK.measurableSet]
    have hpre : (fun a : ℕ → Fin (M n) → G =>
        vecPath (tau n) fun k => Y n (a k)) ⁻¹' EK = univ := by
      apply eq_univ_of_forall
      intro a t
      exact vint_mem hKconv (fun k => hYK n (a k)) _
    rw [hpre]
    have := isProbabilityMeasure_mixLaw (Cn n) (hpi0 n) (hpi1 n)
    exact measure_univ
  have hMass : (Q : Measure E) EK = 1 := by
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hEK
    have hconst : (atTop.limsup fun n => (mu0 (psi n) : Measure E) EK) = 1 := by
      simp only [hFiniteMass]
      exact limsup_const 1
    rw [hconst] at hp
    exact one_le_prob_iff.mp hp
  have hSupport : ∀ᵐ w ∂(Q : Measure E), ∀ t : ℝ≥0, w t ∈ K :=
    (mem_ae_iff_prob_eq_one hEK.measurableSet).mpr hMass
  have hFiniteInitial (n : ℕ) : (mu0 n).map (fun w : E => w 0) = (p n).map (Y n) := by
    apply ProbabilityMeasure.toMeasure_injective
    let F (w : ℕ → Fin (M n) → G) := (vecPath (tau n) fun k => Y n (w k)) 0
    have hF : Measurable F := (continuous_eval_const 0).measurable.comp
      (measurable_vecPath (Y n) (tau n))
    have hY : Measurable (Y n) := measurable_of_finite _
    change (((mixLaw (Cn n) (pi n)).map (fun a => vecPath (tau n) fun k => Y n (a k))).map
      (fun w : E => w 0)) = (p n : Measure _).map (Y n)
    rw [Measure.map_map (continuous_eval_const 0).measurable (measurable_vecPath (Y n) (tau n))]
    ext A hA
    change (mixLaw (Cn n) (pi n)).map F A = _
    rw [Measure.map_apply hF hA, Measure.map_apply hY hA]
    have h0 (v : Fin (M n) → G) : (Cn n).pathLaw v (F ⁻¹' A) =
        if Y n v ∈ A then 1 else 0 := by
      have hAE : F =ᵐ[(Cn n).pathLaw v] fun _ => Y n v := by
        filter_upwards [(Cn n).ae_eval_zero v] with a ha
        ext g
        simp only [F, vecPath_apply, vint, NNReal.coe_zero, mul_zero,
          interpolate_of_nonpos _ le_rfl, ha]
      rw [← Measure.map_apply hF hA, Measure.map_congr hAE, Measure.map_const, measure_univ,
        one_smul, Measure.dirac_apply' _ hA]
      simp [Set.indicator]
    simp only [mixLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      h0, pi, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_ite, mul_one,
      mul_zero, ← Finset.sum_filter]
    rw [sum_measure_singleton]
    congr 1
    ext v
    simp
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (mu0 ∘ psi) Q hWeak (continuous_eval_const (0 : ℝ≥0))
  have hInit : Q.map (fun w : E => w 0) = ν.map Subtype.val := by
    have hPush' : Tendsto (fun n => (mu0 (psi n)).map (fun w : E => w 0))
        atTop (𝓝 (Q.map (fun w : E => w 0))) := hPush
    have hEq : (fun n => (mu0 (psi n)).map (fun w : E => w 0)) =
        fun n => (p (psi n)).map (Y (psi n)) := funext fun n => hFiniteInitial (psi n)
    rw [hEq] at hPush'
    exact tendsto_nhds_unique hPush' (hInitialSeq.comp hPsi)
  have hQlaw : IsTwoLocusProcessLaw thetaA thetaB rho piA piB i0 sigma ν Q := by
    refine ⟨inferInstance, congrArg ProbabilityMeasure.toMeasure hInit, hSupport, ?_⟩
    intro f s t hst k r hr h
    let AF : (G → ℝ) → ℝ := fun v => eval v
      (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)
    have hF : Continuous (fun v : G → ℝ => eval v f) := MvPolynomial.continuous_eval f
    have hAF : Continuous AF := MvPolynomial.continuous_eval _
    have hGen : ∀ epsilon > 0, ∀ᶠ n in atTop, ∀ v,
        |tau n * ((Cn n).expect ((fun v => eval v f) ∘ Y n) v - eval (Y n v) f) -
          AF (Y n v)| ≤ epsilon := by
      intro epsilon hEpsilon
      obtain ⟨B, hB⟩ := exists_moranChain_generator_le
        hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma f
      have hVan : Tendsto (fun n => B / (M n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hMt
      filter_upwards [hVan.eventually (gt_mem_nhds hEpsilon)] with n hn v
      exact (hB n v).trans hn.le
    have hZero : Tendsto (fun n => ∫ w, vecTestBCF hF hAF s t r h w
        ∂(mu0 n : Measure E)) atTop (𝓝 0) := by
      apply tendsto_zero_of_forall_eventually_abs_le (‖h‖ * (2 * t + 5))
      intro epsilon hEpsilon
      filter_upwards [eventually_abs_integral_vecTest_le Cn Y tau hYcube hTau delta hDelta hStep
        hF hAF hGen hst r hr h hEpsilon] with n hn
      let Φ := vecTestBCF hF hAF s t r h
      change |∫ w, Φ w ∂(vecLaw (Cn n) (Y n) (tau n) (hpi0 n) (hpi1 n) : Measure E)| ≤ _
      rw [integral_vecLaw]
      calc
        _ ≤ ∑ v, |pi n v * ∫ a, Φ (vecPath (tau n) fun m => Y n (a m)) ∂(Cn n).pathLaw v| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v, pi n v * (‖h‖ * (2 * (t : ℝ) + 5) * epsilon) := by
          apply Finset.sum_le_sum
          intro v _
          rw [abs_mul, abs_of_nonneg (hpi0 n v)]
          apply mul_le_mul_of_nonneg_left _ (hpi0 n v)
          simpa only [Φ, vecTestBCF_apply, mul_assoc] using hn v
        _ = _ := by rw [← Finset.sum_mul, hpi1, one_mul]
    have hDefect := integral_eq_zero_of_mapClusterPt hCluster (vecTestBCF hF hAF s t r h) hZero
    rw [← hDefect]
    apply integral_congr_ae
    filter_upwards [hSupport] with w hw
    have hClamp : ∀ u : ℝ≥0, clampVec (w u) = w u :=
      fun u => clampVec_of_mem (hKcube (hw u))
    change _ = vecTest (fun v : G → ℝ => eval v f) AF s t r h w
    simp only [vecTest, hClamp, AF]
  have hEq : Q = P := ProbabilityMeasure.toMeasure_injective (hQlaw.unique hP)
  refine ⟨phi, ?_⟩
  rw [hEq] at hWeak
  simpa only [psi, Function.comp_apply] using hWeak

include hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB in
noncomputable def moranMixedGridProbability (t : ℝ≥0) (n : ℕ)
    (p : ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB)) :
    ProbabilityMeasure (Fin KA × Fin KB → ℝ) := by
  let M := n + moranOffset thetaA thetaB rho sigma
  let C := moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let Q := mixLaw C (fun v => (p : Measure _).real {v})
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_mixLaw C
    (fun _ => ENNReal.toReal_nonneg) (finite_probability_real_mass_sum p)
  let k := ⌈(M : ℝ)^2 * (t : ℝ)⌉₊
  let F (w : ℕ → Fin M → Fin KA × Fin KB) := moranFreq M (w k)
  have hF : Measurable F := (measurable_of_finite (moranFreq M)).comp (measurable_pi_apply k)
  exact ⟨Q.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hQ⟩

theorem moranMixedGridProbability_toMeasure_eq_bind (t : ℝ≥0) (n : ℕ)
    (p : ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB)) :
    (moranMixedGridProbability hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma t n p :
      Measure (Fin KA × Fin KB → ℝ)) =
    (p : Measure _).bind (fun v =>
      (moranGridTransition hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma t n v :
        Measure (Fin KA × Fin KB → ℝ))) := by
  let M := n + moranOffset thetaA thetaB rho sigma
  let C := moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let k := ⌈(M : ℝ)^2 * (t : ℝ)⌉₊
  let F (w : ℕ → Fin M → Fin KA × Fin KB) := moranFreq M (w k)
  have hF : Measurable F := (measurable_of_finite (moranFreq M)).comp (measurable_pi_apply k)
  ext A hA
  change (mixLaw C (fun v => (p : Measure _).real {v})).map F A =
    (p : Measure _).bind (fun v => (C.pathLaw v).map F) A
  rw [Measure.map_apply hF hA, Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
    lintegral_fintype]
  simp only [mixLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.map_apply hF hA]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem moranMixedGridProbability_tendsto
    (p : ∀ n, ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB))
    {P : ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : Tendsto (fun n => moranMixedScaledPathProbability hThetaA hThetaB hRho hPiA0 hPiB0
      hPiA hPiB i0 sigma n (p n)) atTop (𝓝 P)) (t : ℝ≥0) :
    Tendsto (fun n => moranMixedGridProbability hThetaA hThetaB hRho hPiA0 hPiB0
      hPiA hPiB i0 sigma t n (p n)) atTop (𝓝 (P.map (fun w => w t))) := by
  let G := Fin KA × Fin KB
  let M (n : ℕ) := n + moranOffset thetaA thetaB rho sigma
  let τ (n : ℕ) := (M n : ℝ)^2
  let Cn := fun n => moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let Q (n : ℕ) := mixLaw (Cn n) (fun v => (p n : Measure _).real {v})
  let A (n : ℕ) := moranMixedScaledPathProbability hThetaA hThetaB hRho hPiA0 hPiB0
    hPiA hPiB i0 sigma n (p n)
  let B (n : ℕ) := moranMixedGridProbability hThetaA hThetaB hRho hPiA0 hPiB0
    hPiA hPiB i0 sigma t n (p n)
  let (n : ℕ) : IsProbabilityMeasure (Q n) := isProbabilityMeasure_mixLaw (Cn n)
    (fun _ => ENNReal.toReal_nonneg) (finite_probability_real_mass_sum (p n))
  let E (w : C(ℝ≥0, G → ℝ)) := w t
  have hE : Continuous E := continuous_eval_const t
  have hWeak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous A P hP hE
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hU := isCompact_gameteSimplex.uniformContinuousOn_of_continuous
    (f.continuous.continuousOn (s := gameteSimplex KA KB))
  rw [Metric.uniformContinuousOn_iff_le] at hU
  have hδ : Tendsto (fun n => 1 / (M n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have hDiff : Tendsto (fun n => (∫ x, f x ∂(A n |>.map E : Measure (G → ℝ))) -
      (∫ x, f x ∂(B n : Measure (G → ℝ)))) atTop (𝓝 0) := by
    refine tendsto_zero_of_forall_eventually_abs_le 1 fun ε hε => ?_
    obtain ⟨d, hd, hF⟩ := hU ε hε
    filter_upwards [hδ.eventually (ge_mem_nhds hd)] with n hn
    let F (w : ℕ → Fin (M n) → G) := vecPath (τ n) (fun j => moranFreq _ (w j)) t
    let H (w : ℕ → Fin (M n) → G) := moranFreq _ (w ⌈τ n * (t : ℝ)⌉₊)
    have hFm : Measurable F := hE.measurable.comp (measurable_vecPath (moranFreq _) (τ n))
    have hHm : Measurable H :=
      (measurable_of_finite (moranFreq (M n))).comp (measurable_pi_apply ⌈τ n * (t : ℝ)⌉₊)
    have hA : (A n |>.map E : Measure (G → ℝ)) = (Q n).map F := by
      rw [ProbabilityMeasure.toMeasure_map]
      change ((Q n).map (fun w => vecPath (τ n) fun j => moranFreq _ (w j))).map E = _
      rw [Measure.map_map hE.measurable (measurable_vecPath (moranFreq _) (τ n))]
      rfl
    have hB : (B n : Measure (G → ℝ)) = (Q n).map H := rfl
    rw [hA, hB, integral_map hFm.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hHm.aemeasurable f.continuous.aestronglyMeasurable]
    have hIF : Integrable (fun w => f (F w)) (Q n) :=
      Integrable.of_bound (f.continuous.measurable.comp hFm).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    have hIH : Integrable (fun w => f (H w)) (Q n) :=
      Integrable.of_bound (f.continuous.measurable.comp hHm).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    rw [← integral_sub hIF hIH]
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      _ ≤ ∫ _w, ε ∂Q n := by
        apply integral_mono_ae (hIF.sub hIH).abs (integrable_const ε)
        have hae : ∀ᵐ w ∂Q n, ∀ j, (Cn n).P (w j) (w (j + 1)) ≠ 0 := by
          dsimp only [Q]
          rw [mixLaw, ae_finsetSum_measure_iff]
          exact fun v _ => Measure.ae_smul_measure (ae_transition_ne_zero (Cn n) v) _
        filter_upwards [hae] with w hw
        have hN : 0 < M n := moranOffset_pos thetaA thetaB rho sigma n
        have hM (j : ℕ) : moranFreq (M n) (w j) ∈ gameteSimplex KA KB :=
          moranFreq_mem_gameteSimplex hN _
        have hS : Convex ℝ (gameteSimplex KA KB) := by
          intro x hx y hy a b ha hb hab
          refine ⟨fun g => ?_, ?_⟩
          · exact add_nonneg (mul_nonneg ha (hx.1 g)) (mul_nonneg hb (hy.1 g))
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
        have hFK : F w ∈ gameteSimplex KA KB := by
          rw [show F w = vint (fun j => moranFreq (M n) (w j)) (τ n * t) from rfl]
          exact vint_mem hS hM _
        have hDist : dist (F w) (H w) ≤ 1 / (M n : ℝ) := by
          exact dist_vint_ceil_le (a := fun j => moranFreq (M n) (w j))
            (u := τ n * (t : ℝ)) (by positivity) fun j _ => by
            apply (dist_pi_le_iff (by positivity)).2
            intro g
            rw [Real.dist_eq]
            exact moranChain_step hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n (hw j) g
        change |f (F w) - f (H w)| ≤ ε
        simpa only [Real.dist_eq] using hF _ hFK (H w) (hM _) (hDist.trans hn)
      _ = 1 * ε := by rw [integral_const, probReal_univ, smul_eq_mul]
  have h := hTest.sub hDiff
  simpa only [sub_sub_cancel, sub_zero] using h

theorem moranMixedGridProbability_isSupported (t : ℝ≥0) (n : ℕ)
    (p : ProbabilityMeasure (Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB)) :
    (moranMixedGridProbability hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma t n p :
      Measure (Fin KA × Fin KB → ℝ)) (gameteSimplex KA KB) = 1 := by
  let M := n + moranOffset thetaA thetaB rho sigma
  let C := moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let Q := mixLaw C (fun v => (p : Measure _).real {v})
  let : IsProbabilityMeasure Q := isProbabilityMeasure_mixLaw C
    (fun _ => ENNReal.toReal_nonneg) (finite_probability_real_mass_sum p)
  let k := ⌈(M : ℝ)^2 * (t : ℝ)⌉₊
  let F (w : ℕ → Fin M → Fin KA × Fin KB) := moranFreq M (w k)
  have hF : Measurable F := (measurable_of_finite (moranFreq M)).comp (measurable_pi_apply k)
  change Q.map F (gameteSimplex KA KB) = 1
  rw [Measure.map_apply hF isCompact_gameteSimplex.isClosed.measurableSet]
  have hPre : F ⁻¹' gameteSimplex KA KB = univ := by
    apply Set.eq_univ_of_forall
    intro w
    exact moranFreq_mem_gameteSimplex (moranOffset_pos thetaA thetaB rho sigma n) _
  rw [hPre, measure_univ]

end Rhone.Coalescent
