/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Rhone.Diffusion.TwoLocus.FixedStart
public import Rhone.Diffusion.TwoLocus.PathLawUniqueness
public import Rhone.Diffusion.PathSpace.WeakLimitKernelMeasurability
public import Rhone.Diffusion.PathSpace.MeasurableFiniteMinimum
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Measurable full two-locus laws for deterministic simplex starts. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set MarkovChain Probability
open scoped NNReal BoundedContinuousFunction

noncomputable def moranScaledPathProbability
    {KA KB : ℕ} {thetaA thetaB rho : ℝ}
    (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB) (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 : Fin KA) (sigma : ℝ) (n : ℕ)
    (v : Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB) :
    ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ) := by
  classical
  exact vecLaw (moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n)
    (moranFreq _) (((n + moranOffset thetaA thetaB rho sigma : ℕ) : ℝ) ^ 2)
    (π := fun w => if w = v then 1 else 0)
    (by intro w; split_ifs <;> norm_num)
    (Fintype.sum_ite_eq' v (fun _ => (1 : ℝ)))

theorem twoLocus_fixedStart_pathLaw_kernel_with_weak_approximation
    {KA KB : ℕ} {thetaA thetaB rho : ℝ}
    (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB) (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 : Fin KA) (sigma : ℝ)
    : ∃ (K : ProbabilityTheory.Kernel (gameteSimplex KA KB)
        C(ℝ≥0, Fin KA × Fin KB → ℝ))
      (hK : ∀ x0 : gameteSimplex KA KB,
      IsProbabilityMeasure (K x0) ∧
      (∀ᵐ w ∂K x0, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂K x0, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂K x0) = 0)),
      ∃ z : ∀ n, gameteSimplex KA KB →
          Fin (n + moranOffset thetaA thetaB rho sigma) → Fin KA × Fin KB,
        ∀ x, Tendsto (fun n => moranScaledPathProbability hThetaA hThetaB hRho hPiA0 hPiB0
          hPiA hPiB i0 sigma n (z n x)) atTop (𝓝 ⟨K x, (hK x).1⟩) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let K := gameteSimplex KA KB
  let M : ℕ → ℕ := fun n => n + moranOffset thetaA thetaB rho sigma
  let Cn := fun n => moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ :=
    fun n => moranFreq (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  let e : ℕ → ℝ := fun n => (tau n)⁻¹
  by_cases hK : Nonempty K
  swap
  · refine ⟨0, (fun x => (hK ⟨x⟩).elim), (fun _ x => (hK ⟨x⟩).elim), ?_⟩
    intro x
    exact (hK ⟨x⟩).elim
  let : Nonempty K := hK
  have hG : Nonempty G := by
    by_contra hG
    let : IsEmpty G := not_nonempty_iff.mp hG
    have hs : (∑ g : G, ((Classical.choice hK : K) : G → ℝ) g) = 1 :=
      (Classical.choice hK).property.2
    simp at hs
  let : Nonempty G := hG
  choose law hLaw using fun x : K => twoLocus_fixedStart_martingaleLaw_exists
    hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma x
  let nu : K → ProbabilityMeasure E := fun x => ⟨law x,(hLaw x).1⟩
  have hCost (n : ℕ) (v : Fin (M n) → G) :
      Measurable (fun x : K => dist (Y n v) (x : G → ℝ)) :=
    measurable_const.dist measurable_subtype_coe
  choose z hzMeas hzMin using fun n => exists_measurable_finite_cost_minimizer
    (fun (x : K) (v : Fin (M n) → G) => dist (Y n v) (x : G → ℝ)) (hCost n)
  let pureLaw (n : ℕ) (v : Fin (M n) → G) : ProbabilityMeasure E :=
    vecLaw (Cn n) (Y n) (tau n) (π := fun w => if w = v then 1 else 0)
      (by intro w; split_ifs <;> norm_num)
      (Fintype.sum_ite_eq' v (fun _ => (1 : ℝ)))
  let mu (n : ℕ) (x : K) : ProbabilityMeasure E := pureLaw n (z n x)
  have hMuMeas (n : ℕ) : Measurable (fun x : K => (mu n x : Measure E)) :=
    (measurable_of_countable (f := fun v : Fin (M n) → G =>
      (pureLaw n v : Measure E))).comp (hzMeas n)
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
  have hConverge (x : K) : Tendsto (fun n => mu n x) atTop
      (nhds (X := ProbabilityMeasure E) (nu x)) := by
    obtain ⟨omega,hApprox⟩ := gameteSimplex_exists_moranFreq_tendsto x
    let z0 := fun n => z n x
    let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => if v = z0 n then 1 else 0
    have hpi0 : ∀ n v, 0 ≤ pi n v := by intros; dsimp [pi]; split_ifs <;> norm_num
    have hpi1 : ∀ n, ∑ v, pi n v = 1 := by
      intro n
      exact Fintype.sum_ite_eq' (z0 n) (fun _ => (1 : ℝ))
    let mu0 : ℕ → ProbabilityMeasure E := fun n => mu n x
    have hTight := isTightMeasureSet_vecLaw Cn Y tau hpi0 hpi1 hYcube hTau c e
      hBeta hSecond hFourth he
    have hCompact : IsCompact (closure (range mu0)) :=
      isCompact_closure_of_isTightMeasureSet hTight
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨P, _, phi, hPhi, hWeak⟩ := hCompact.tendsto_subseq
      (fun n => subset_closure (mem_range_self (ns n)))
    let psi : ℕ → ℕ := ns ∘ phi
    have hPsi : Tendsto psi atTop atTop := hns.comp hPhi.tendsto_atTop
    change Tendsto (fun n => mu0 (psi n)) atTop (𝓝 P) at hWeak
    have hCluster : MapClusterPt P atTop mu0 :=
      (hWeak.mapClusterPt).of_comp hPsi
    have hIntegral (n : ℕ) (Phi : E →ᵇ ℝ) :
        (∫ w, Phi w ∂(mu0 n : Measure E)) =
          ∫ a, Phi (vecPath (tau n) fun k => Y n (a k)) ∂(Cn n).pathLaw (z0 n) := by
      rw [integral_vecLaw]
      simp [z0]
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
    have hMass : (P : Measure E) EK = 1 := by
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hEK
      have hconst : (atTop.limsup fun n => (mu0 (psi n) : Measure E) EK) = 1 := by
        simp only [hFiniteMass]
        exact limsup_const 1
      rw [hconst] at hp
      exact one_le_prob_iff.mp hp
    have hSupport : ∀ᵐ w ∂(P : Measure E), ∀ t : ℝ≥0, w t ∈ K :=
      (mem_ae_iff_prob_eq_one hEK.measurableSet).mpr hMass
    have hInitialFinite (n : ℕ) : (mu0 n).map (fun w : E => w 0) =
        diracProba (Y n (z0 n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      have hMix : mixLaw (Cn n) (pi n) = (Cn n).pathLaw (z0 n) := by
        unfold mixLaw
        convert Fintype.sum_ite_eq' (z0 n) (fun v => (Cn n).pathLaw v) using 1
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v = z0 n <;> simp [pi, hv]
      change (((mixLaw (Cn n) (pi n)).map
        (fun a => vecPath (tau n) fun k => Y n (a k))).map (fun w : E => w 0)) = _
      rw [hMix, Measure.map_map (continuous_eval_const 0).measurable
        (measurable_vecPath (Y n) (tau n))]
      have hae : (fun a => (vecPath (tau n) fun k => Y n (a k)) 0) =ᵐ[(Cn n).pathLaw (z0 n)]
          fun _ => Y n (z0 n) := by
        filter_upwards [(Cn n).ae_eval_zero (z0 n)] with a ha
        ext g
        simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
          interpolate_of_nonpos _ le_rfl, ha]
      change ((Cn n).pathLaw (z0 n)).map
        (fun a => (vecPath (tau n) fun k => Y n (a k)) 0) = _
      rw [Measure.map_congr hae, Measure.map_const]
      simp [diracProba]
    have hInitialSeq : Tendsto (fun n => Y n (z0 n)) atTop
        (𝓝 (x : G → ℝ)) := by
      have hRef : Tendsto (fun n => Y n (omega (M n))) atTop
          (𝓝 (x : G → ℝ)) := hApprox.comp (tendsto_add_atTop_nat _)
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero (fun n => dist_nonneg) (fun n => hzMin n x (omega (M n)))
      simpa only [dist_self] using hRef.dist (tendsto_const_nhds (x := (x : G → ℝ)))
    have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (mu0 ∘ psi) P hWeak (continuous_eval_const (0 : ℝ≥0))
    have hDirac : Tendsto (fun n => (mu0 (psi n)).map (fun w : E => w 0)) atTop
        (𝓝 (diracProba (x : G → ℝ))) := by
      simp_rw [hInitialFinite]
      exact (continuous_diracProba.tendsto _).comp (hInitialSeq.comp hPsi)
    have hInitial := tendsto_nhds_unique hPush hDirac
    have hStart : ∀ᵐ w ∂(P : Measure E), w 0 = (x : G → ℝ) := by
      have hAE : ∀ᵐ v ∂(P.map (fun w : E => w 0) : Measure (G → ℝ)),
          v = (x : G → ℝ) := by
        rw [hInitial]
        exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
      exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hAE
    have hLawQ :
        IsProbabilityMeasure (P : Measure E) ∧
        (∀ᵐ w ∂(P : Measure E), w 0 = (x : Fin KA × Fin KB → ℝ)) ∧
        (∀ᵐ w ∂(P : Measure E), ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
        (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
            (∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
                (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
                h (fun j => w (r j)) ∂(P : Measure E)) = 0) := by
      refine ⟨inferInstance,hStart,hSupport,?_⟩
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
        rw [hIntegral]
        change |∫ a, vecTest (fun v : G → ℝ => eval v f) AF s t r h
          (vecPath (tau n) fun j => Y n (a j)) ∂(Cn n).pathLaw (z0 n)| ≤ _
        simpa only [mul_assoc] using hn (z0 n)
      have hDefect := integral_eq_zero_of_mapClusterPt hCluster (vecTestBCF hF hAF s t r h) hZero
      rw [← hDefect]
      apply integral_congr_ae
      filter_upwards [hSupport] with w hw
      have hClamp : ∀ u : ℝ≥0, clampVec (w u) = w u :=
        fun u => clampVec_of_mem (hKcube (hw u))
      change _ = vecTest (fun v : G → ℝ => eval v f) AF s t r h w
      simp only [vecTest, hClamp, AF]
    have hEq : P = nu x := by
      apply ProbabilityMeasure.toMeasure_injective
      exact twoLocus_polynomialDiffusionLaw_unique hLawQ (hLaw x)
    refine ⟨phi,?_⟩
    rw [hEq] at hWeak
    simpa only [psi,Function.comp_apply] using hWeak
  let Kn (n : ℕ) : ProbabilityTheory.Kernel K E :=
    ⟨fun x => (mu n x : Measure E),hMuMeas n⟩
  have hKn : ∀ n x, IsProbabilityMeasure (Kn n x) := by
    intro n x
    change IsProbabilityMeasure (mu n x : Measure E)
    infer_instance
  have hMeas : Measurable (fun x => (nu x : Measure E)) :=
    pathLawKernel_measurable_of_pointwise_weak_limit Kn hKn nu (by
      intro x
      change Tendsto (fun n => mu n x) atTop (nhds (X := ProbabilityMeasure E) (nu x))
      exact hConverge x)
  refine ⟨⟨fun x => (nu x : Measure E), hMeas⟩, hLaw, z, ?_⟩
  intro x
  exact hConverge x

theorem twoLocus_fixedStart_pathLaw_kernel_exists
    {KA KB : ℕ} {thetaA thetaB rho : ℝ}
    (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB) (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 : Fin KA) (sigma : ℝ)
    : ∃ K : ProbabilityTheory.Kernel (gameteSimplex KA KB)
        C(ℝ≥0, Fin KA × Fin KB → ℝ),
      ∀ x0 : gameteSimplex KA KB,
      IsProbabilityMeasure (K x0) ∧
      (∀ᵐ w ∂K x0, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂K x0, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂K x0) = 0) := by
  obtain ⟨K, hK, _, _⟩ := twoLocus_fixedStart_pathLaw_kernel_with_weak_approximation
    hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma
  exact ⟨K, hK⟩

end Rhone.Diffusion
