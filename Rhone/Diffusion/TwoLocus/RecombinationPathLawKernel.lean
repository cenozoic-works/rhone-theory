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
public import Rhone.Diffusion.ParametricFiniteChainPathLaw
public import Mathlib.MeasureTheory.Function.Floor

/-! # Two-locus laws measurable in recombination and initial state. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set MarkovChain Probability
open scoped NNReal BoundedContinuousFunction

theorem twoLocus_recombination_pathLaw_kernel_exists
    {KA KB : ℕ} {thetaA thetaB : ℝ}
    (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 : Fin KA) (sigma : ℝ)
    : ∃ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex KA KB)
        C(ℝ≥0, Fin KA × Fin KB → ℝ),
      ∀ rho : ℝ≥0, ∀ x0 : gameteSimplex KA KB,
      IsProbabilityMeasure (K (rho, x0)) ∧
      (∀ᵐ w ∂K (rho, x0), w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂K (rho, x0), ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB (rho : ℝ) piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂K (rho, x0)) = 0) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let K := gameteSimplex KA KB
  let A := ℝ≥0 × K
  by_cases hK : Nonempty K
  swap
  · refine ⟨0, ?_⟩
    intro rho x
    exact (hK ⟨x⟩).elim
  let : Nonempty K := hK
  have hG : Nonempty G := by
    by_contra hG
    let : IsEmpty G := not_nonempty_iff.mp hG
    have hs : (∑ g : G, ((Classical.choice hK : K) : G → ℝ) g) = 1 :=
      (Classical.choice hK).property.2
    simp at hs
  let : Nonempty G := hG
  choose law hLaw using fun a : A => twoLocus_fixedStart_martingaleLaw_exists
    hThetaA hThetaB a.1.property hPiA0 hPiB0 hPiA hPiB i0 sigma a.2
  let nu : A → ProbabilityMeasure E := fun a => ⟨law a, (hLaw a).1⟩
  have hCost (n b : ℕ) (v : Fin (n + b) → G) :
      Measurable (fun x : K => dist (moranFreq (n + b) v) (x : G → ℝ)) :=
    measurable_const.dist measurable_subtype_coe
  choose zgrid hzMeas hzMin using fun n b => exists_measurable_finite_cost_minimizer
    (fun (x : K) (v : Fin (n + b) → G) => dist (moranFreq (n + b) v) (x : G → ℝ))
      (hCost n b)
  let offset : A → ℕ := fun a => moranOffset thetaA thetaB a.1 sigma
  have hOffset : Measurable offset := by
    dsimp [offset, moranOffset]
    exact (Nat.measurable_ceil.comp
      ((measurable_const.add measurable_const).add
        (measurable_subtype_coe.comp measurable_fst) |>.add measurable_const)).add_const 1
  let pureLaw (n : ℕ) (rho : ℝ≥0)
      (v : Fin (n + moranOffset thetaA thetaB rho sigma) → G) : ProbabilityMeasure E :=
    vecLaw (moranChain hThetaA hThetaB rho.property hPiA0 hPiB0 hPiA hPiB i0 sigma n)
      (moranFreq _) (((n + moranOffset thetaA thetaB rho sigma : ℕ) : ℝ) ^ 2)
      (π := fun w => @ite ℝ (w = v) (Fintype.decidablePiFintype w v) 1 0)
      (by intro w; split_ifs <;> norm_num)
      (Fintype.sum_ite_eq' v (fun _ => (1 : ℝ)))
  let mu (n : ℕ) (a : A) : ProbabilityMeasure E :=
    pureLaw n a.1 (zgrid n (offset a) a.2)
  have hMuMeas (n : ℕ) : Measurable (fun a : A => (mu n a : Measure E)) := by
    let fiber (b : ℕ) := {a : A | offset a = b}
    have hFiber (b : ℕ) : MeasurableSet (fiber b) :=
      hOffset (measurableSet_singleton b)
    have hRestrict (b : ℕ) :
        Measurable (fun a : fiber b => (mu n a.1 : Measure E)) := by
      have hN (a : fiber b) : 0 < n + b := by
        rw [← a.property]
        exact moranOffset_pos thetaA thetaB a.1.1 sigma n
      have hBound (a : fiber b) : thetaA + thetaB + (a.1.1 : ℝ) + |sigma| ≤
          ((n + b : ℕ) : ℝ) := by
        simpa only [show moranOffset thetaA thetaB a.1.1 sigma = b from a.property] using
          le_moranOffset thetaA thetaB a.1.1 sigma n
      let Cb : fiber b → FinChain (Fin (n + b) → G) := fun a => {
        P := moranKernel (n + b) (fun v => moranRate thetaA thetaB a.1.1 piA piB i0 sigma
          (n + b) (moranFreq _ v))
        nonneg := by
          intro v v'
          simp only [moranKernel]
          refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun g _ =>
            mul_nonneg (mul_nonneg (by positivity) ?_) ?_
          · exact moranRate_nonneg hThetaA hThetaB a.1.1.property hPiA0 hPiB0 i0 sigma
              (hBound a) (hN a) (moranFreq_mem_gameteSimplex (hN a) v) g
          · split_ifs <;> norm_num
        row_sum := by
          intro v
          have h := sum_moranKernel_mul (n + b)
            (fun v => moranRate thetaA thetaB a.1.1 piA piB i0 sigma (n + b) (moranFreq _ v))
            (fun _ => 1) v
          simp only [mul_one] at h
          rw [h]
          simp only [← Finset.mul_sum, sum_moranRate thetaA thetaB a.1.1 hPiA hPiB i0 sigma _
            (moranFreq_mem_gameteSimplex (hN a) v).2, mul_one, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hN a).ne') }
      have hCb (v v' : Fin (n + b) → G) : Measurable (fun a => (Cb a).P v v') := by
        have hRhoMeas : Measurable (fun a : fiber b => (a.1.1 : ℝ)) :=
          measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
        have hDrift (g : G) : Measurable (fun a : fiber b =>
            eval (moranFreq (n + b) v)
              (twoLocusDrift thetaA thetaB a.1.1 piA piB i0 sigma g)) := by
          simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X]
          exact ((measurable_const.add measurable_const).add
            (hRhoMeas.mul measurable_const)).add measurable_const
        dsimp [Cb, moranKernel, moranRate]
        exact Finset.univ.measurable_sum fun k _ => Finset.univ.measurable_sum fun g _ =>
          (measurable_const.mul (measurable_const.add
            (measurable_const.mul (hDrift g)))).mul measurable_const
      have hz : Measurable (fun a : fiber b => zgrid n b a.1.2) :=
        (hzMeas n b).comp (measurable_snd.comp measurable_subtype_coe)
      have hPath := finiteChain_pathLaw_measurable_parameters Cb hCb
        (fun a => zgrid n b a.1.2) hz
      have hMap : Measurable (fun a : fiber b =>
          ((Cb a).pathLaw (zgrid n b a.1.2)).map
            (fun w => vecPath (((n + b : ℕ) : ℝ) ^ 2)
              (fun k => moranFreq (n + b) (w k)))) :=
        (Measure.measurable_map _ (measurable_vecPath _ _)).comp hPath
      have hEq (a : fiber b) : (mu n a.1 : Measure E) =
          ((Cb a).pathLaw (zgrid n b a.1.2)).map
            (fun w => vecPath (((n + b : ℕ) : ℝ) ^ 2)
              (fun k => moranFreq (n + b) (w k))) := by
        rcases a with ⟨a, ha⟩
        dsimp [fiber, offset] at ha
        subst b
        change (mixLaw _ _).map _ = _
        congr 1
        change mixLaw
          (moranChain hThetaA hThetaB a.1.property hPiA0 hPiB0 hPiA hPiB i0 sigma n)
          (fun w => @ite ℝ (w = zgrid n (offset a) a.2)
            (Fintype.decidablePiFintype w (zgrid n (offset a) a.2)) 1 0) =
          (moranChain hThetaA hThetaB a.1.property hPiA0 hPiB0 hPiA hPiB i0 sigma n).pathLaw
            (zgrid n (offset a) a.2)
        unfold mixLaw
        simp_rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero,
          ite_smul, one_smul, zero_smul]
        exact @Fintype.sum_ite_eq' _ (Measure (ℕ → Fin (n + offset a) → G)) _ _
          (Classical.decEq _) (zgrid n (offset a) a.2)
          (fun v =>
            (moranChain hThetaA hThetaB a.1.property hPiA0 hPiB0 hPiA hPiB i0 sigma n).pathLaw v)
      have hFun : (fun a : fiber b => (mu n a.1 : Measure E)) = _ := funext hEq
      rw [hFun]
      exact hMap
    intro B hB
    have hpre : (fun a : A => (mu n a : Measure E)) ⁻¹' B =
        ⋃ b : ℕ, Subtype.val '' ((fun a : fiber b => (mu n a.1 : Measure E)) ⁻¹' B) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ha => ⟨offset a, rfl, ha⟩, fun ⟨b, _, ha⟩ => ha⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun b => (hFiber b).subtype_image (hRestrict b hB)
  have hConverge (a : A) : Tendsto (fun n => mu n a) atTop
      (nhds (X := ProbabilityMeasure E) (nu a)) := by
    rcases a with ⟨rho, x⟩
    let hRho : (0 : ℝ) ≤ rho := rho.property
    let M : ℕ → ℕ := fun n => n + moranOffset thetaA thetaB rho sigma
    let Cn := fun n => moranChain hThetaA hThetaB hRho hPiA0 hPiB0 hPiA hPiB i0 sigma n
    let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => moranFreq (M n)
    let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
    let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
    let e : ℕ → ℝ := fun n => (tau n)⁻¹
    let z := fun n => zgrid n (moranOffset thetaA thetaB rho sigma)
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
    obtain ⟨omega,hApprox⟩ := gameteSimplex_exists_moranFreq_tendsto x
    let z0 := fun n => z n x
    let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => if v = z0 n then 1 else 0
    have hpi0 : ∀ n v, 0 ≤ pi n v := by intros; dsimp [pi]; split_ifs <;> norm_num
    have hpi1 : ∀ n, ∑ v, pi n v = 1 := by
      intro n
      exact Fintype.sum_ite_eq' (z0 n) (fun _ => (1 : ℝ))
    let mu0 : ℕ → ProbabilityMeasure E := fun n => mu n (rho, x)
    have hTight := isTightMeasureSet_vecLaw Cn Y tau hpi0 hpi1 hYcube hTau c e
      hBeta hSecond hFourth he
    have hMu0 (n : ℕ) : mu0 n = vecLaw (Cn n) (Y n) (tau n) (hpi0 n) (hpi1 n) := by
      rfl
    have hCompact : IsCompact (closure (range mu0)) := by
      simp_rw [show mu0 = (fun n => vecLaw (Cn n) (Y n) (tau n) (hpi0 n) (hpi1 n))
        from funext hMu0]
      exact isCompact_closure_of_isTightMeasureSet hTight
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
      rw [hMu0 n, integral_vecLaw]
      simp [z0, pi]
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
      apply squeeze_zero (fun n => dist_nonneg)
        (fun n => hzMin n (moranOffset thetaA thetaB rho sigma) x (omega (M n)))
      simpa only [dist_self] using
        hRef.dist (tendsto_const_nhds (x := (x : G → ℝ)))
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
    have hEq : P = nu (rho, x) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact twoLocus_polynomialDiffusionLaw_unique hLawQ (hLaw (rho, x))
    refine ⟨phi,?_⟩
    rw [hEq] at hWeak
    simpa only [psi,Function.comp_apply] using hWeak
  let Kn (n : ℕ) : ProbabilityTheory.Kernel A E :=
    ⟨fun a => (mu n a : Measure E), hMuMeas n⟩
  have hKn : ∀ n a, IsProbabilityMeasure (Kn n a) := by
    intro n a
    change IsProbabilityMeasure (mu n a : Measure E)
    infer_instance
  have hMeas : Measurable (fun a => (nu a : Measure E)) :=
    pathLawKernel_measurable_of_pointwise_weak_limit Kn hKn nu (by
      intro a
      change Tendsto (fun n => mu n a) atTop (nhds (X := ProbabilityMeasure E) (nu a))
      exact hConverge a)
  refine ⟨⟨fun a => (nu a : Measure E), hMeas⟩, ?_⟩
  intro rho x
  exact hLaw (rho, x)

end Rhone.Diffusion
