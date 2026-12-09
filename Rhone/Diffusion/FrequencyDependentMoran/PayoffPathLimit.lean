/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffPathLaw
public import Rhone.Diffusion.FrequencyDependentMoran.PayoffDrift
public import Rhone.Diffusion.FrequencyDependentMoran.PayoffGeneratorLimit
public import Rhone.Diffusion.ChainPathLimitDrift
public import Rhone.Diffusion.Polynomial.PureDriftMartingaleProblem

/-!
# Whole-path convergence of admissible payoff Moran chains -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

/-- Source: traulsen2005, “eq. (10) and time convention before eq. (8)”; traulsen2005, p. 2. -/
theorem moranPayoffPathLaw_tendsto_adjustedODE
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d)
    (i : ∀ N : ℕ, Fin (N + 1)) {x₀ : ℝ}
    (hi : Tendsto (fun N => moranFrequency N (i N)) atTop (𝓝 x₀)) :
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0,
        γ t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ),
          moranAdjustedDrift w a b c d (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0,
          η t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ),
            moranAdjustedDrift w a b c d (η u.toNNReal)) → η = γ) ∧
      Tendsto (fun N => moranPayoffPathLaw w a b c d h N (i N)) atTop
        (𝓝 (⟨Measure.dirac γ, inferInstance⟩ :
          ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  let C := fun N => moranPayoffChain w a b c d h N
  let b₀ := moranAdjustedDrift w a b c d
  have hreg := moranAdjustedDrift_regular h
  obtain ⟨K, hLip⟩ := hreg.2
  have hclock : moranUpdateClock =ᶠ[atTop] (fun N : ℕ => (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [moranUpdateClock, max_eq_left hN]
  have hτ : Tendsto moranUpdateClock atTop atTop :=
    tendsto_natCast_atTop_atTop.congr' hclock.symm
  let e : ℕ → ℝ := fun N => 1 / (N : ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hβ : ∀ᶠ N in atTop, ∀ z,
      |(C N).expect (moranFrequency N) z - moranFrequency N z| ≤ 1 / moranUpdateClock N := by
    filter_upwards [eventually_ge_atTop 3, hclock] with N hN hτN z
    rw [hτN]
    exact (moranPayoff_moment_bounds h hN z).1
  have hv : ∀ᶠ N in atTop, ∀ z,
      (C N).expect (fun j => (moranFrequency N j - moranFrequency N z) ^ 2) z ≤
        1 / moranUpdateClock N := by
    filter_upwards [eventually_ge_atTop 3, hclock] with N hN hτN z
    rw [hτN]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hpow : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hNreal (by norm_num : 1 ≤ 2)
    exact (moranPayoff_moment_bounds h hN z).2.1.trans
      (one_div_le_one_div_of_le hNpos hpow)
  have hq : ∀ᶠ N in atTop, ∀ z,
      (C N).expect (fun j => (moranFrequency N j - moranFrequency N z) ^ 4) z ≤
        e N / moranUpdateClock N := by
    filter_upwards [eventually_ge_atTop 3, hclock] with N hN hτN z
    rw [hτN]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    calc
      _ ≤ 1 / (N : ℝ) ^ 4 := (moranPayoff_moment_bounds h hN z).2.2
      _ ≤ 1 / (N : ℝ) ^ 2 := one_div_le_one_div_of_le (pow_pos hNpos _)
        (pow_le_pow_right₀ hNreal (by norm_num : 2 ≤ 4))
      _ = e N / (N : ℝ) := by dsimp [e]; ring
  have hA := moranPayoff_generatorLimit h
  have hD : ∀ f ∈ polynomialFunctions, Continuous f ∧ Continuous (fun z => b₀ z * deriv f z) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    convert hreg.1.mul p.derivative.continuous using 1
    funext z
    rw [Polynomial.deriv]
    rfl
  obtain ⟨P, hP⟩ := exists_isMartingaleSolution_of_chains_of_drift C moranFrequency
    moranUpdateClock i moranFrequency_mem_Icc hτ 1 e hβ hv hq he hA hD hi
  have := hP.isProbabilityMeasure
  obtain ⟨γ, hγ, hγmem⟩ := ((hP.ae_integral_eq_of_pure_drift hreg.1).and hP.mem).exists
  have hder (η : C(ℝ≥0, ℝ))
      (hη : ∀ t : ℝ≥0, η t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal))
      (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => η v.toNNReal) (b₀ (η u.toNNReal)) (Ici u) u := by
    have hc : Continuous fun v : ℝ => b₀ (η v.toNNReal) :=
      hreg.1.comp (η.continuous.comp continuous_real_toNNReal)
    have ht := (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0 : ℝ) u)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x₀
    refine ht.hasDerivWithinAt.congr_of_mem (fun v hv => ?_) le_rfl
    have hv0 : 0 ≤ v := hu.trans hv
    simpa only [Real.coe_toNNReal _ hv0] using hη v.toNNReal
  have huniq (η : C(ℝ≥0, ℝ))
      (hηmem : ∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1)
      (hη : ∀ t : ℝ≥0, η t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal)) :
      η = γ := by
    ext t
    have hη0 : η 0 = x₀ := by simpa using hη 0
    have hγ0 : γ 0 = x₀ := by simpa using hγ 0
    have hh := dist_le_of_trajectories_ODE_of_mem
      (v := fun (_ : ℝ) (z : ℝ) => b₀ z) (s := fun _ => Icc (0 : ℝ) 1)
      (f := fun v : ℝ => η v.toNNReal) (g := fun v : ℝ => γ v.toNNReal)
      (a := (0 : ℝ)) (b := (t : ℝ)) (K := K) (δ := (0 : ℝ))
      (fun _ _ => hLip) (η.continuous.comp continuous_real_toNNReal).continuousOn
      (fun u hu => hder η hη u hu.1) (fun _ _ => hηmem _)
      (γ.continuous.comp continuous_real_toNNReal).continuousOn
      (fun u hu => hder γ hγ u hu.1) (fun _ _ => hγmem _)
      (by simp [hη0, hγ0]) (t : ℝ) ⟨t.2, le_rfl⟩
    exact dist_le_zero.mp (by simpa using hh)
  have hPae : ∀ᵐ η ∂P, η = γ := by
    filter_upwards [hP.ae_integral_eq_of_pure_drift hreg.1, hP.mem] with η hη hm
    exact huniq η hm hη
  have hdirac : P = Measure.dirac γ := by
    calc
      P = P.map (fun η => η) := Measure.map_id'.symm
      _ = P.map (fun _ => γ) := Measure.map_congr hPae
      _ = Measure.dirac γ := by simp
  refine ⟨γ, hγmem, hγ, huniq, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  have ht := tendsto_integral_of_chains_of_drift C moranFrequency moranUpdateClock i
    moranFrequency_mem_Icc hτ 1 e hβ hv hq he hA hD hi hP
    (fun Q hQ => IsMartingaleSolution.unique_of_pure_drift hreg.1 K hLip hQ hP) F
  change Tendsto (fun N => ∫ η, F η ∂(chainPathLaw (C N) (moranFrequency N)
    (moranUpdateClock N) (i N) : Measure C(ℝ≥0, ℝ))) atTop
      (𝓝 (∫ η, F η ∂Measure.dirac γ))
  simp_rw [integral_chainPathLaw _ _ _ _ F.continuous]
  simpa only [hdirac] using ht

end Rhone.Diffusion
