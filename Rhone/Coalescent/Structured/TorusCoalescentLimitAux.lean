/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.TorusFourierGreen
public import Rhone.Coalescent.KingmanPartition
public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD
public import Rhone.MarkovChain.PathConvergence.SkorokhodMismatchLaw
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity

/-! # Kingman coalescent scaling limit on the 2D discrete torus (first part) -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory Rhone.MarkovChain NormedSpace
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal Polynomial Matrix

section LaplaceInversion

private theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) = a⁻¹ := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * u) * (-a)) u :=
      h1.exp
    have h3 := h2.const_mul (-a⁻¹)
    convert h3 using 1
    field_simp [ha.ne']
  have hcont : ContinuousOn (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) (Set.Ici 0) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hcw : ContinuousWithinAt (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) (Set.Ici 0) 0 :=
    hcont.continuousWithinAt le_rfl
  have htendInf : Tendsto (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot := by
      have hpos : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop ha tendsto_id
      have hcomp : (fun x : ℝ => -a * x) = Neg.neg ∘ (fun x : ℝ => a * x) := by
        funext x; simp [neg_mul]
      rw [hcomp]
      exact Filter.tendsto_neg_atTop_atBot.comp hpos
    have h2 : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-a⁻¹)
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcw (fun u hu => hderiv u hu)
      (fun u _ => (Real.exp_pos _).le) htendInf
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcw (fun u hu => hderiv u hu) hint htendInf
  simpa using hval

private theorem integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Set.Ioi 0) := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have h2 := h1.exp.const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha.ne']
  have hcont : ContinuousOn (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) (Set.Ici 0) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have htendInf : Tendsto (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot := by
      have hpos : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop ha tendsto_id
      have hcomp : (fun x : ℝ => -a * x) = Neg.neg ∘ (fun x : ℝ => a * x) := by
        funext x; simp [neg_mul]
      rw [hcomp]
      exact Filter.tendsto_neg_atTop_atBot.comp hpos
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-a⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt le_rfl) (fun u hu => hderiv u hu)
    (fun u _ => (Real.exp_pos _).le) htendInf

private theorem integral_Ioi_exp_neg_mul_one_sub {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), a * Real.exp (-a * u) * (1 - Real.exp (-u)) = 1 / (1 + a) := by
  have heq : (fun u : ℝ => a * Real.exp (-a * u) * (1 - Real.exp (-u))) =
      fun u => a * Real.exp (-a * u) - a * Real.exp (-(a + 1) * u) := by
    funext u
    have hexp : Real.exp (-a * u) * Real.exp (-u) = Real.exp (-(a + 1) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      a * Real.exp (-a * u) * (1 - Real.exp (-u)) =
          a * Real.exp (-a * u) - a * (Real.exp (-a * u) * Real.exp (-u)) := by ring
      _ = a * Real.exp (-a * u) - a * Real.exp (-(a + 1) * u) := by rw [hexp]
  rw [heq, integral_sub ((integrableOn_Ioi_exp_neg_mul ha).const_mul a)
    ((integrableOn_Ioi_exp_neg_mul (by linarith : 0 < a + 1)).const_mul a),
    integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul ha,
    integral_Ioi_exp_neg_mul (by linarith : 0 < a + 1)]
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha.ne', ha1]
  ring

private theorem integrableOn_Ioi_exp_mul_bdd {f : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hb : ∀ u ∈ Set.Ioi (0 : ℝ), |f u| ≤ M) :
    IntegrableOn (fun u => Real.exp (-a * u) * f u) (Set.Ioi 0) := by
  have hM : 0 ≤ M := by
    have := hb 1 (by norm_num)
    exact (abs_nonneg _).trans this
  refine ((integrableOn_Ioi_exp_neg_mul ha).const_mul M).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-a * u) * |f u| ≤ Real.exp (-a * u) * M :=
      mul_le_mul_of_nonneg_left (hb u hu) (Real.exp_pos _).le
    _ = M * Real.exp (-a * u) := mul_comm _ _

private theorem tent_integral_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    let tent (x : ℝ) : ℝ :=
      max 0 (min ((x - a) / ((b - a) / 2)) ((b - x) / ((b - a) / 2)))
    0 < ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * tent (Real.exp (-u)) := by
  intro tent
  set h : ℝ := (b - a) / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have hcont : Continuous tent := by
    dsimp [tent]
    fun_prop
  have hnn : ∀ u, 0 ≤ Real.exp (-u) * tent (Real.exp (-u)) := fun u =>
    mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hle1 : ∀ u, tent u ≤ 1 := by
    intro x
    dsimp [tent]
    refine max_le zero_le_one ?_
    by_cases hx : x ≤ (a + b) / 2
    · exact (min_le_left _ _).trans ((div_le_one hh).2 (by dsimp [h]; linarith))
    · exact (min_le_right _ _).trans ((div_le_one hh).2 (by dsimp [h]; linarith))
  have hint : IntegrableOn (fun u => Real.exp (-u) * tent (Real.exp (-u))) (Set.Ioi 0) := by
    have h1 : (fun u => Real.exp (-u) * tent (Real.exp (-u))) =
        fun u => Real.exp (-(1 : ℝ) * u) * tent (Real.exp (-u)) := by
      funext u; simp
    rw [h1]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      (hcont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      (fun u _ => by rw [abs_of_nonneg (le_max_left _ _)]; exact hle1 _)
  set m : ℝ := (a + b) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hm_lt1 : m < 1 := by dsimp [m]; linarith
  set u0 : ℝ := -Real.log m
  have hu0_pos : 0 < u0 := by
    dsimp [u0]
    have := Real.log_neg hm_pos hm_lt1
    linarith
  have hexp_u0 : Real.exp (-u0) = m := by
    dsimp [u0]
    rw [neg_neg, Real.exp_log hm_pos]
  have htent_m : tent m = 1 := by
    dsimp [tent, m]
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    have h1 : ((a + b) / 2 - a) / ((b - a) / 2) = 1 := by field_simp [hba]; ring
    have h2 : (b - (a + b) / 2) / ((b - a) / 2) = 1 := by field_simp [hba]; ring
    rw [h1, h2, min_self, max_eq_right zero_le_one]
  set g : ℝ → ℝ := fun u => Real.exp (-u) * tent (Real.exp (-u))
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (Real.continuous_exp.comp continuous_neg).mul
      (hcont.comp (Real.continuous_exp.comp continuous_neg))
  have hg_u0 : 0 < g u0 := by
    dsimp [g]
    rw [hexp_u0, htent_m, mul_one]
    exact hm_pos
  have hopen : IsOpen {u : ℝ | 0 < u ∧ g u0 / 2 < g u} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const hg_cont)
  have hu0_mem : u0 ∈ {u : ℝ | 0 < u ∧ g u0 / 2 < g u} := ⟨hu0_pos, by linarith⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hopen u0 hu0_mem
  set I : Set ℝ := Set.Ioo (u0 - r / 2) (u0 + r / 2)
  have hI_sub : I ⊆ Set.Ioi 0 := fun u hu => by
    have hmem : u ∈ Metric.ball u0 r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    exact (hball hmem).1
  have hI_gt : ∀ u ∈ I, g u0 / 2 ≤ g u := fun u hu => by
    have hmem : u ∈ Metric.ball u0 r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    exact (hball hmem).2.le
  have hI_int : IntegrableOn (fun _ : ℝ => g u0 / 2) I :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hmono1 : ∫ u in I, (g u0 / 2) ≤ ∫ u in I, g u :=
    setIntegral_mono_on hI_int (hint.mono_set hI_sub) measurableSet_Ioo hI_gt
  have hmono2 : ∫ u in I, g u ≤ ∫ u in Set.Ioi (0 : ℝ), g u :=
    setIntegral_mono_set hint (Eventually.of_forall hnn)
      (Eventually.of_forall fun u hu => hI_sub hu)
  have hvol : ∫ u in I, (g u0 / 2) = r * (g u0 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
    have hlen : (u0 + r / 2) - (u0 - r / 2) = r := by ring
    rw [hlen, ENNReal.toReal_ofReal hr_pos.le]
  have hpos : 0 < r * (g u0 / 2) := by positivity
  linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem tendsto_cdf_of_laplace_exp
    (F : ℕ → ℝ → ℝ)
    (hmono : ∀ m, MonotoneOn (F m) (Set.Ici 0))
    (hbdd : ∀ m t, 0 ≤ t → 0 ≤ F m t ∧ F m t ≤ 1)
    (hmeas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)))
    (hlap : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun m => ∫ u in Set.Ioi (0 : ℝ),
          (k : ℝ) * Real.exp (-(k : ℝ) * u) * F m u) atTop (𝓝 (1 / (1 + (k : ℝ)))))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => F m t) atTop (𝓝 (1 - Real.exp (-t))) := by
  have hpoly : ∀ p : ℝ[X],
      Tendsto (fun m => ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * p.eval (Real.exp (-u)) * F m u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)))) := by
    intro p
    have hterm : ∀ j : ℕ,
        Tendsto (fun m => ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * F m u) atTop
          (𝓝 (∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * (1 - Real.exp (-u)))) := by
      intro j
      set k : ℕ := j + 1
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hexp : ∀ u : ℝ, Real.exp (-u) * (Real.exp (-u)) ^ j = Real.exp (-(k : ℝ) * u) := by
        intro u
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp [k]
        push_cast
        ring
      have hLHS (m : ℕ) :
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * F m u =
            (p.coeff j / (k : ℝ)) *
              ∫ u in Set.Ioi (0 : ℝ), (k : ℝ) * Real.exp (-(k : ℝ) * u) * F m u := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have h1 : Real.exp (-u) * (p.coeff j * Real.exp (-u) ^ j) * F m u =
            p.coeff j * (Real.exp (-u) * Real.exp (-u) ^ j) * F m u := by ring
        rw [h1, hexp u]
        field_simp [hkpos.ne']
      have hRHS :
          ∫ u in Set.Ioi (0 : ℝ),
              Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * (1 - Real.exp (-u)) =
            (p.coeff j / (k : ℝ)) * (1 / (1 + (k : ℝ))) := by
        rw [← integral_Ioi_exp_neg_mul_one_sub hkpos, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have h1 : Real.exp (-u) * (p.coeff j * Real.exp (-u) ^ j) * (1 - Real.exp (-u)) =
            p.coeff j * (Real.exp (-u) * Real.exp (-u) ^ j) * (1 - Real.exp (-u)) := by ring
        rw [h1, hexp u]
        field_simp [hkpos.ne']
      simp_rw [hLHS, hRHS]
      exact (hlap k hk1).const_mul (p.coeff j / (k : ℝ))
    have hsum_lim := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun j _ => hterm j
    have heval (x : ℝ) : p.eval x = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * x ^ j :=
      Polynomial.eval_eq_sum_range x
    have hint_m (m : ℕ) (j : ℕ) :
        IntegrableOn (fun u => Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * F m u)
          (Set.Ioi 0) := by
      have heq : (fun u : ℝ => Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * F m u) =
          fun u => Real.exp (-((j + 1 : ℕ) : ℝ) * u) * (p.coeff j * F m u) := by
        funext u
        rw [← Real.exp_nat_mul]
        have : Real.exp (-u) * Real.exp ((j : ℝ) * -u) = Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc
          Real.exp (-u) * (p.coeff j * Real.exp ((j : ℝ) * -u)) * F m u =
              (Real.exp (-u) * Real.exp ((j : ℝ) * -u)) * (p.coeff j * F m u) := by ring
          _ = _ := by rw [this]
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := |p.coeff j|) (by positivity)
        ((hmeas m).const_mul (p.coeff j)) fun u hu => by
          rw [abs_mul, abs_of_nonneg (hbdd m u hu.le).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hbdd m u hu.le).2
    have hint_lim (j : ℕ) :
        IntegrableOn (fun u =>
            Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * (1 - Real.exp (-u)))
          (Set.Ioi 0) := by
      have heq : (fun u : ℝ =>
          Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * (1 - Real.exp (-u))) =
          fun u => Real.exp (-((j + 1 : ℕ) : ℝ) * u) * (p.coeff j * (1 - Real.exp (-u))) := by
        funext u
        rw [← Real.exp_nat_mul]
        have : Real.exp (-u) * Real.exp ((j : ℝ) * -u) = Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc
          Real.exp (-u) * (p.coeff j * Real.exp ((j : ℝ) * -u)) * (1 - Real.exp (-u)) =
              (Real.exp (-u) * Real.exp ((j : ℝ) * -u)) * (p.coeff j * (1 - Real.exp (-u))) := by
            ring
          _ = _ := by rw [this]
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := |p.coeff j|) (by positivity)
        (continuous_const.mul (continuous_const.sub
          (Real.continuous_exp.comp continuous_neg))).aestronglyMeasurable
        fun u hu => by
          have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.out])
          have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 he1)]
          exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have hsum_m (m : ℕ) :
        (∑ j ∈ Finset.range (p.natDegree + 1), ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * F m u) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * F m u := by
      rw [← integral_finsetSum _ fun j _ => hint_m m j]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [heval, Finset.mul_sum, Finset.sum_mul]
    have hsum_rhs :
        (∑ j ∈ Finset.range (p.natDegree + 1), ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * (p.coeff j * (Real.exp (-u)) ^ j) * (1 - Real.exp (-u))) =
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)) := by
      rw [← integral_finsetSum _ fun j _ => hint_lim j]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [heval, Finset.mul_sum, Finset.sum_mul]
    simpa only [hsum_m, hsum_rhs] using hsum_lim
  have hcont_lim : ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 1) →
      Tendsto (fun m => ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * φ (Real.exp (-u)) * F m u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)))) := by
    intro φ hφ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hpoly p) (ε / 4) (by positivity)
    have hexp_mem : ∀ u ∈ Set.Ioi (0 : ℝ), Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hu.out])⟩
    have hφ_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
      exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
    obtain ⟨Mφ, hMφ⟩ := hφ_bdd
    have hp_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
      exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
    obtain ⟨Mp, hMp⟩ := hp_bdd
    have hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (Real.exp (-u)))
        (volume.restrict (Set.Ioi 0)) := by
      have hmeas_on : ContinuousOn (fun u : ℝ => φ (Real.exp (-u))) (Set.Ioi 0) :=
        hφ.comp (Real.continuous_exp.comp continuous_neg).continuousOn (fun u hu => hexp_mem u hu)
      exact hmeas_on.aestronglyMeasurable measurableSet_Ioi
    have hI1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
      simpa using integral_Ioi_exp_neg_mul (a := 1) zero_lt_one
    have hint_φ_m (m : ℕ) : IntegrableOn (fun u => Real.exp (-u) * φ (Real.exp (-u)) * F m u)
        (Set.Ioi 0) := by
      have heq : (fun u => Real.exp (-u) * φ (Real.exp (-u)) * F m u) =
          fun u => Real.exp (-(1 : ℝ) * u) * (φ (Real.exp (-u)) * F m u) := by
        funext u; simp [mul_assoc]
      rw [heq]
      refine integrableOn_Ioi_exp_mul_bdd (M := Mφ) zero_lt_one
        (hφ_meas.mul (hmeas m)) fun u hu => by
        rw [abs_mul, abs_of_nonneg (hbdd m u hu.le).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hbdd m u hu.le).2).trans
          (hMφ _ (hexp_mem u hu))
    have hint_p_m (m : ℕ) : IntegrableOn (fun u => Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)
        (Set.Ioi 0) := by
      have heq : (fun u => Real.exp (-u) * p.eval (Real.exp (-u)) * F m u) =
          fun u => Real.exp (-(1 : ℝ) * u) * (p.eval (Real.exp (-u)) * F m u) := by
        funext u; simp [mul_assoc]
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := Mp) zero_lt_one
        ((p.continuous.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
          (hmeas m)) fun u hu => by
        rw [abs_mul, abs_of_nonneg (hbdd m u hu.le).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hbdd m u hu.le).2).trans
          (hMp _ (hexp_mem u hu))
    have hint_φ_lim : IntegrableOn
        (fun u => Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u))) (Set.Ioi 0) := by
      have heq : (fun u => Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u))) =
          fun u => Real.exp (-(1 : ℝ) * u) * (φ (Real.exp (-u)) * (1 - Real.exp (-u))) := by
        funext u; simp [mul_assoc]
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := Mφ) zero_lt_one
        (hφ_meas.mul (continuous_const.sub
          (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable) fun u hu => by
        have hmem := hexp_mem u hu
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hmem.2)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hmem.1])).trans (hMφ _ hmem)
    have hint_p_lim : IntegrableOn
        (fun u => Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u))) (Set.Ioi 0) := by
      have heq : (fun u => Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u))) =
          fun u => Real.exp (-(1 : ℝ) * u) * (p.eval (Real.exp (-u)) * (1 - Real.exp (-u))) := by
        funext u; simp [mul_assoc]
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := Mp) zero_lt_one
        ((p.continuous.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
          (continuous_const.sub
            (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable) fun u hu => by
        have hmem := hexp_mem u hu
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hmem.2)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hmem.1])).trans (hMp _ hmem)
    have hdiff_lim :
        |(∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u))) -
          (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)))| ≤
          ε / 4 := by
      rw [← integral_sub hint_p_lim hint_φ_lim]
      calc
        |∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)) -
              Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)))|
            ≤ ∫ u in Set.Ioi (0 : ℝ),
                |Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)) -
                  Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u))| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), (ε / 4) * Real.exp (-u) := by
          have hdom : IntegrableOn (fun u => (ε / 4) * Real.exp (-u)) (Set.Ioi 0) := by
            have h0 : IntegrableOn (fun u => (ε / 4) * Real.exp (-(1 : ℝ) * u)) (Set.Ioi 0) :=
              (integrableOn_Ioi_exp_neg_mul zero_lt_one).const_mul (ε / 4)
            exact h0.congr_fun (fun u _ => by simp) measurableSet_Ioi
          refine setIntegral_mono_on ((hint_p_lim.sub hint_φ_lim).abs) hdom
            measurableSet_Ioi fun u hu => ?_
          have hmem := hexp_mem u hu
          have hfac : Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)) -
              Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)) =
              Real.exp (-u) * (p.eval (Real.exp (-u)) - φ (Real.exp (-u))) *
                (1 - Real.exp (-u)) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (sub_nonneg.2 hmem.2)]
          have hp_u := (hp _ hmem).le
          have h1 : Real.exp (-u) * |p.eval (Real.exp (-u)) - φ (Real.exp (-u))| ≤
              Real.exp (-u) * (ε / 4) := mul_le_mul_of_nonneg_left hp_u (Real.exp_pos _).le
          calc
            _ ≤ Real.exp (-u) * |p.eval (Real.exp (-u)) - φ (Real.exp (-u))| :=
              mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
                (by linarith [hmem.1])
            _ ≤ Real.exp (-u) * (ε / 4) := h1
            _ = (ε / 4) * Real.exp (-u) := mul_comm _ _
        _ = ε / 4 := by rw [integral_const_mul, hI1, mul_one]
    refine ⟨N, fun m hm => ?_⟩
    have hdiff_m :
        |(∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ (Real.exp (-u)) * F m u) -
          (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)| ≤ ε / 4 := by
      rw [← integral_sub (hint_φ_m m) (hint_p_m m)]
      calc
        |∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-u) * φ (Real.exp (-u)) * F m u -
              Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)|
            ≤ ∫ u in Set.Ioi (0 : ℝ),
                |Real.exp (-u) * φ (Real.exp (-u)) * F m u -
                  Real.exp (-u) * p.eval (Real.exp (-u)) * F m u| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), (ε / 4) * Real.exp (-u) := by
          have hdom : IntegrableOn (fun u => (ε / 4) * Real.exp (-u)) (Set.Ioi 0) := by
            have h0 : IntegrableOn (fun u => (ε / 4) * Real.exp (-(1 : ℝ) * u)) (Set.Ioi 0) :=
              (integrableOn_Ioi_exp_neg_mul zero_lt_one).const_mul (ε / 4)
            exact h0.congr_fun (fun u _ => by simp) measurableSet_Ioi
          refine setIntegral_mono_on (((hint_φ_m m).sub (hint_p_m m)).abs) hdom
            measurableSet_Ioi fun u hu => ?_
          have hmem := hexp_mem u hu
          have hfac : Real.exp (-u) * φ (Real.exp (-u)) * F m u -
              Real.exp (-u) * p.eval (Real.exp (-u)) * F m u =
              Real.exp (-u) * (φ (Real.exp (-u)) - p.eval (Real.exp (-u))) * F m u := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (hbdd m u hu.le).1, abs_sub_comm]
          have hp_u := (hp _ hmem).le
          calc
            _ ≤ Real.exp (-u) * |p.eval (Real.exp (-u)) - φ (Real.exp (-u))| :=
              mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
                (hbdd m u hu.le).2
            _ ≤ Real.exp (-u) * (ε / 4) := mul_le_mul_of_nonneg_left hp_u (Real.exp_pos _).le
            _ = (ε / 4) * Real.exp (-u) := mul_comm _ _
        _ = ε / 4 := by rw [integral_const_mul, hI1, mul_one]
    have hpm : dist (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)
        (∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u))) < ε / 4 := hN m hm
    rw [Real.dist_eq] at hpm ⊢
    have htri := abs_sub_le
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ (Real.exp (-u)) * F m u)
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)))
    have htri2 := abs_sub_le
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * F m u)
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * p.eval (Real.exp (-u)) * (1 - Real.exp (-u)))
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ (Real.exp (-u)) * (1 - Real.exp (-u)))
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_exp : ContinuousAt (fun s : ℝ => 1 - Real.exp (-s)) t := by fun_prop
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.1 hcont_exp (ε / 2) (by positivity)
  set δ : ℝ := min (η / 2) (t / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_t : δ < t := (min_le_right _ _).trans_lt (by linarith)
  have hupper_gap : 1 - Real.exp (-(t + δ)) < (1 - Real.exp (-t)) + ε / 2 := by
    have h := hη_ball (by rw [Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_lt_η :
      dist (t + δ) t < η)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  have hlower_gap : (1 - Real.exp (-t)) - ε / 2 < 1 - Real.exp (-(t - δ)) := by
    have h := hη_ball (by
      rw [Real.dist_eq, show (t - δ) - t = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_η : dist (t - δ) t < η)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).1]
  set a1 : ℝ := Real.exp (-(t + δ))
  set b1 : ℝ := Real.exp (-t)
  have ha1_pos : 0 < a1 := Real.exp_pos _
  have hab1 : a1 < b1 := Real.exp_lt_exp.2 (by linarith)
  have hb1_le1 : b1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  let φ1 : ℝ → ℝ := fun x =>
    max 0 (min ((x - a1) / ((b1 - a1) / 2)) ((b1 - x) / ((b1 - a1) / 2)))
  have hφ1_cont : Continuous φ1 := by dsimp [φ1]; fun_prop
  have hφ1_nn : ∀ x, 0 ≤ φ1 x := fun x => le_max_left _ _
  have hφ1_le1 : ∀ x, φ1 x ≤ 1 := fun x => by
    dsimp [φ1]
    refine max_le zero_le_one ?_
    have hh : 0 < (b1 - a1) / 2 := by linarith
    by_cases hx : x ≤ (a1 + b1) / 2
    · exact (min_le_left _ _).trans ((div_le_one hh).2 (by linarith))
    · exact (min_le_right _ _).trans ((div_le_one hh).2 (by linarith))
  have hφ1_zero_of_le : ∀ x, x ≤ a1 → φ1 x = 0 := fun x hx => by
    dsimp [φ1]
    have hh : 0 < (b1 - a1) / 2 := by linarith
    exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))
  have hφ1_zero_of_ge : ∀ x, b1 ≤ x → φ1 x = 0 := fun x hx => by
    dsimp [φ1]
    have hh : 0 < (b1 - a1) / 2 := by linarith
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))
  set I1 : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ1 (Real.exp (-u))
  have hI1_pos : 0 < I1 := tent_integral_pos ha1_pos hab1 hb1_le1
  have hI1_int : IntegrableOn (fun u => Real.exp (-u) * φ1 (Real.exp (-u))) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ1 (Real.exp (-u))) =
        fun u => Real.exp (-(1 : ℝ) * u) * φ1 (Real.exp (-u)) := by funext u; simp
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      (hφ1_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      fun u _ => by rw [abs_of_nonneg (hφ1_nn _)]; exact hφ1_le1 _
  have hlim1 := hcont_lim φ1 hφ1_cont.continuousOn
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hlim1 (I1 * (ε / 2)) (by positivity)
  set a2 : ℝ := Real.exp (-t)
  set b2 : ℝ := Real.exp (-(t - δ))
  have ha2_pos : 0 < a2 := Real.exp_pos _
  have hab2 : a2 < b2 := Real.exp_lt_exp.2 (by linarith)
  have hb2_le1 : b2 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  let φ2 : ℝ → ℝ := fun x =>
    max 0 (min ((x - a2) / ((b2 - a2) / 2)) ((b2 - x) / ((b2 - a2) / 2)))
  have hφ2_cont : Continuous φ2 := by dsimp [φ2]; fun_prop
  have hφ2_nn : ∀ x, 0 ≤ φ2 x := fun x => le_max_left _ _
  have hφ2_le1 : ∀ x, φ2 x ≤ 1 := fun x => by
    dsimp [φ2]
    refine max_le zero_le_one ?_
    have hh : 0 < (b2 - a2) / 2 := by linarith
    by_cases hx : x ≤ (a2 + b2) / 2
    · exact (min_le_left _ _).trans ((div_le_one hh).2 (by linarith))
    · exact (min_le_right _ _).trans ((div_le_one hh).2 (by linarith))
  have hφ2_zero_of_le : ∀ x, x ≤ a2 → φ2 x = 0 := fun x hx => by
    dsimp [φ2]
    have hh : 0 < (b2 - a2) / 2 := by linarith
    exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))
  have hφ2_zero_of_ge : ∀ x, b2 ≤ x → φ2 x = 0 := fun x hx => by
    dsimp [φ2]
    have hh : 0 < (b2 - a2) / 2 := by linarith
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))
  set I2 : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ2 (Real.exp (-u))
  have hI2_pos : 0 < I2 := tent_integral_pos ha2_pos hab2 hb2_le1
  have hI2_int : IntegrableOn (fun u => Real.exp (-u) * φ2 (Real.exp (-u))) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ2 (Real.exp (-u))) =
        fun u => Real.exp (-(1 : ℝ) * u) * φ2 (Real.exp (-u)) := by funext u; simp
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      (hφ2_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      fun u _ => by rw [abs_of_nonneg (hφ2_nn _)]; exact hφ2_le1 _
  have hlim2 := hcont_lim φ2 hφ2_cont.continuousOn
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hlim2 (I2 * (ε / 2)) (by positivity)
  refine ⟨max N1 N2, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := (le_max_left _ _).trans hm
  have hm2 : N2 ≤ m := (le_max_right _ _).trans hm
  have hint1_m : IntegrableOn
      (fun u => Real.exp (-u) * φ1 (Real.exp (-u)) * F m u) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ1 (Real.exp (-u)) * F m u) =
        fun u => Real.exp (-(1 : ℝ) * u) * (φ1 (Real.exp (-u)) * F m u) := by
      funext u; simp [mul_assoc]
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      ((hφ1_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
        (hmeas m)) fun u hu => by
      rw [abs_mul, abs_of_nonneg (hφ1_nn _), abs_of_nonneg (hbdd m u hu.le).1]
      exact (mul_le_of_le_one_right (hφ1_nn _) (hbdd m u hu.le).2).trans (hφ1_le1 _)
  have hint1_lim : IntegrableOn
      (fun u => Real.exp (-u) * φ1 (Real.exp (-u)) * (1 - Real.exp (-u))) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ1 (Real.exp (-u)) * (1 - Real.exp (-u))) =
        fun u => Real.exp (-(1 : ℝ) * u) * (φ1 (Real.exp (-u)) * (1 - Real.exp (-u))) := by
      funext u; simp [mul_assoc]
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      ((hφ1_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable)
      fun u hu => by
        have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.out])
        have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        rw [abs_mul, abs_of_nonneg (hφ1_nn _), abs_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_right (hφ1_nn _) (by linarith)).trans (hφ1_le1 _)
  have hint2_m : IntegrableOn
      (fun u => Real.exp (-u) * φ2 (Real.exp (-u)) * F m u) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ2 (Real.exp (-u)) * F m u) =
        fun u => Real.exp (-(1 : ℝ) * u) * (φ2 (Real.exp (-u)) * F m u) := by
      funext u; simp [mul_assoc]
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      ((hφ2_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
        (hmeas m)) fun u hu => by
      rw [abs_mul, abs_of_nonneg (hφ2_nn _), abs_of_nonneg (hbdd m u hu.le).1]
      exact (mul_le_of_le_one_right (hφ2_nn _) (hbdd m u hu.le).2).trans (hφ2_le1 _)
  have hint2_lim : IntegrableOn
      (fun u => Real.exp (-u) * φ2 (Real.exp (-u)) * (1 - Real.exp (-u))) (Set.Ioi 0) := by
    have heq : (fun u => Real.exp (-u) * φ2 (Real.exp (-u)) * (1 - Real.exp (-u))) =
        fun u => Real.exp (-(1 : ℝ) * u) * (φ2 (Real.exp (-u)) * (1 - Real.exp (-u))) := by
      funext u; simp [mul_assoc]
    rw [heq]
    exact integrableOn_Ioi_exp_mul_bdd (M := 1) zero_lt_one
      ((hφ2_cont.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable)
      fun u hu => by
        have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.out])
        have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        rw [abs_mul, abs_of_nonneg (hφ2_nn _), abs_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_right (hφ2_nn _) (by linarith)).trans (hφ2_le1 _)
  have hup1 : F m t * I1 ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ1 (Real.exp (-u)) * F m u := by
    rw [show F m t * I1 = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ1 (Real.exp (-u)) * F m t by
      rw [integral_mul_const, mul_comm]]
    refine setIntegral_mono_on (hI1_int.mul_const (F m t)) hint1_m measurableSet_Ioi fun u hu => ?_
    by_cases htu : t ≤ u
    · exact mul_le_mul_of_nonneg_left (hmono m ht.le hu.le htu)
        (mul_nonneg (Real.exp_pos _).le (hφ1_nn _))
    · push Not at htu
      have hge : b1 ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
      simp [hφ1_zero_of_ge _ hge]
  have hup2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ1 (Real.exp (-u)) * (1 - Real.exp (-u)) ≤
      (1 - Real.exp (-(t + δ))) * I1 := by
    rw [show (1 - Real.exp (-(t + δ))) * I1 =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ1 (Real.exp (-u)) * (1 - Real.exp (-(t + δ))) by
        rw [integral_mul_const, mul_comm]]
    refine setIntegral_mono_on hint1_lim (hI1_int.mul_const _) measurableSet_Ioi fun u _ => ?_
    by_cases hu : u ≤ t + δ
    · have hexp : Real.exp (-(t + δ)) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.exp_pos _).le (hφ1_nn _))
    · push Not at hu
      have hle : Real.exp (-u) ≤ a1 := Real.exp_le_exp.2 (by linarith)
      simp [hφ1_zero_of_le _ hle]
  have hclose1 := hN1 m hm1
  rw [Real.dist_eq] at hclose1
  have hFm_lt : F m t < (1 - Real.exp (-t)) + ε := by
    have h1 : F m t * I1 < ((1 - Real.exp (-t)) + ε) * I1 := by
      have h2 := (abs_lt.1 hclose1).2
      have h3 : (1 - Real.exp (-(t + δ))) * I1 < ((1 - Real.exp (-t)) + ε / 2) * I1 :=
        mul_lt_mul_of_pos_right hupper_gap hI1_pos
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hI1_pos.le
  have hlo1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ2 (Real.exp (-u)) * F m u ≤ F m t * I2 := by
    rw [show F m t * I2 = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ2 (Real.exp (-u)) * F m t by
      rw [integral_mul_const, mul_comm]]
    refine setIntegral_mono_on hint2_m (hI2_int.mul_const (F m t)) measurableSet_Ioi fun u hu => ?_
    by_cases hut : u ≤ t
    · exact mul_le_mul_of_nonneg_left (hmono m hu.le ht.le hut)
        (mul_nonneg (Real.exp_pos _).le (hφ2_nn _))
    · push Not at hut
      have hle : Real.exp (-u) ≤ a2 := Real.exp_le_exp.2 (by linarith)
      simp [hφ2_zero_of_le _ hle]
  have hlo2 : (1 - Real.exp (-(t - δ))) * I2 ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ2 (Real.exp (-u)) * (1 - Real.exp (-u)) := by
    rw [show (1 - Real.exp (-(t - δ))) * I2 =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * φ2 (Real.exp (-u)) * (1 - Real.exp (-(t - δ))) by
        rw [integral_mul_const, mul_comm]]
    refine setIntegral_mono_on (hI2_int.mul_const _) hint2_lim measurableSet_Ioi fun u _ => ?_
    by_cases hu : t - δ ≤ u
    · have hexp : Real.exp (-u) ≤ Real.exp (-(t - δ)) := Real.exp_le_exp.2 (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.exp_pos _).le (hφ2_nn _))
    · push Not at hu
      have hge : b2 ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
      simp [hφ2_zero_of_ge _ hge]
  have hclose2 := hN2 m hm2
  rw [Real.dist_eq] at hclose2
  have hFm_gt : (1 - Real.exp (-t)) - ε < F m t := by
    have h1 : ((1 - Real.exp (-t)) - ε) * I2 < F m t * I2 := by
      have h2 := (abs_lt.1 hclose2).1
      have h3 : ((1 - Real.exp (-t)) - ε / 2) * I2 < (1 - Real.exp (-(t - δ))) * I2 :=
        mul_lt_mul_of_pos_right hlower_gap hI2_pos
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hI2_pos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LaplaceInversion

section TwoLineagePairChain

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2PairChain (L : ℕ) [NeZero L] (ν γ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    RateChain (Option (FiniteTorus 2 L)) where
  Q x y :=
    match x, y with
    | none, _ => 0
    | some z, none => if z = 0 then γ else 0
    | some z, some w =>
      (torus2WalkChain L (2 * ν) (by linarith)).Q z w - if z = 0 ∧ w = 0 then γ else 0
  off_diag_nonneg x y hxy := by
    cases x with
    | none => simp
    | some z =>
      cases y with
      | none =>
        dsimp only
        split_ifs
        · exact hγ
        · exact le_rfl
      | some w =>
        have hzw : z ≠ w := fun h => hxy (congrArg some h)
        have hnot : ¬ (z = 0 ∧ w = 0) := fun h => hzw (h.1.trans h.2.symm)
        simp only [hnot, ↓reduceIte, sub_zero]
        exact (torus2WalkChain L (2 * ν) (by linarith)).off_diag_nonneg z w hzw
  row_sum x := by
    cases x with
    | none => simp
    | some z =>
      rw [Fintype.sum_option]
      dsimp only
      rw [Finset.sum_sub_distrib, (torus2WalkChain L (2 * ν) (by linarith)).row_sum z, zero_sub]
      by_cases hz : z = 0
      · subst hz
        simp
      · simp [hz]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
noncomputable def torus2Resolvent (L : ℕ) [NeZero L] (μ ν : ℝ) (z : FiniteTorus 2 L) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    ∑ k : FiniteTorus 2 L, (torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k)

theorem torus2Resolvent_zero (L : ℕ) [NeZero L] (μ ν : ℝ) :
    torus2Resolvent L μ ν 0 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, (μ + 2 * ν * torus2Eig L k)⁻¹ := by
  unfold torus2Resolvent
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : torus2Char L k 0 = 1 := (torus2Char L k).map_zero_eq_one
  rw [h0, Complex.one_re, one_div]

theorem torus2Resolvent_zero_pos (L : ℕ) [NeZero L] {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) :
    0 < torus2Resolvent L μ ν 0 := by
  rw [torus2Resolvent_zero]
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h0_le : (μ + 2 * ν * torus2Eig L 0)⁻¹ ≤
      ∑ k : FiniteTorus 2 L, (μ + 2 * ν * torus2Eig L k)⁻¹ :=
    Finset.single_le_sum (f := fun k : FiniteTorus 2 L => (μ + 2 * ν * torus2Eig L k)⁻¹)
      (fun k _ => inv_nonneg.2 (by have := torus2Eig_nonneg L k; positivity))
      (Finset.mem_univ (0 : FiniteTorus 2 L))
  have h0_pos : 0 < (μ + 2 * ν * torus2Eig L 0)⁻¹ := by
    rw [torus2Eig_zero, mul_zero, add_zero]
    exact inv_pos.2 hμ
  exact mul_pos (by positivity) (h0_pos.trans_le h0_le)

theorem sum_torus2Resolvent (L : ℕ) [NeZero L] {μ ν : ℝ} (hμ : μ ≠ 0) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, torus2Resolvent L μ ν z =
      (μ * (L : ℝ) ^ 2)⁻¹ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  unfold torus2Resolvent
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (k : FiniteTorus 2 L) :
      ∑ z : FiniteTorus 2 L, (torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k) =
        if k = 0 then (L : ℝ) ^ 2 / μ else 0 := by
    rw [← Finset.sum_div]
    have hre : ∑ z : FiniteTorus 2 L, (torus2Char L k z).re =
        (∑ z : FiniteTorus 2 L, torus2Char L k z).re := (Complex.re_sum _ _).symm
    rw [hre, sum_torus2Char]
    split_ifs with hk
    · subst hk
      rw [torus2Eig_zero, mul_zero, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    · simp
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hL.ne', hμ]

private theorem torus2WalkQ_mul_char_re (L : ℕ) [NeZero L] {ν : ℝ} (hν : 0 ≤ ν)
    (k z : FiniteTorus 2 L) :
    ∑ w : FiniteTorus 2 L, (torus2WalkChain L ν hν).Q z w * (torus2Char L k w).re =
      -(ν * torus2Eig L k) * (torus2Char L k z).re := by
  have hC : ∑ w : FiniteTorus 2 L, ((torus2WalkChain L ν hν).Q z w : ℂ) * torus2Char L k w =
      ((-(ν * torus2Eig L k) : ℝ) : ℂ) * torus2Char L k z := by
    have h1 : ∑ w : FiniteTorus 2 L,
        ((nearestNeighborWeight 2 L 1 (w - z) : ℝ) : ℂ) * torus2Char L k w =
        nearestNeighborSymbol 2 L 1 (torus2Char L k) * torus2Char L k z := by
      rw [← nearestNeighborWeight_fourier, steppingFourier, Finset.sum_mul]
      calc
        _ = ∑ w : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 (w - z) : ℝ) : ℂ) *
              (torus2Char L k (w - z) * torus2Char L k z) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          rw [← (torus2Char L k).map_add_eq_mul, sub_add_cancel]
        _ = ∑ u : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 u : ℝ) : ℂ) *
              torus2Char L k u * torus2Char L k z := by
          have hmul : ∀ w : FiniteTorus 2 L,
              ((nearestNeighborWeight 2 L 1 (w - z) : ℝ) : ℂ) *
                (torus2Char L k (w - z) * torus2Char L k z) =
              ((nearestNeighborWeight 2 L 1 (Equiv.subRight z w) : ℝ) : ℂ) *
                torus2Char L k (Equiv.subRight z w) * torus2Char L k z := fun w => by
            change _ = ((nearestNeighborWeight 2 L 1 (w - z) : ℝ) : ℂ) *
              torus2Char L k (w - z) * torus2Char L k z
            ring
          simp_rw [hmul]
          exact Equiv.sum_comp (Equiv.subRight z)
            (fun u => ((nearestNeighborWeight 2 L 1 u : ℝ) : ℂ) *
              torus2Char L k u * torus2Char L k z)
    have hQ : ∑ w : FiniteTorus 2 L, ((torus2WalkChain L ν hν).Q z w : ℂ) * torus2Char L k w =
        (ν : ℂ) * ((∑ w : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 (w - z) : ℝ) : ℂ) *
          torus2Char L k w) - torus2Char L k z) := by
      have hite : torus2Char L k z =
          ∑ w : FiniteTorus 2 L, (if z = w then torus2Char L k w else 0) := by simp
      rw [hite, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [torus2WalkChain]
      split_ifs <;> push_cast <;> ring
    rw [hQ, h1, nearestNeighborSymbol_torus2Char]
    push_cast
    ring
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

theorem torus2WalkQ_mul_resolvent (L : ℕ) [NeZero L] {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    (z : FiniteTorus 2 L) :
    ∑ w : FiniteTorus 2 L,
        (torus2WalkChain L (2 * ν) (by linarith)).Q z w * torus2Resolvent L μ ν w =
      μ * torus2Resolvent L μ ν z - if z = 0 then 1 else 0 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h2ν : 0 ≤ 2 * ν := by linarith
  have hterm (k : FiniteTorus 2 L) :
      ∑ w : FiniteTorus 2 L,
          (torus2WalkChain L (2 * ν) h2ν).Q z w *
            ((torus2Char L k w).re / (μ + 2 * ν * torus2Eig L k)) =
        -(2 * ν * torus2Eig L k) * (torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k) := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [torus2WalkQ_mul_char_re L h2ν k z]
  have hstep1 :
      ∑ w : FiniteTorus 2 L,
          (torus2WalkChain L (2 * ν) h2ν).Q z w * torus2Resolvent L μ ν w =
        ((L : ℝ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L,
          -(2 * ν * torus2Eig L k) * (torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k) := by
    unfold torus2Resolvent
    calc
      ∑ w : FiniteTorus 2 L, (torus2WalkChain L (2 * ν) h2ν).Q z w *
          (((L : ℝ) ^ 2)⁻¹ *
            ∑ k : FiniteTorus 2 L, (torus2Char L k w).re / (μ + 2 * ν * torus2Eig L k))
          = ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, ∑ k : FiniteTorus 2 L,
              (torus2WalkChain L (2 * ν) h2ν).Q z w *
                ((torus2Char L k w).re / (μ + 2 * ν * torus2Eig L k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((L : ℝ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, ∑ w : FiniteTorus 2 L,
            (torus2WalkChain L (2 * ν) h2ν).Q z w *
              ((torus2Char L k w).re / (μ + 2 * ν * torus2Eig L k)) := by
        rw [Finset.sum_comm]
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hstep1]
  unfold torus2Resolvent
  have hsplit (k : FiniteTorus 2 L) :
      -(2 * ν * torus2Eig L k) * (torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k) =
        μ * ((torus2Char L k z).re / (μ + 2 * ν * torus2Eig L k)) - (torus2Char L k z).re := by
    have hden : μ + 2 * ν * torus2Eig L k ≠ 0 := by
      have := torus2Eig_nonneg L k; positivity
    field_simp [hden]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  have hdelta : ((L : ℝ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, (torus2Char L k z).re =
      if z = 0 then 1 else 0 := by
    have hsymm : ∑ k : FiniteTorus 2 L, (torus2Char L k z).re =
        (∑ k : FiniteTorus 2 L, torus2Char L z k).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [torus2Char_symm]
    rw [hsymm, sum_torus2Char]
    split_ifs with hz
    · have hcast : ((L : ℂ) ^ 2).re = (L : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hcast, inv_mul_cancel₀ (by positivity)]
    · simp
  rw [hdelta]
  ring

theorem torus2PairChain_rate_some_pos (L : ℕ) [NeZero L] {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (z : FiniteTorus 2 L) :
    0 < (torus2PairChain L ν γ hν.le hγ.le).rate (some z) := by
  unfold RateChain.rate torus2PairChain torus2WalkChain
  dsimp only
  by_cases hz : z = 0
  · subst hz
    have hnn : nearestNeighborWeight 2 L 1 0 ≤ 1 := by
      have hsum := nearestNeighborWeight_sum (L := L) two_pos 1
      have hle := Finset.single_le_sum
        (fun x _ => nearestNeighborWeight_nonneg 1 ⟨zero_le_one, le_rfl⟩ x)
        (Finset.mem_univ (0 : FiniteTorus 2 L))
      linarith
    simp only [sub_self, ↓reduceIte, and_self]
    nlinarith
  · have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by have := NeZero.pos L; omega
      subst hL1
      exact hz (Subsingleton.elim z 0)
    have hw0 : nearestNeighborWeight 2 L 1 0 = 0 := by
      unfold nearestNeighborWeight
      have h10 : (1 : ZMod L) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        have : Fact (1 < L) := ⟨by omega⟩
        rw [ZMod.val_one, ZMod.val_zero] at hv
        exact one_ne_zero hv
      have hne_unit (i : Fin 2) : (0 : FiniteTorus 2 L) ≠ torusUnit 2 L i := fun h =>
        h10 (by simpa [torusUnit] using congrFun h.symm i)
      have hne_neg (i : Fin 2) : (0 : FiniteTorus 2 L) ≠ -torusUnit 2 L i := fun h =>
        h10 (by
          have h0 := congrFun h.symm i
          simp only [Pi.neg_apply, Pi.zero_apply, torusUnit, ↓reduceIte, neg_eq_zero] at h0
          exact h0)
      simp [hne_unit, hne_neg]
    simp only [sub_self, hw0, ↓reduceIte, hz, false_and, sub_zero, zero_sub, mul_neg, mul_one,
      neg_neg]
    linarith

theorem torus2PairChain_semigroup_none (L : ℕ) [NeZero L] {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) :
    (torus2PairChain L ν γ hν hγ).semigroup t none none = 1 := by
  let R := torus2PairChain L ν γ hν hγ
  have hderiv : ∀ s, HasDerivAt (fun u => R.semigroup u none none) 0 s := fun s => by
    have h := R.hasDerivAt_semigroup' s none none
    have h0 : (R.Q * R.semigroup s) none none = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [R, torus2PairChain]
    rwa [h0] at h
  have hc := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rw [hc, R.semigroup_zero, Matrix.one_apply_eq]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_laplace_eq (L : ℕ) [NeZero L]
    [MeasurableSpace (Option (FiniteTorus 2 L))]
    [DiscreteMeasurableSpace (Option (FiniteTorus 2 L))] {ν γ μ : ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hμ : 0 < μ) (z : FiniteTorus 2 L) :
    let R := torus2PairChain L ν γ hν.le hγ.le
    let c : Option (FiniteTorus 2 L) → ℝ := fun x => if x = none then 0 else μ
    R.laplace c (some z) =
      γ * torus2Resolvent L μ ν z / (1 + γ * torus2Resolvent L μ ν 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), μ * Real.exp (-μ * t) * R.semigroup t (some z) none =
      γ * torus2Resolvent L μ ν z / (1 + γ * torus2Resolvent L μ ν 0) := by
  intro R c
  have hc : ∀ y, 0 ≤ c y := fun y => by
    dsimp [c]; split_ifs <;> linarith
  have hW : R.jumpChain.IsClosedSet Finset.univ := fun _ _ _ hy => (hy (Finset.mem_univ _)).elim
  have hrate : ∀ x ∈ (Finset.univ : Finset (Option (FiniteTorus 2 L))),
      c x ≠ 0 → R.rate x ≠ 0 := fun x _ hcx => by
    cases x with
    | none => exact (hcx (by simp [c])).elim
    | some w => exact (torus2PairChain_rate_some_pos L hν hγ w).ne'
  have hg0 : 0 < torus2Resolvent L μ ν 0 := torus2Resolvent_zero_pos L hμ hν.le
  have hden : 1 + γ * torus2Resolvent L μ ν 0 ≠ 0 := by positivity
  let u : Option (FiniteTorus 2 L) → ℝ := fun x =>
    match x with
    | none => 1
    | some w => γ * torus2Resolvent L μ ν w / (1 + γ * torus2Resolvent L μ ν 0)
  have hu_gen : ∀ x, R.rate x ≠ 0 → c x * u x = ∑ y, R.Q x y * u y := by
    intro x _
    cases x with
    | none => simp [c, R, torus2PairChain]
    | some w =>
      rw [Fintype.sum_option]
      have hc_w : c (some w) = μ := by simp [c]
      rw [hc_w]
      change μ * (γ * torus2Resolvent L μ ν w / (1 + γ * torus2Resolvent L μ ν 0)) =
        (if w = 0 then γ else 0) * 1 +
          ∑ y : FiniteTorus 2 L,
            ((torus2WalkChain L (2 * ν) (by linarith)).Q w y - if w = 0 ∧ y = 0 then γ else 0) *
              (γ * torus2Resolvent L μ ν y / (1 + γ * torus2Resolvent L μ ν 0))
      have hsub :
          ∑ y : FiniteTorus 2 L,
            ((torus2WalkChain L (2 * ν) (by linarith)).Q w y - if w = 0 ∧ y = 0 then γ else 0) *
              (γ * torus2Resolvent L μ ν y / (1 + γ * torus2Resolvent L μ ν 0)) =
          (γ / (1 + γ * torus2Resolvent L μ ν 0)) *
            (∑ y : FiniteTorus 2 L,
              (torus2WalkChain L (2 * ν) (by linarith)).Q w y * torus2Resolvent L μ ν y) -
          (if w = 0 then γ * (γ * torus2Resolvent L μ ν 0 /
              (1 + γ * torus2Resolvent L μ ν 0)) else 0) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · by_cases hw : w = 0
          · subst hw; simp
          · simp [hw]
      rw [hsub, torus2WalkQ_mul_resolvent L hμ hν.le w]
      by_cases hw : w = 0
      · subst hw
        simp only [↓reduceIte, mul_one]
        field_simp [hden]
        ring
      · simp only [hw, ↓reduceIte, zero_mul, sub_zero, zero_add]
        ring
  have hu_fix : ∀ x ∈ (Finset.univ : Finset _),
      u x = R.holdFactor c x * ∑ y, R.jumpChain.P x y * u y :=
    fun x _ => R.eq_holdFactor_mul_of_generator (hc x) (hu_gen x)
  have hlap_fix : ∀ x ∈ (Finset.univ : Finset _),
      R.laplace c x = R.holdFactor c x * ∑ y, R.jumpChain.P x y * R.laplace c y :=
    fun x _ => R.laplace_eq_holdFactor_mul hc x
  have hlap_none : R.laplace c none = 1 := by
    have hcl : R.jumpChain.IsClosedSet ({none} : Finset (Option (FiniteTorus 2 L))) :=
      R.isClosedSet_jumpChain fun x hx y _ => by
        rw [Finset.mem_singleton.1 hx]
        simp [R, torus2PairChain]
    exact R.laplace_eq_one_of_isClosedSet hc hcl (fun y hy => by
      rw [Finset.mem_singleton.1 hy]; simp [c]) (Finset.mem_singleton_self none)
  have hlap_eq : R.laplace c (some z) = u (some z) :=
    R.eqOn_of_holdFactor_fixed hc hW hrate hlap_fix hu_fix (fun x _ hcx => by
      cases x with
      | none => exact hlap_none
      | some w => exact ((by simp [c, hμ.ne'] : c (some w) ≠ 0) hcx).elim)
    (some z) (Finset.mem_univ _)
  let v : Option (FiniteTorus 2 L) → ℝ := fun x =>
    ∫ t in Set.Ioi (0 : ℝ), μ * Real.exp (-μ * t) * R.semigroup t x none
  have hv_none : v none = 1 := by
    have hfun : (fun t => μ * Real.exp (-μ * t) * R.semigroup t none none) =
        fun t => μ * Real.exp (-μ * t) := by
      funext t
      rw [torus2PairChain_semigroup_none L hν.le hγ.le t, mul_one]
    dsimp [v]
    rw [hfun, integral_const_mul, integral_Ioi_exp_neg_mul hμ, mul_inv_cancel₀ hμ.ne']
  have hv_gen : ∀ x, R.rate x ≠ 0 → c x * v x = ∑ y, R.Q x y * v y := by
    intro x _
    cases x with
    | none => simp [c, R, torus2PairChain]
    | some w =>
      have hc_w : c (some w) = μ := by simp [c]
      rw [hc_w]
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun s => Real.exp (-μ * s) * R.semigroup s (some w) none)
            (-μ * Real.exp (-μ * t) * R.semigroup t (some w) none +
              Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) t := by
        intro t _
        have h1 : HasDerivAt (fun s => Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
          have h := ((hasDerivAt_id t).const_mul (-μ)).exp
          have hEq : Real.exp (-μ * t) * (-μ * 1) = -μ * Real.exp (-μ * t) := by ring
          exact hEq ▸ h
        have h2 := R.hasDerivAt_semigroup' t (some w) none
        have hEq : (-μ * Real.exp (-μ * t)) * R.semigroup t (some w) none +
            Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none =
            -μ * Real.exp (-μ * t) * R.semigroup t (some w) none +
            Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none := by ring
        exact hEq ▸ h1.mul h2
      have hcont : ContinuousOn (fun s => Real.exp (-μ * s) * R.semigroup s (some w) none)
          (Set.Ici 0) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_iff_continuousAt.2 fun s =>
            (R.hasDerivAt_semigroup' s (some w) none).continuousAt)).continuousOn
      have hsemi_le1 (x' : Option (FiniteTorus 2 L)) (t : ℝ) (ht : 0 ≤ t) :
          0 ≤ R.semigroup t x' none ∧ R.semigroup t x' none ≤ 1 := by
        refine ⟨R.semigroup_nonneg ht x' none, ?_⟩
        calc
          R.semigroup t x' none ≤ ∑ y, R.semigroup t x' y :=
            Finset.single_le_sum (fun y _ => R.semigroup_nonneg ht x' y) (Finset.mem_univ none)
          _ = 1 := R.semigroup_row_sum t x'
      have htendInf : Tendsto (fun s => Real.exp (-μ * s) * R.semigroup s (some w) none)
          atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun s => Real.exp (-μ * s)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ => -μ * s) atTop atBot := by
            have hpos : Tendsto (fun s : ℝ => μ * s) atTop atTop :=
              Filter.Tendsto.const_mul_atTop hμ tendsto_id
            have hcomp : (fun s : ℝ => -μ * s) = Neg.neg ∘ (fun s : ℝ => μ * s) := by
              funext s; simp [neg_mul]
            rw [hcomp]
            exact Filter.tendsto_neg_atTop_atBot.comp hpos
          exact Real.tendsto_exp_atBot.comp h1
        refine squeeze_zero' ?_ ?_ hexp0
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          exact mul_nonneg (Real.exp_pos _).le (hsemi_le1 (some w) s hs).1
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hsemi_le1 (some w) s hs).2
      have hint_y (y : Option (FiniteTorus 2 L)) :
          IntegrableOn (fun t => Real.exp (-μ * t) * R.semigroup t y none) (Set.Ioi 0) :=
        integrableOn_Ioi_exp_mul_bdd (M := 1) hμ
          (continuous_iff_continuousAt.2 fun s =>
            (R.hasDerivAt_semigroup' s y none).continuousAt).aestronglyMeasurable
          fun t ht => by
            rw [abs_of_nonneg (hsemi_le1 y t ht.le).1]
            exact (hsemi_le1 y t ht.le).2
      have hint_deriv : IntegrableOn (fun t =>
          -μ * Real.exp (-μ * t) * R.semigroup t (some w) none +
            Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) (Set.Ioi 0) := by
        have h1 : IntegrableOn (fun t => -μ * Real.exp (-μ * t) * R.semigroup t (some w) none)
            (Set.Ioi 0) :=
          IntegrableOn.congr_fun ((hint_y (some w)).const_mul (-μ))
            (fun t _ => by ring) measurableSet_Ioi
        have h2 : IntegrableOn (fun t =>
            Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) (Set.Ioi 0) := by
          have heq : (fun t => Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) =
              fun t => ∑ y, R.Q (some w) y * (Real.exp (-μ * t) * R.semigroup t y none) := by
            funext t
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [heq]
          exact integrable_finsetSum _ fun y _ => (hint_y y).const_mul _
        exact h1.add h2
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont.continuousWithinAt le_rfl)
        hderiv hint_deriv htendInf
      have h0_val : Real.exp (-μ * 0) * R.semigroup 0 (some w) none = 0 := by
        rw [R.semigroup_zero, Matrix.one_apply_ne (Option.some_ne_none w), mul_zero]
      rw [h0_val, sub_zero] at hftc
      have h1 : IntegrableOn (fun t => -μ * Real.exp (-μ * t) * R.semigroup t (some w) none)
          (Set.Ioi 0) :=
        IntegrableOn.congr_fun ((hint_y (some w)).const_mul (-μ))
          (fun t _ => by ring) measurableSet_Ioi
      have h2 : IntegrableOn (fun t =>
          Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) (Set.Ioi 0) := by
        have heq : (fun t => Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) =
            fun t => ∑ y, R.Q (some w) y * (Real.exp (-μ * t) * R.semigroup t y none) := by
          funext t
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun y _ => (hint_y y).const_mul _
      rw [integral_add h1 h2] at hftc
      have hterm1 : ∫ t in Set.Ioi (0 : ℝ), -μ * Real.exp (-μ * t) * R.semigroup t (some w) none =
          -v (some w) := by
        dsimp [v]
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun t => by ring)
      have hterm2 : ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none =
          μ⁻¹ * ∑ y, R.Q (some w) y * v y := by
        have heq : (fun t => Real.exp (-μ * t) * (R.Q * R.semigroup t) (some w) none) =
            fun t => ∑ y, R.Q (some w) y * (Real.exp (-μ * t) * R.semigroup t y none) := by
          funext t
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [heq, integral_finsetSum _ fun y _ => (hint_y y).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul]
        dsimp [v]
        have : ∫ t in Set.Ioi (0 : ℝ), μ * Real.exp (-μ * t) * R.semigroup t y none =
            μ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-μ * t) * R.semigroup t y none := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t => by ring)
        rw [this]
        field_simp [hμ.ne']
      rw [hterm1, hterm2] at hftc
      have hmul := congrArg (fun x => μ * x) hftc
      field_simp [hμ.ne'] at hmul
      linarith
  have hv_fix : ∀ x ∈ (Finset.univ : Finset _),
      v x = R.holdFactor c x * ∑ y, R.jumpChain.P x y * v y :=
    fun x _ => R.eq_holdFactor_mul_of_generator (hc x) (hv_gen x)
  have hv_eq : v (some z) = u (some z) :=
    R.eqOn_of_holdFactor_fixed hc hW hrate hv_fix hu_fix (fun x _ hcx => by
      cases x with
      | none => exact hv_none
      | some w => exact ((by simp [c, hμ.ne'] : c (some w) ≠ 0) hcx).elim)
    (some z) (Finset.mem_univ _)
  exact ⟨hlap_eq, hv_eq⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_uniform_laplace_formula (L : ℕ) [NeZero L]
    [MeasurableSpace (Option (FiniteTorus 2 L))]
    [DiscreteMeasurableSpace (Option (FiniteTorus 2 L))] {ν γ μ : ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hμ : 0 < μ) :
    let R := torus2PairChain L ν γ hν.le hγ.le
    let c : Option (FiniteTorus 2 L) → ℝ := fun x => if x = none then 0 else μ
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R.laplace c (some z) =
      (1 + μ * ((L : ℝ) ^ 2 / γ +
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (μ + 2 * ν * torus2Eig L k)⁻¹))⁻¹ := by
  intro R c
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hg0 : 0 < torus2Resolvent L μ ν 0 := torus2Resolvent_zero_pos L hμ hν.le
  have hden : 1 + γ * torus2Resolvent L μ ν 0 ≠ 0 := by positivity
  have hterm (z : FiniteTorus 2 L) :
      R.laplace c (some z) = γ * torus2Resolvent L μ ν z / (1 + γ * torus2Resolvent L μ ν 0) :=
    (torus2PairChain_laplace_eq L hν hγ hμ z).1
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc',
    mul_left_comm (((L : ℝ) ^ 2)⁻¹) γ]
  rw [sum_torus2Resolvent L hμ.ne']
  have hsplit : torus2Resolvent L μ ν 0 =
      ((L : ℝ) ^ 2)⁻¹ * (μ⁻¹ +
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (μ + 2 * ν * torus2Eig L k)⁻¹) := by
    rw [torus2Resolvent_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L)),
      torus2Eig_zero, mul_zero, add_zero]
  rw [hsplit]
  set S := ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (μ + 2 * ν * torus2Eig L k)⁻¹
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => inv_nonneg.2 (by
    have := torus2Eig_nonneg L k; positivity)
  have hden2 : 1 + μ * ((L : ℝ) ^ 2 / γ + S) ≠ 0 := by positivity
  field_simp [hL.ne', hμ.ne', hγ.ne', hden, hden2]
  ring

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_uniform_laplace_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    [∀ n, MeasurableSpace (Option (FiniteTorus 2 (L n)))]
    [∀ n, DiscreteMeasurableSpace (Option (FiniteTorus 2 (L n)))] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {lam : ℝ} (hlam : 0 < lam) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).laplace
          (fun x => if x = none then 0 else lam / h n) (some z)) atTop (𝓝 ((1 + lam)⁻¹)) := by
  intro h
  have hres := torus2_resolvent_tendsto L ν γ hL hν hγ hlam
  have hratio : Tendsto (fun n =>
      (lam / h n) * ((L n : ℝ) ^ 2 / γ n +
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
          (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹)) atTop (𝓝 lam) := by
    have hdiff : Tendsto (fun n =>
        |((∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹) /
          ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n))) - 1| * lam)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n =>
          |(∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹) /
            ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)) - 1|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 hres
      simpa using h0.mul_const lam
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdiff)
    filter_upwards [hL.eventually_ge_atTop 2] with n hLn
    have hLpos : (0 : ℝ) < L n := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have hνn : 0 < ν n := hν n
    have hγn : 0 < γ n := hγ n
    set A : ℝ := (L n : ℝ) ^ 2 / γ n
    set B : ℝ := (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    set S : ℝ := ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hh_eq : h n = A + B := rfl
    have hh_pos : 0 < h n := by linarith
    have hEq : lam / h n * (A + S) - lam = (B / h n) * (S / B - 1) * lam := by
      rw [hh_eq]
      field_simp [hh_pos.ne', hB_pos.ne']
      ring
    rw [Real.norm_eq_abs, hEq, abs_mul, abs_mul, abs_of_pos (div_pos hB_pos hh_pos),
      abs_of_pos hlam]
    have hBh : B / h n ≤ 1 := (div_le_one hh_pos).2 (by linarith)
    calc
      B / h n * |S / B - 1| * lam ≤ 1 * |S / B - 1| * lam := by
        gcongr
      _ = |S / B - 1| * lam := by rw [one_mul]
  have hinv := (tendsto_const_nhds.add hratio).inv₀ (by positivity : (1 + lam) ≠ 0)
  refine hinv.congr' ?_
  filter_upwards [hL.eventually_ge_atTop 2] with n hLn
  have hLpos : (0 : ℝ) < L n := by linarith
  have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
  have hνn : 0 < ν n := hν n
  have hγn : 0 < γ n := hγ n
  have hh_pos : 0 < h n := by dsimp [h]; positivity
  exact (torus2PairChain_uniform_laplace_formula (L n) hνn hγn (div_pos hlam hh_pos)).symm

private theorem torus2PairChain_semigroup_monotone (L : ℕ) [NeZero L] {ν γ : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (z : FiniteTorus 2 L) :
    MonotoneOn (fun t => (torus2PairChain L ν γ hν hγ).semigroup t (some z) none) (Set.Ici 0) := by
  let R := torus2PairChain L ν γ hν hγ
  intro t1 ht1 t2 ht2 hle
  have hsub : 0 ≤ t2 - t1 := sub_nonneg.2 hle
  have hadd : R.semigroup t2 (some z) none =
      ∑ y, R.semigroup t1 (some z) y * R.semigroup (t2 - t1) y none := by
    have := R.semigroup_add t1 (t2 - t1)
    rw [add_sub_cancel] at this
    rw [this, Matrix.mul_apply]
  dsimp only
  rw [hadd]
  calc
    R.semigroup t1 (some z) none =
        R.semigroup t1 (some z) none * R.semigroup (t2 - t1) none none := by
      rw [torus2PairChain_semigroup_none L hν hγ (t2 - t1), mul_one]
    _ ≤ ∑ y, R.semigroup t1 (some z) y * R.semigroup (t2 - t1) y none :=
      Finset.single_le_sum
        (f := fun y => R.semigroup t1 (some z) y * R.semigroup (t2 - t1) y none)
        (fun y _ => mul_nonneg (R.semigroup_nonneg ht1 _ _) (R.semigroup_nonneg hsub _ _))
        (Finset.mem_univ none)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_uniform_cdf_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {t : ℝ} (ht : 0 ≤ t) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
          (t * h n) (some z) none) atTop (𝓝 (1 - Real.exp (-t))) := by
  intro h
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_mul, RateChain.semigroup_zero, Matrix.one_apply_ne (Option.some_ne_none _),
      Finset.sum_const_zero, mul_zero, neg_zero, Real.exp_zero, sub_self, tendsto_const_nhds]
  let F (n : ℕ) (u : ℝ) : ℝ :=
    if 0 < h n then
      ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
          (u * h n) (some z) none
    else 0
  have hh_pos_ev : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_ge_atTop 2] with n hLn
    have hLpos : (0 : ℝ) < L n := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have hνn : 0 < ν n := hν n
    have hγn : 0 < γ n := hγ n
    dsimp [h]
    positivity
  have hmono (n : ℕ) : MonotoneOn (F n) (Set.Ici 0) := by
    intro u1 hu1 u2 hu2 hle
    dsimp [F]
    split_ifs with hh
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
      exact torus2PairChain_semigroup_monotone (L n) (hν n).le (hγ n).le z
        (mul_nonneg hu1 hh.le) (mul_nonneg hu2 hh.le) (mul_le_mul_of_nonneg_right hle hh.le)
    · exact le_rfl
  have hbdd (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : 0 ≤ F n u ∧ F n u ≤ 1 := by
    dsimp [F]
    split_ifs with hh
    · have hLpos : (0 : ℝ) < L n := Nat.cast_pos.2 (NeZero.pos (L n))
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
        RateChain.semigroup_nonneg _ (mul_nonneg hu hh.le) _ _), ?_⟩
      calc
        _ ≤ ((L n : ℝ) ^ 2)⁻¹ * ∑ _z : FiniteTorus 2 (L n), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
          calc
            _ ≤ ∑ y, (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
                (u * h n) (some z) y :=
              Finset.single_le_sum (fun y _ =>
                RateChain.semigroup_nonneg _ (mul_nonneg hu hh.le) _ _) (Finset.mem_univ none)
            _ = 1 := RateChain.semigroup_row_sum _ _ _
        _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ,
            show Fintype.card (FiniteTorus 2 (L n)) = (L n) ^ 2 by simp [FiniteTorus, ZMod.card],
            nsmul_eq_mul, mul_one, Nat.cast_pow, inv_mul_cancel₀ (by positivity)]
    · exact ⟨le_rfl, zero_le_one⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := by
    dsimp [F]
    split_ifs
    · refine (continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)).aestronglyMeasurable
      exact (continuous_iff_continuousAt.2 fun s =>
        (RateChain.hasDerivAt_semigroup' _ s (some z) none).continuousAt).comp
        (continuous_id.mul continuous_const)
    · exact continuous_const.aestronglyMeasurable
  have hlap (k : ℕ) (hk : 1 ≤ k) :
      Tendsto (fun n => ∫ u in Set.Ioi (0 : ℝ),
          (k : ℝ) * Real.exp (-(k : ℝ) * u) * F n u) atTop (𝓝 (1 / (1 + (k : ℝ)))) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    let _ (n : ℕ) : MeasurableSpace (Option (FiniteTorus 2 (L n))) := ⊤
    let _ (n : ℕ) : DiscreteMeasurableSpace (Option (FiniteTorus 2 (L n))) := ⟨fun _ => trivial⟩
    have hmain := torus2PairChain_uniform_laplace_tendsto L ν γ hL hν hγ hk_pos
    rw [one_div]
    refine hmain.congr' ?_
    filter_upwards [hh_pos_ev] with n hh
    let R := torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le
    have hF_eq : F n = fun u => ((L n : ℝ) ^ 2)⁻¹ * ∑ z, R.semigroup (u * h n) (some z) none := by
      funext u; simp [F, hh, R]
    rw [hF_eq]
    have hterm (z : FiniteTorus 2 (L n)) :
        R.laplace (fun x => if x = none then 0 else (k : ℝ) / h n) (some z) =
          ∫ u in Set.Ioi (0 : ℝ), (k : ℝ) * Real.exp (-(k : ℝ) * u) *
            R.semigroup (u * h n) (some z) none := by
      have heq := torus2PairChain_laplace_eq (L n) (hν n) (hγ n) (div_pos hk_pos hh) z
      rw [heq.1, ← heq.2]
      have hscale := MeasureTheory.integral_comp_mul_right_Ioi
        (fun s => ((k : ℝ) / h n) * Real.exp (-((k : ℝ) / h n) * s) * R.semigroup s (some z) none)
        (0 : ℝ) hh
      simp only [zero_mul, smul_eq_mul] at hscale
      have hscale' : ∫ s in Set.Ioi (0 : ℝ),
          ((k : ℝ) / h n) * Real.exp (-((k : ℝ) / h n) * s) * R.semigroup s (some z) none =
          h n * ∫ u in Set.Ioi (0 : ℝ),
            ((k : ℝ) / h n) * Real.exp (-((k : ℝ) / h n) * (u * h n)) *
              R.semigroup (u * h n) (some z) none := by
        rw [hscale, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
      change ∫ s in Set.Ioi (0 : ℝ),
          ((k : ℝ) / h n) * Real.exp (-((k : ℝ) / h n) * s) * R.semigroup s (some z) none = _
      rw [hscale', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      have hexp : -((k : ℝ) / h n) * (u * h n) = -(k : ℝ) * u := by
        field_simp [hh.ne']
      rw [hexp]
      field_simp [hh.ne']
    have hint_z (z : FiniteTorus 2 (L n)) :
        IntegrableOn (fun u => (k : ℝ) * Real.exp (-(k : ℝ) * u) *
            R.semigroup (u * h n) (some z) none) (Set.Ioi 0) := by
      have heq : (fun u => (k : ℝ) * Real.exp (-(k : ℝ) * u) *
          R.semigroup (u * h n) (some z) none) =
          fun u => Real.exp (-(k : ℝ) * u) * ((k : ℝ) * R.semigroup (u * h n) (some z) none) := by
        funext u; ring
      rw [heq]
      exact integrableOn_Ioi_exp_mul_bdd (M := (k : ℝ)) hk_pos
        (continuous_const.mul ((continuous_iff_continuousAt.2 fun s =>
          (R.hasDerivAt_semigroup' s (some z) none).continuousAt).comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable
        fun u hu => by
          have hnn : 0 ≤ R.semigroup (u * h n) (some z) none :=
            R.semigroup_nonneg (mul_nonneg hu.le hh.le) _ _
          have hle1 : R.semigroup (u * h n) (some z) none ≤ 1 :=
            (Finset.single_le_sum (f := fun y => R.semigroup (u * h n) (some z) y)
              (fun y _ => R.semigroup_nonneg (mul_nonneg hu.le hh.le) _ _)
              (Finset.mem_univ none)).trans_eq (R.semigroup_row_sum _ _)
          rw [abs_mul, abs_of_pos hk_pos, abs_of_nonneg hnn]
          exact mul_le_of_le_one_right hk_pos.le hle1
    have hsum_z :
        ∑ z : FiniteTorus 2 (L n),
            (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).laplace
              (fun x => if x = none then 0 else (k : ℝ) / h n) (some z) =
          ∑ z : FiniteTorus 2 (L n), ∫ u in Set.Ioi (0 : ℝ),
            (k : ℝ) * Real.exp (-(k : ℝ) * u) * R.semigroup (u * h n) (some z) none :=
      Finset.sum_congr rfl fun z _ => hterm z
    rw [hsum_z, ← integral_finsetSum _ fun z _ => hint_z z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hlim := tendsto_cdf_of_laplace_exp F hmono hbdd hmeas hlap ht_pos
  refine hlim.congr' ?_
  filter_upwards [hh_pos_ev] with n hh
  dsimp only [F]
  rw [ite_eq_left hh]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_macroscopic_laplace_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    [∀ n, MeasurableSpace (Option (FiniteTorus 2 (L n)))]
    [∀ n, DiscreteMeasurableSpace (Option (FiniteTorus 2 (L n)))] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {c : ℝ} (hc : 0 < c) (z : ∀ n, FiniteTorus 2 (L n))
    (hz : ∀ᶠ n in atTop,
      c * (L n : ℝ) ≤ (max (torusDist (L n) (z n 0)) (torusDist (L n) (z n 1)) : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).laplace
        (fun x => if x = none then 0 else lam / h n) (some (z n))) atTop (𝓝 ((1 + lam)⁻¹)) := by
  intro h
  have hunif := torus2PairChain_uniform_laplace_tendsto L ν γ hL hν hγ hlam
  have hlog : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hdiff0 : Tendsto (fun n =>
      ((1 / 8 + 5 / (16 * c)) * Real.pi / Real.log (L n : ℝ)) *
        (2 : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (Real.log (L n : ℝ))⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (hinv.const_mul ((1 / 8 + 5 / (16 * c)) * Real.pi)).mul_const 2
  have hres := torus2_resolvent_tendsto L ν γ hL hν hγ hlam
  have hsub_zero : Tendsto (fun n =>
      (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).laplace
        (fun x => if x = none then 0 else lam / h n) (some (z n)) -
      ((L n : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).laplace
          (fun x => if x = none then 0 else lam / h n) (some w)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdiff0
    filter_upwards [hL.eventually_ge_atTop 4, hz, (tendsto_order.1 hres).1 (1 / 2) (by norm_num)]
      with n hLn hzn hresn
    have hL4 : 4 ≤ L n := by exact_mod_cast hLn
    have hLpos : (0 : ℝ) < L n := Nat.cast_pos.2 (by omega)
    have hlog_pos : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have hνn : 0 < ν n := hν n
    have hγn : 0 < γ n := hγ n
    have hh_pos : 0 < h n := by dsimp [h]; positivity
    set μ : ℝ := lam / h n
    have hμ_pos : 0 < μ := div_pos hlam hh_pos
    have h1 := (torus2PairChain_laplace_eq (L n) hνn hγn hμ_pos (z n)).1
    have havg : ((L n : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) hνn.le hγn.le).laplace
          (fun x => if x = none then 0 else μ) (some w) =
        γ n * (μ * (L n : ℝ) ^ 2)⁻¹ / (1 + γ n * torus2Resolvent (L n) μ (ν n) 0) := by
      simp_rw [fun w => (torus2PairChain_laplace_eq (L n) hνn hγn hμ_pos w).1,
        ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc',
        mul_left_comm (((L n : ℝ) ^ 2)⁻¹) (γ n), sum_torus2Resolvent (L n) hμ_pos.ne']
    rw [h1, havg, ← sub_div, ← mul_sub, Real.norm_eq_abs]
    have hres_diff : torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹ =
        ((L n : ℝ) ^ 2)⁻¹ * (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
          (torus2Char (L n) k (z n)) / ((μ + 2 * ν n * torus2Eig (L n) k : ℝ) : ℂ)).re := by
      unfold torus2Resolvent
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n))),
        torus2Char_zero_left, Complex.one_re, torus2Eig_zero, mul_zero, add_zero, mul_add]
      have h0 : ((L n : ℝ) ^ 2)⁻¹ * (1 / μ) = (μ * (L n : ℝ) ^ 2)⁻¹ := by
        field_simp [hLpos.ne', hμ_pos.ne']
      rw [h0, add_sub_cancel_left]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.div_ofReal_re]
    have habel := torus2_abel_resolvent_bound (by omega : 2 ≤ L n) hμ_pos.le hνn hc hzn
    have hnum_le : |torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹| ≤
        (1 / 8 + 5 / (16 * c)) / ν n := by
      rw [hres_diff, abs_mul, abs_of_pos (by positivity : 0 < ((L n : ℝ) ^ 2)⁻¹)]
      calc
        _ ≤ ((L n : ℝ) ^ 2)⁻¹ *
            ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (torus2Char (L n) k (z n)) / ((μ + 2 * ν n * torus2Eig (L n) k : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
        _ ≤ ((L n : ℝ) ^ 2)⁻¹ * ((1 / 8 + 5 / (16 * c)) * (L n : ℝ) ^ 2 / ν n) :=
          mul_le_mul_of_nonneg_left habel (by positivity)
        _ = (1 / 8 + 5 / (16 * c)) / ν n := by field_simp [hLpos.ne', hνn.ne']
    have hg0_ge : (Real.log (L n : ℝ) / (2 * Real.pi * ν n)) ≤ torus2Resolvent (L n) μ (ν n) 0 := by
      rw [torus2Resolvent_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n))),
        torus2Eig_zero, mul_zero, add_zero]
      have hD_pos : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) := by positivity
      have hS_ge : (1 / 2 : ℝ) * ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)) ≤
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (μ + 2 * ν n * torus2Eig (L n) k)⁻¹ := by
        exact ((lt_div_iff₀ hD_pos).1 hresn).le
      calc
        Real.log (L n : ℝ) / (2 * Real.pi * ν n)
            = ((L n : ℝ) ^ 2)⁻¹ *
                ((1 / 2 : ℝ) * ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n))) := by
          field_simp [hLpos.ne', hνn.ne', Real.pi_pos.ne']
        _ ≤ ((L n : ℝ) ^ 2)⁻¹ * (μ⁻¹ +
              ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                (μ + 2 * ν n * torus2Eig (L n) k)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [inv_pos.2 hμ_pos]
    have hg0_pos : 0 < torus2Resolvent (L n) μ (ν n) 0 :=
      lt_of_lt_of_le (by positivity) hg0_ge
    rw [abs_div, abs_mul, abs_of_pos hγn,
      abs_of_pos (by positivity : 0 < 1 + γ n * torus2Resolvent (L n) μ (ν n) 0)]
    calc
      γ n * |torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹| /
          (1 + γ n * torus2Resolvent (L n) μ (ν n) 0)
          ≤ γ n * ((1 / 8 + 5 / (16 * c)) / ν n) / (γ n * torus2Resolvent (L n) μ (ν n) 0) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum_le hγn.le) (by positivity) (by linarith)
      _ = ((1 / 8 + 5 / (16 * c)) / ν n) / torus2Resolvent (L n) μ (ν n) 0 := by
        rw [mul_div_mul_left _ _ hγn.ne']
      _ ≤ ((1 / 8 + 5 / (16 * c)) / ν n) / (Real.log (L n : ℝ) / (2 * Real.pi * ν n)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hg0_ge
      _ = (1 / 8 + 5 / (16 * c)) * Real.pi / Real.log (L n : ℝ) * 2 := by
        field_simp [hνn.ne', hlog_pos.ne', Real.pi_pos.ne']
  have hsum := hsub_zero.add hunif
  dsimp only [h] at hsum ⊢
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2PairChain_macroscopic_shortTime_tendsto_zero
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {c : ℝ} (hc : 0 < c) (z : ∀ n, FiniteTorus 2 (L n))
    (hz : ∀ᶠ n in atTop,
      c * (L n : ℝ) ≤ (max (torusDist (L n) (z n 0)) (torusDist (L n) (z n 1)) : ℝ)) :
    let s (n : ℕ) := (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n
    Tendsto (fun n =>
      (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (s n) (some (z n)) none)
      atTop (𝓝 0) := by
  intro s
  obtain ⟨Cg, hCg, hgreen⟩ := torus2_greenSum_asymp
  have hlog : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsqrt : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hlog (max b 0 ^ 2)
      exact ⟨N, fun n hn => (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
  have hinv_sq : Tendsto (fun n => (Real.sqrt (Real.log (L n : ℝ)))⁻¹) atTop (𝓝 0) :=
    hsqrt.inv_tendsto_atTop
  have hupper : Tendsto (fun n =>
      Real.exp 1 * (2 * Real.pi) * (1 + (1 / 8 + 5 / (16 * c))) *
        (Real.sqrt (Real.log (L n : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa using hinv_sq.const_mul (Real.exp 1 * (2 * Real.pi) * (1 + (1 / 8 + 5 / (16 * c))))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hL.eventually_ge_atTop 2] with n hLn
    have hLpos : (0 : ℝ) < L n := by linarith
    have hlog_nn : 0 ≤ Real.log (L n : ℝ) := Real.log_nonneg (by linarith)
    have hνn : 0 < ν n := hν n
    have hs_nn : 0 ≤ s n := by dsimp [s]; positivity
    exact RateChain.semigroup_nonneg _ hs_nn _ _
  · filter_upwards [hL.eventually_ge_atTop 4, hz,
      hlog.eventually_ge_atTop (max 4 (max (4 * Real.pi * Cg) ((3 * Real.pi) ^ 2)))]
      with n hLn hzn hlog_ge
    have hL4 : 4 ≤ L n := by exact_mod_cast hLn
    have hLpos : (0 : ℝ) < L n := Nat.cast_pos.2 (by omega)
    have hlog4 : 4 ≤ Real.log (L n : ℝ) := (le_max_left _ _).trans hlog_ge
    have hlog_Cg : 4 * Real.pi * Cg ≤ Real.log (L n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_ge
    have hlog_3pi : (3 * Real.pi) ^ 2 ≤ Real.log (L n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge
    have hlog_pos : 0 < Real.log (L n : ℝ) := by linarith
    have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (L n : ℝ)) := by
      have : (1 : ℝ) ^ 2 ≤ Real.log (L n : ℝ) := by linarith
      exact Real.le_sqrt_of_sq_le this
    have hsq_ge3pi : 3 * Real.pi ≤ Real.sqrt (Real.log (L n : ℝ)) :=
      Real.le_sqrt_of_sq_le hlog_3pi
    have hsq_pos : 0 < Real.sqrt (Real.log (L n : ℝ)) := by linarith
    have hνn : 0 < ν n := hν n
    have hγn : 0 < γ n := hγ n
    have hs_pos : 0 < s n := by dsimp [s]; positivity
    set μ : ℝ := (s n)⁻¹
    have hμ_pos : 0 < μ := inv_pos.2 hs_pos
    let R := torus2PairChain (L n) (ν n) (γ n) hνn.le hγn.le
    have hmarkov : Real.exp (-1) * R.semigroup (s n) (some (z n)) none ≤
        γ n * torus2Resolvent (L n) μ (ν n) (z n) /
          (1 + γ n * torus2Resolvent (L n) μ (ν n) 0) := by
      let _ : MeasurableSpace (Option (FiniteTorus 2 (L n))) := ⊤
      let _ : DiscreteMeasurableSpace (Option (FiniteTorus 2 (L n))) := ⟨fun _ => trivial⟩
      rw [← (torus2PairChain_laplace_eq (L n) hνn hγn hμ_pos (z n)).2]
      have htail_int : IntegrableOn (fun u => μ * Real.exp (-μ * u)) (Set.Ioi (s n)) :=
        IntegrableOn.mono_set ((integrableOn_Ioi_exp_neg_mul hμ_pos).const_mul μ)
          (Set.Ioi_subset_Ioi hs_pos.le)
      have htail : ∫ u in Set.Ioi (s n), μ * Real.exp (-μ * u) = Real.exp (-1) := by
        have hderiv : ∀ u ∈ Set.Ioi (s n),
            HasDerivAt (fun x : ℝ => -Real.exp (-μ * x)) (μ * Real.exp (-μ * u)) u := by
          intro u _
          have h1 : HasDerivAt (fun x : ℝ => -μ * x) (-μ) u := by
            simpa using (hasDerivAt_id u).const_mul (-μ)
          have h2 := h1.exp.neg
          convert h2 using 1
          ring
        have hcont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-μ * x)) (Set.Ici (s n)) (s n) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousWithinAt
        have htendInf : Tendsto (fun x : ℝ => -Real.exp (-μ * x)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => -μ * x) atTop atBot := by
            have hpos : Tendsto (fun x : ℝ => μ * x) atTop atTop :=
              Filter.Tendsto.const_mul_atTop hμ_pos tendsto_id
            have hcomp : (fun x : ℝ => -μ * x) = Neg.neg ∘ (fun x : ℝ => μ * x) := by
              funext x; simp [neg_mul]
            rw [hcomp]
            exact Filter.tendsto_neg_atTop_atBot.comp hpos
          simpa using (Real.tendsto_exp_atBot.comp h1).neg
        have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv htail_int htendInf
        have hμs : -μ * s n = -1 := by dsimp [μ]; field_simp [hs_pos.ne']
        rw [hval, hμs, zero_sub, neg_neg]
      have hint_all : IntegrableOn
          (fun u => μ * Real.exp (-μ * u) * R.semigroup u (some (z n)) none) (Set.Ioi 0) := by
        have heq : (fun u => μ * Real.exp (-μ * u) * R.semigroup u (some (z n)) none) =
            fun u => Real.exp (-μ * u) * (μ * R.semigroup u (some (z n)) none) := by
          funext u; ring
        rw [heq]
        exact integrableOn_Ioi_exp_mul_bdd (M := μ) hμ_pos
          (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
            (R.hasDerivAt_semigroup' u (some (z n)) none).continuousAt)).aestronglyMeasurable
          fun u hu => by
            have hnn := R.semigroup_nonneg hu.le (some (z n)) none
            have hle1 : R.semigroup u (some (z n)) none ≤ 1 :=
              (Finset.single_le_sum (f := fun y => R.semigroup u (some (z n)) y)
                (fun y _ => R.semigroup_nonneg hu.le _ _)
                (Finset.mem_univ none)).trans_eq (R.semigroup_row_sum _ _)
            rw [abs_mul, abs_of_pos hμ_pos, abs_of_nonneg hnn]
            exact mul_le_of_le_one_right hμ_pos.le hle1
      have hint_tail : IntegrableOn (fun u => μ * Real.exp (-μ * u)) (Set.Ioi (s n)) :=
        htail_int
      calc
        Real.exp (-1) * R.semigroup (s n) (some (z n)) none
            = (∫ u in Set.Ioi (s n), μ * Real.exp (-μ * u)) *
                R.semigroup (s n) (some (z n)) none := by rw [htail]
        _ = ∫ u in Set.Ioi (s n), μ * Real.exp (-μ * u) *
              R.semigroup (s n) (some (z n)) none := (integral_mul_const _ _).symm
        _ ≤ ∫ u in Set.Ioi (s n), μ * Real.exp (-μ * u) *
              R.semigroup u (some (z n)) none := by
          refine setIntegral_mono_on (hint_tail.mul_const _)
            (hint_all.mono_set (Set.Ioi_subset_Ioi hs_pos.le)) measurableSet_Ioi fun u hu => ?_
          exact mul_le_mul_of_nonneg_left
            (torus2PairChain_semigroup_monotone (L n) hνn.le hγn.le (z n)
              hs_pos.le (hs_pos.le.trans hu.out.le) hu.out.le)
            (mul_nonneg hμ_pos.le (Real.exp_pos _).le)
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), μ * Real.exp (-μ * u) *
              R.semigroup u (some (z n)) none := by
          refine setIntegral_mono_set hint_all ?_ (Eventually.of_forall
            (Set.Ioi_subset_Ioi hs_pos.le))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (mul_nonneg hμ_pos.le (Real.exp_pos _).le)
            (R.semigroup_nonneg hu.le _ _)
    have hgz_le : torus2Resolvent (L n) μ (ν n) (z n) ≤
        (Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n := by
      have hres_diff : torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹ =
          ((L n : ℝ) ^ 2)⁻¹ * (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (torus2Char (L n) k (z n)) / ((μ + 2 * ν n * torus2Eig (L n) k : ℝ) : ℂ)).re := by
        unfold torus2Resolvent
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n))),
          torus2Char_zero_left, Complex.one_re, torus2Eig_zero, mul_zero, add_zero, mul_add]
        have h0 : ((L n : ℝ) ^ 2)⁻¹ * (1 / μ) = (μ * (L n : ℝ) ^ 2)⁻¹ := by
          field_simp [hLpos.ne', hμ_pos.ne']
        rw [h0, add_sub_cancel_left]
        congr 1
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [Complex.div_ofReal_re]
      have habel := torus2_abel_resolvent_bound (by omega : 2 ≤ L n) hμ_pos.le hνn hc hzn
      have h1 : torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹ ≤
          (1 / 8 + 5 / (16 * c)) / ν n := by
        calc
          _ ≤ |torus2Resolvent (L n) μ (ν n) (z n) - (μ * (L n : ℝ) ^ 2)⁻¹| := le_abs_self _
          _ ≤ ((L n : ℝ) ^ 2)⁻¹ * ((1 / 8 + 5 / (16 * c)) * (L n : ℝ) ^ 2 / ν n) := by
            rw [hres_diff, abs_mul, abs_of_pos (by positivity : 0 < ((L n : ℝ) ^ 2)⁻¹)]
            exact mul_le_mul_of_nonneg_left
              ((Complex.abs_re_le_norm _).trans habel) (by positivity)
          _ = (1 / 8 + 5 / (16 * c)) / ν n := by field_simp [hLpos.ne', hνn.ne']
      have h2 : (μ * (L n : ℝ) ^ 2)⁻¹ = Real.sqrt (Real.log (L n : ℝ)) / ν n := by
        dsimp [μ, s]
        field_simp [hLpos.ne', hνn.ne']
      rw [h2] at h1
      rw [add_div]
      linarith
    have hg0_ge : Real.log (L n : ℝ) / (2 * Real.pi * ν n) ≤
        torus2Resolvent (L n) μ (ν n) 0 := by
      have hsub := torus2_resolvent_sub_green_le (L n) hμ_pos.le hνn
      have hgr := hgreen (L n) hL4
      have hgreen_ge : (2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cg * (L n : ℝ) ^ 2 ≤
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (torus2Eig (L n) k)⁻¹ := by
        linarith [(abs_le.1 hgr).1]
      have hS_ge : (1 / (2 * ν n)) *
            ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cg * (L n : ℝ) ^ 2) -
          3 * μ * (L n : ℝ) ^ 4 / (8 * (ν n) ^ 2) ≤
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (μ + 2 * ν n * torus2Eig (L n) k)⁻¹ := by
        have h1 : (2 * ν n)⁻¹ * ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) -
            Cg * (L n : ℝ) ^ 2) ≤
            (2 * ν n)⁻¹ * ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (torus2Eig (L n) k)⁻¹ :=
          mul_le_mul_of_nonneg_left hgreen_ge (by positivity)
        have hsum_fac :
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (2 * ν n * torus2Eig (L n) k)⁻¹ =
            (2 * ν n)⁻¹ * ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (torus2Eig (L n) k)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_inv]
        have h2 := hsub.2
        rw [hsum_fac] at h2
        rw [one_div]
        linarith
      have herr1 : Cg * (L n : ℝ) ^ 2 / (2 * ν n) ≤
          (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) := by
        have h1 : Cg * (2 * Real.pi) ≤ Real.log (L n : ℝ) / 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ (L n : ℝ) ^ 2 / (2 * Real.pi * ν n))
        have hL_eq : Cg * (2 * Real.pi) * ((L n : ℝ) ^ 2 / (2 * Real.pi * ν n)) =
            Cg * (L n : ℝ) ^ 2 / (2 * ν n) * 2 := by
          field_simp [hνn.ne', Real.pi_pos.ne']
        have hR_eq : Real.log (L n : ℝ) / 2 * ((L n : ℝ) ^ 2 / (2 * Real.pi * ν n)) =
            (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) := by
          field_simp [hνn.ne', Real.pi_pos.ne']
          ring
        have hCg_nn : 0 ≤ Cg * (L n : ℝ) ^ 2 / (2 * ν n) := by positivity
        linarith
      have herr2 : 3 * μ * (L n : ℝ) ^ 4 / (8 * (ν n) ^ 2) ≤
          (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) := by
        have hμ_eq : 3 * μ * (L n : ℝ) ^ 4 / (8 * (ν n) ^ 2) =
            (3 / (8 * Real.sqrt (Real.log (L n : ℝ)))) * ((L n : ℝ) ^ 2 / ν n) := by
          dsimp [μ, s]
          field_simp [hLpos.ne', hνn.ne', hsq_pos.ne']
        rw [hμ_eq]
        have h1 : 3 / (8 * Real.sqrt (Real.log (L n : ℝ))) ≤
            Real.log (L n : ℝ) / (4 * Real.pi) := by
          have hsq2 : Real.sqrt (Real.log (L n : ℝ)) * Real.sqrt (Real.log (L n : ℝ)) =
              Real.log (L n : ℝ) := Real.mul_self_sqrt hlog_pos.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hsq_ge3pi, hsq_ge1, hsq2, Real.pi_pos]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (L n : ℝ) ^ 2 / ν n)
        calc
          _ ≤ Real.log (L n : ℝ) / (4 * Real.pi) * ((L n : ℝ) ^ 2 / ν n) := h2
          _ = (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) := by
            field_simp [hνn.ne', Real.pi_pos.ne']
      have hS_ge2 : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * ν n) ≤
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (μ + 2 * ν n * torus2Eig (L n) k)⁻¹ := by
        have hlead : (1 / (2 * ν n)) *
            ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cg * (L n : ℝ) ^ 2) =
            (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) -
              Cg * (L n : ℝ) ^ 2 / (2 * ν n) := by
          field_simp [hνn.ne', Real.pi_pos.ne']
        rw [hlead] at hS_ge
        have hquarter : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) -
            (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) -
            (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (4 * Real.pi * ν n) =
            (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * ν n) := by
          field_simp [hνn.ne', Real.pi_pos.ne']
          ring
        linarith
      rw [torus2Resolvent_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n))),
        torus2Eig_zero, mul_zero, add_zero]
      calc
        Real.log (L n : ℝ) / (2 * Real.pi * ν n)
            = ((L n : ℝ) ^ 2)⁻¹ * ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * ν n)) := by
          field_simp [hLpos.ne', hνn.ne', Real.pi_pos.ne']
        _ ≤ ((L n : ℝ) ^ 2)⁻¹ * (μ⁻¹ +
              ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                (μ + 2 * ν n * torus2Eig (L n) k)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith [inv_pos.2 hμ_pos]) (by positivity)
    have hg0_pos : 0 < torus2Resolvent (L n) μ (ν n) 0 :=
      lt_of_lt_of_le (by positivity) hg0_ge
    have hratio_le :
        γ n * torus2Resolvent (L n) μ (ν n) (z n) /
            (1 + γ n * torus2Resolvent (L n) μ (ν n) 0) ≤
          (2 * Real.pi) * (1 + (1 / 8 + 5 / (16 * c))) *
            (Real.sqrt (Real.log (L n : ℝ)))⁻¹ := by
      have hnum_nn : 0 ≤ (Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n := by
        positivity
      calc
        _ ≤ γ n * ((Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n) /
              (1 + γ n * torus2Resolvent (L n) μ (ν n) 0) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgz_le hγn.le) (by positivity)
        _ ≤ γ n * ((Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n) /
              (γ n * torus2Resolvent (L n) μ (ν n) 0) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = ((Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n) /
              torus2Resolvent (L n) μ (ν n) 0 := by
          rw [mul_div_mul_left _ _ hγn.ne']
        _ ≤ ((Real.sqrt (Real.log (L n : ℝ)) + (1 / 8 + 5 / (16 * c))) / ν n) /
              (Real.log (L n : ℝ) / (2 * Real.pi * ν n)) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hg0_ge
        _ ≤ ((Real.sqrt (Real.log (L n : ℝ)) * (1 + (1 / 8 + 5 / (16 * c)))) / ν n) /
              (Real.log (L n : ℝ) / (2 * Real.pi * ν n)) := by
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hνn.le) (by positivity)
          nlinarith [hsq_ge1, show (0 : ℝ) < 1 / 8 + 5 / (16 * c) by positivity]
        _ = (2 * Real.pi) * (1 + (1 / 8 + 5 / (16 * c))) *
              (Real.sqrt (Real.log (L n : ℝ)))⁻¹ := by
          have hsq2 : Real.sqrt (Real.log (L n : ℝ)) ^ 2 = Real.log (L n : ℝ) :=
            Real.sq_sqrt hlog_pos.le
          set r := Real.sqrt (Real.log (L n : ℝ))
          have hr : 0 < r := hsq_pos
          have hr2 : Real.log (L n : ℝ) = r ^ 2 := hsq2.symm
          rw [hr2]
          field_simp [hνn.ne', hr.ne', Real.pi_pos.ne']
    have hmul_e := mul_le_mul_of_nonneg_left (hmarkov.trans hratio_le) (Real.exp_pos 1).le
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hL_eq : Real.exp 1 * (Real.exp (-1) * R.semigroup (s n) (some (z n)) none) =
        R.semigroup (s n) (some (z n)) none := by
      rw [← mul_assoc, he1, one_mul]
    rw [hL_eq] at hmul_e
    linarith

end TwoLineagePairChain


section MonotoneSkorokhod

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem finpartition_card_parts_le_of_le
    {π σ : Finpartition (Finset.univ : Finset α)} (h : π ≤ σ) :
    σ.parts.card ≤ π.parts.card := by
  classical
  let φ : Finset α → Finset α := fun b =>
    if hb : b.Nonempty then σ.part hb.choose else ∅
  have hsub : σ.parts ⊆ π.parts.image φ := by
    intro c hc
    obtain ⟨a, ha⟩ := σ.nonempty_of_mem_parts hc
    have hb_mem : π.part a ∈ π.parts := π.part_mem.2 (Finset.mem_univ a)
    obtain ⟨c', hc', hbc'⟩ := h hb_mem
    have ha_b : a ∈ π.part a := π.mem_part (Finset.mem_univ a)
    have hc_eq : c' = c := σ.eq_of_mem_parts hc' hc (hbc' ha_b) ha
    subst hc_eq
    have hb_ne : (π.part a).Nonempty := ⟨a, ha_b⟩
    have hch_mem : hb_ne.choose ∈ c' := hbc' hb_ne.choose_spec
    refine Finset.mem_image.2 ⟨π.part a, hb_mem, ?_⟩
    dsimp [φ]
    rw [dite_eq_left hb_ne]
    exact σ.part_eq_of_mem hc' hch_mem
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem finpartition_card_parts_lt_of_lt
    {π σ : Finpartition (Finset.univ : Finset α)} (h : π < σ) :
    σ.parts.card < π.parts.card := by
  classical
  have hle : σ.parts.card ≤ π.parts.card := finpartition_card_parts_le_of_le h.le
  refine lt_of_le_of_ne hle fun heq => h.ne ?_
  let φ : Finset α → Finset α := fun b =>
    if hb : b.Nonempty then σ.part hb.choose else ∅
  have hφ_mem : ∀ b ∈ π.parts, φ b ∈ σ.parts ∧ b ⊆ φ b := by
    intro b hb
    have hb_ne : b.Nonempty := π.nonempty_of_mem_parts hb
    obtain ⟨c, hc, hbc⟩ := h.le hb
    have hch : hb_ne.choose ∈ c := hbc hb_ne.choose_spec
    have hφb : φ b = c := by
      dsimp [φ]
      rw [dite_eq_left hb_ne]
      exact σ.part_eq_of_mem hc hch
    rw [hφb]
    exact ⟨hc, hbc⟩
  have hsub : σ.parts ⊆ π.parts.image φ := by
    intro c hc
    obtain ⟨a, ha⟩ := σ.nonempty_of_mem_parts hc
    have hb_mem : π.part a ∈ π.parts := π.part_mem.2 (Finset.mem_univ a)
    obtain ⟨hφm, hφsub⟩ := hφ_mem (π.part a) hb_mem
    have ha_b : a ∈ π.part a := π.mem_part (Finset.mem_univ a)
    have hc_eq : φ (π.part a) = c := σ.eq_of_mem_parts hφm hc (hφsub ha_b) ha
    exact Finset.mem_image.2 ⟨π.part a, hb_mem, hc_eq⟩
  have himg_eq : π.parts.image φ = σ.parts := by
    refine Finset.Subset.antisymm ?_ hsub
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact (hφ_mem b hb).1
  have hinj : Set.InjOn φ (π.parts : Set (Finset α)) := by
    refine Finset.injOn_of_card_image_eq ?_
    rw [himg_eq, heq]
  have hparts_eq : π.parts = σ.parts := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro b hb
      obtain ⟨hφm, hφsub⟩ := hφ_mem b hb
      have hb_eq : b = φ b := by
        refine Finset.Subset.antisymm hφsub fun a ha => ?_
        have hb'_mem : π.part a ∈ π.parts := π.part_mem.2 (Finset.mem_univ a)
        obtain ⟨hφ'm, hφ'sub⟩ := hφ_mem (π.part a) hb'_mem
        have ha_b' : a ∈ π.part a := π.mem_part (Finset.mem_univ a)
        have hφ_eq : φ (π.part a) = φ b := σ.eq_of_mem_parts hφ'm hφm (hφ'sub ha_b') ha
        have hb'_eq : π.part a = b := hinj hb'_mem hb hφ_eq
        rwa [← hb'_eq]
      rwa [hb_eq]
    · intro c hc
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 (hsub hc)
      obtain ⟨hφm, hφsub⟩ := hφ_mem b hb
      have hb_eq : b = c := by
        rw [← hbc]
        refine Finset.Subset.antisymm hφsub fun a ha => ?_
        have hb'_mem : π.part a ∈ π.parts := π.part_mem.2 (Finset.mem_univ a)
        obtain ⟨hφ'm, hφ'sub⟩ := hφ_mem (π.part a) hb'_mem
        have ha_b' : a ∈ π.part a := π.mem_part (Finset.mem_univ a)
        have hφ_eq : φ (π.part a) = φ b := σ.eq_of_mem_parts hφ'm hφm (hφ'sub ha_b') ha
        have hb'_eq : π.part a = b := hinj hb'_mem hb hφ_eq
        rwa [← hb'_eq]
      rwa [← hb_eq]
  exact Finpartition.ext hparts_eq

private def monotoneSeparatedMesh (α : Type*) [Fintype α] [DecidableEq α]
    [MetricSpace (Finpartition (Finset.univ : Finset α))] (T δ : ℝ) :
    Set (D T (Finpartition (Finset.univ : Finset α))) :=
  {f | ∃ n ≤ Fintype.card (Finpartition (Finset.univ : Finset α)),
    ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → Finpartition (Finset.univ : Finset α),
      (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z}

private theorem monotone_mem_separatedMesh_of_no_bad
    [MetricSpace (Finpartition (Finset.univ : Finset α))]
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (h2δ : 2 * δ < T)
    (f : D T (Finpartition (Finset.univ : Finset α))) (hmono : Monotone (⇑f))
    (hstart : f ⟨0, le_rfl, hT.le⟩ = f ⟨δ, hδ.le, by linarith⟩)
    (hend : f ⟨T - δ, by linarith, by linarith⟩ = f ⟨T, hT.le, le_rfl⟩)
    (hstep : ∀ k : Fin (⌊T / δ⌋₊ + 1),
      (f ⟨min T ((k : ℕ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩).parts.card <
      (f ⟨min T (((k : ℕ) + 3 : ℕ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩).parts.card
        + 2) :
    f ∈ monotoneSeparatedMesh α T δ := by
  classical
  let Parts := Finpartition (Finset.univ : Finset α)
  let V : Finset Parts := Finset.univ.filter (fun v => ∃ t : Set.Icc (0 : ℝ) T, f t = v)
  have hV_tot : ∀ u ∈ V, ∀ v ∈ V, u ≤ v ∨ v ≤ u := by
    intro u hu v hv
    obtain ⟨tu, rfl⟩ := (Finset.mem_filter.1 hu).2
    obtain ⟨tv, rfl⟩ := (Finset.mem_filter.1 hv).2
    rcases le_total tu tv with hle | hle
    · exact Or.inl (hmono hle)
    · exact Or.inr (hmono hle)
  let rk : Parts → ℕ := fun v => Fintype.card α - v.parts.card
  have hrk_strict : ∀ u ∈ V, ∀ v ∈ V, u < v → rk u < rk v := by
    intro u _ v _ huv
    have hlt := finpartition_card_parts_lt_of_lt huv
    have hle : u.parts.card ≤ Fintype.card α := by simpa using u.card_parts_le_card
    dsimp [rk]
    omega
  have hrk_inj : Set.InjOn rk (V : Set Parts) := by
    intro u hu v hv heq
    rcases hV_tot u hu v hv with hle | hle
    · rcases hle.eq_or_lt with rfl | hlt
      · rfl
      · exact ((hrk_strict u hu v hv hlt).ne heq).elim
    · rcases hle.eq_or_lt with rfl | hlt
      · rfl
      · exact ((hrk_strict v hv u hu hlt).ne heq.symm).elim
  let R : Finset ℕ := V.image rk
  have hR_card : R.card = V.card := Finset.card_image_of_injOn hrk_inj
  have hV_ne : V.Nonempty := ⟨f ⟨0, le_rfl, hT.le⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, le_rfl, hT.le⟩, rfl⟩⟩⟩
  have hR_pos : 0 < R.card := by rw [hR_card]; exact Finset.card_pos.2 hV_ne
  set r : ℕ := R.card - 1
  have hr_eq : R.card = r + 1 := (Nat.sub_add_cancel hR_pos).symm
  have hr_le : r ≤ Fintype.card Parts := by
    have h1 : V.card ≤ Fintype.card Parts := Finset.card_le_univ V
    omega
  let emb : Fin (r + 1) ↪o ℕ := R.orderEmbOfFin hr_eq
  have hexV (j : Fin (r + 1)) : ∃ v ∈ V, rk v = emb j := by
    have hm : emb j ∈ R := R.orderEmbOfFin_mem hr_eq j
    exact Finset.mem_image.1 hm
  let v : Fin (r + 1) → Parts := fun j => (hexV j).choose
  have hv_mem (j : Fin (r + 1)) : v j ∈ V := (hexV j).choose_spec.1
  have hv_rk (j : Fin (r + 1)) : rk (v j) = emb j := (hexV j).choose_spec.2
  have hv_strict : StrictMono v := by
    intro i j hij
    have hlt : rk (v i) < rk (v j) := by rw [hv_rk i, hv_rk j]; exact emb.strictMono hij
    rcases hV_tot (v i) (hv_mem i) (v j) (hv_mem j) with hle | hle
    · rcases hle.eq_or_lt with he | h
      · exact (hlt.ne (congrArg rk he)).elim
      · exact h
    · rcases hle.eq_or_lt with he | h
      · exact (hlt.ne (congrArg rk he.symm)).elim
      · exact (lt_asymm hlt (hrk_strict (v j) (hv_mem j) (v i) (hv_mem i) h)).elim
  have hv_surj : ∀ t : Set.Icc (0 : ℝ) T, ∃ j : Fin (r + 1), f t = v j := by
    intro t
    have hftV : f t ∈ V := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨t, rfl⟩⟩
    have hrkR : rk (f t) ∈ R := Finset.mem_image.2 ⟨f t, hftV, rfl⟩
    have hrng : rk (f t) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hrkR
    obtain ⟨j, hj⟩ := hrng
    exact ⟨j, hrk_inj hftV (hv_mem j) (hj.symm.trans (hv_rk j).symm)⟩
  have hv0 : v 0 = f ⟨0, le_rfl, hT.le⟩ := by
    obtain ⟨j, hj⟩ := hv_surj ⟨0, le_rfl, hT.le⟩
    have hle : v 0 ≤ v j := hv_strict.monotone (Fin.zero_le j)
    obtain ⟨t0, ht0⟩ := (Finset.mem_filter.1 (hv_mem 0)).2
    have hge : v j ≤ v 0 := by rw [← hj, ← ht0]; exact hmono t0.property.1
    exact le_antisymm hle hge |>.trans hj.symm
  have hvr : v (Fin.last r) = f ⟨T, hT.le, le_rfl⟩ := by
    obtain ⟨j, hj⟩ := hv_surj ⟨T, hT.le, le_rfl⟩
    have hge : v j ≤ v (Fin.last r) := hv_strict.monotone (Fin.le_last j)
    obtain ⟨tr, htr⟩ := (Finset.mem_filter.1 (hv_mem (Fin.last r))).2
    have hle : v (Fin.last r) ≤ v j := by rw [← hj, ← htr]; exact hmono tr.property.2
    exact le_antisymm hle hge |>.trans hj.symm
  let Sset (j : Fin (r + 1)) : Set ℝ :=
    {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) T, v j ≤ f ⟨x, hx⟩}
  have hS_ne (j : Fin (r + 1)) : (Sset j).Nonempty := by
    obtain ⟨t, ht⟩ := (Finset.mem_filter.1 (hv_mem j)).2
    exact ⟨t.1, t.2, ht.symm.le⟩
  have hS_bdd (j : Fin (r + 1)) : BddBelow (Sset j) := ⟨0, fun _ hx => hx.1.1⟩
  let s (j : Fin (r + 1)) : ℝ := sInf (Sset j)
  have hs_nn (j : Fin (r + 1)) : 0 ≤ s j := le_csInf (hS_ne j) (fun _ hx => hx.1.1)
  have hs_le_end (j : Fin (r + 1)) : s j ≤ T - δ := by
    have hmem : T - δ ∈ Sset j := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hend, ← hvr]
      exact hv_strict.monotone (Fin.le_last j)
    exact csInf_le (hS_bdd j) hmem
  let tau (j : Fin (r + 1)) : Set.Icc (0 : ℝ) T := ⟨s j, hs_nn j, by linarith [hs_le_end j]⟩
  have hftau (j : Fin (r + 1)) : f (tau j) = v j := by
    have hle : f (tau j) ≤ v j := by
      obtain ⟨t, ht⟩ := (Finset.mem_filter.1 (hv_mem j)).2
      have hst : tau j ≤ t := csInf_le (hS_bdd j) ⟨t.2, ht.symm.le⟩
      exact (hmono hst).trans ht.le
    have hge : v j ≤ f (tau j) := by
      have hrc : Tendsto (⇑f) (𝓝[>] (tau j)) (𝓝 (f (tau j))) :=
        (isCadlag f).isRightContinuous (tau j)
      rw [nhds_discrete Parts, tendsto_pure] at hrc
      have hopen := mem_nhdsWithin.1 hrc
      obtain ⟨U, hUopen, htauU, hUsub⟩ := hopen
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUopen (tau j) htauU
      obtain ⟨x, hxS, hxlt⟩ := Real.lt_sInf_add_pos (hS_ne j) hε
      obtain ⟨hxIcc, hfx⟩ := hxS
      have hst : s j ≤ x := csInf_le (hS_bdd j) ⟨hxIcc, hfx⟩
      rcases hst.eq_or_lt with heq | hlt
      · have htx : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) T) = tau j := Subtype.ext heq.symm
        rwa [← htx]
      · have hmemU : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) T) ∈ U := by
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]
          change x - s j < ε
          linarith
        have heq_f : f ⟨x, hxIcc⟩ = f (tau j) := hUsub ⟨hmemU, hlt⟩
        rwa [← heq_f]
    exact le_antisymm hle hge
  have hlt_tau_lt (j : Fin (r + 1)) (t : Set.Icc (0 : ℝ) T) (ht : t < tau j) : f t < v j := by
    have hnot : ¬ (v j ≤ f t) := fun hle =>
      (not_le_of_gt ht) (csInf_le (hS_bdd j) ⟨t.2, hle⟩)
    obtain ⟨i, hi⟩ := hv_surj t
    rw [hi] at hnot ⊢
    rcases le_total i j with hij | hij
    · rcases hij.eq_or_lt with rfl | hlt
      · exact (hnot le_rfl).elim
      · exact hv_strict hlt
    · exact (hnot (hv_strict.monotone hij)).elim
  have htau_ge_δ (j : Fin (r + 1)) (hj : 0 < j) : δ ≤ s j := by
    by_contra hlt
    push Not at hlt
    have h1 : f ⟨0, le_rfl, hT.le⟩ < v j := by
      rw [← hv0]; exact hv_strict hj
    have h2 : v j ≤ f ⟨δ, hδ.le, by linarith⟩ := by
      rw [← hftau j]
      exact hmono (show tau j ≤ ⟨δ, hδ.le, by linarith⟩ from hlt.le)
    rw [hstart] at h1
    exact (not_le_of_gt h1) h2
  have htau_gap (j : Fin (r + 1)) (hj : 0 < j) (j' : Fin (r + 1)) (hjj' : j < j') :
      s j + δ ≤ s j' := by
    by_contra hlt
    push Not at hlt
    have hsj_ge : δ ≤ s j := htau_ge_δ j hj
    have hdiv_ge1 : 1 ≤ s j / δ := (one_le_div hδ).2 hsj_ge
    set q : ℕ := ⌊s j / δ⌋₊
    have hq_ge1 : 1 ≤ q := (Nat.one_le_floor_iff (s j / δ)).2 hdiv_ge1
    set k : ℕ := q - 1
    have hk_lt : k < ⌊T / δ⌋₊ + 1 := by
      have hsj_leT : s j / δ ≤ T / δ :=
        div_le_div_of_nonneg_right (by linarith [hs_le_end j]) hδ.le
      have hq_le : q ≤ ⌊T / δ⌋₊ := Nat.floor_mono hsj_leT
      omega
    have hk1_le : ((k + 1 : ℕ) : ℝ) * δ ≤ s j := by
      have hk1 : k + 1 = q := Nat.sub_add_cancel hq_ge1
      rw [hk1]
      exact (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hs_nn j) hδ.le))
    have hsj_lt : s j < ((k + 2 : ℕ) : ℝ) * δ := by
      have hk2 : k + 2 = q + 1 := by omega
      rw [hk2, Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (s j / δ))
    have hak_lt : min T ((k : ℕ) * δ) < s j := by
      have h1 : (k : ℕ) * δ < s j := by
        have : ((k : ℕ) : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        linarith
      exact (min_le_right _ _).trans_lt h1
    have hsj'_le : s j' ≤ min T (((k + 3 : ℕ) : ℝ) * δ) := by
      refine le_min (by linarith [hs_le_end j']) ?_
      have : ((k + 2 : ℕ) : ℝ) * δ + δ = ((k + 3 : ℕ) : ℝ) * δ := by push_cast; ring
      linarith
    let ak : Set.Icc (0 : ℝ) T :=
      ⟨min T ((k : ℕ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩
    let bk : Set.Icc (0 : ℝ) T :=
      ⟨min T (((k + 3 : ℕ) : ℝ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩
    have hfa_lt : f ak < v j := hlt_tau_lt j ak hak_lt
    have hvj_lt : v j < v j' := hv_strict hjj'
    have hvj'_le : v j' ≤ f bk := by rw [← hftau j']; exact hmono hsj'_le
    have hcard1 := finpartition_card_parts_lt_of_lt hfa_lt
    have hcard2 := finpartition_card_parts_lt_of_lt hvj_lt
    have hcard3 := finpartition_card_parts_le_of_le hvj'_le
    have hbad := hstep ⟨k, hk_lt⟩
    change (f ak).parts.card < (f bk).parts.card + 2 at hbad
    omega
  let aVal : Fin (r + 2) → Set.Icc (0 : ℝ) T := fun i =>
    if h0 : i.val = 0 then ⟨0, le_rfl, hT.le⟩
    else if hlast : i.val = r + 1 then ⟨T, hT.le, le_rfl⟩
    else tau ⟨i.val, by omega⟩
  have ha_sep : ∀ i j : Fin (r + 2), i < j → (aVal i : ℝ) + δ ≤ (aVal j : ℝ) := by
    intro i j hij
    have hlt : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · by_cases hjL : j.val = r + 1
      · simp only [aVal, hi0, hjL, ↓reduceDIte, show r + 1 ≠ 0 by omega]
        linarith
      · have hj0 : j.val ≠ 0 := by omega
        simp only [aVal, hi0, hj0, hjL, ↓reduceDIte]
        have hpos : (0 : Fin (r + 1)) < ⟨j.val, by omega⟩ := by
          change 0 < j.val; omega
        simpa using htau_ge_δ ⟨j.val, by omega⟩ hpos
    · have hiL : i.val ≠ r + 1 := by omega
      have hj0 : j.val ≠ 0 := by omega
      by_cases hjL : j.val = r + 1
      · simp only [aVal, hi0, hiL, hjL, ↓reduceDIte, show r + 1 ≠ 0 by omega]
        linarith [hs_le_end ⟨i.val, by omega⟩]
      · simp only [aVal, hi0, hiL, hj0, hjL, ↓reduceDIte]
        have hipos : (0 : Fin (r + 1)) < ⟨i.val, by omega⟩ := by
          change 0 < i.val; omega
        have hij' : (⟨i.val, by omega⟩ : Fin (r + 1)) < ⟨j.val, by omega⟩ := hlt
        exact htau_gap ⟨i.val, by omega⟩ hipos ⟨j.val, by omega⟩ hij'
  let aMesh : StrictTimeMesh r T :=
    ⟨aVal, fun i j hij => Subtype.mk_lt_mk.2
      (lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (ha_sep i j hij)),
      by simp [aVal], by simp [aVal]⟩
  let zMarks : Fin (r + 2) → Parts := fun i =>
    if hlast : i.val = r + 1 then v (Fin.last r)
    else v ⟨i.val, by omega⟩
  refine ⟨r, hr_le, aMesh, zMarks, ha_sep, ?_⟩
  apply External.RandomTrees.Skorokhod.ext
  intro t
  change f t = timeMeshStep aMesh.val aMesh.property.2.1 zMarks t
  unfold timeMeshStep
  set Sidx : Finset (Fin (r + 2)) := Finset.univ.filter (fun i => aMesh.val i ≤ t)
  have hSidx_ne : Sidx.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    change (aVal 0 : ℝ) ≤ (t : ℝ)
    simp [aVal, t.property.1]⟩⟩
  set imax : Fin (r + 2) := Sidx.max' hSidx_ne
  change f t = zMarks imax
  by_cases htT : (t : ℝ) = T
  · have hlast_mem : Fin.last (r + 1) ∈ Sidx := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      change (aVal (Fin.last (r + 1)) : ℝ) ≤ (t : ℝ)
      simp [aVal, htT]⟩
    have himax : imax = Fin.last (r + 1) :=
      le_antisymm (Fin.le_last imax) (Finset.le_max' Sidx _ hlast_mem)
    rw [himax]
    have ht_eq : t = ⟨T, hT.le, le_rfl⟩ := Subtype.ext htT
    rw [ht_eq, ← hvr]
    simp [zMarks]
  · have ht_ltT : (t : ℝ) < T := lt_of_le_of_ne t.property.2 htT
    obtain ⟨j, hj⟩ := hv_surj t
    let jFin : Fin (r + 2) := ⟨j.val, by omega⟩
    have hj_mem : jFin ∈ Sidx := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (aVal jFin : ℝ) ≤ (t : ℝ)
      by_cases hj0 : j.val = 0
      · simp [aVal, jFin, hj0, t.property.1]
      · have hjL : j.val ≠ r + 1 := by omega
        simp only [aVal, jFin, hj0, hjL, ↓reduceDIte]
        exact csInf_le (hS_bdd j) ⟨t.2, hj.symm.le⟩
    have hle_j : ∀ i ∈ Sidx, i ≤ jFin := by
      intro i hi
      have hait : aVal i ≤ t := (Finset.mem_filter.1 hi).2
      by_contra hgt
      push Not at hgt
      have hgtv : j.val < i.val := hgt
      have hi0 : i.val ≠ 0 := by omega
      by_cases hiL : i.val = r + 1
      · have hTle : T ≤ (t : ℝ) := by
          have h := hait
          change (aVal i : ℝ) ≤ (t : ℝ) at h
          dsimp only [aVal] at h
          rw [dite_eq_right hi0, dite_eq_left hiL] at h
          exact h
        linarith
      · have htau_le : tau ⟨i.val, by omega⟩ ≤ t := by
          have h := hait
          change (aVal i : ℝ) ≤ (t : ℝ) at h
          simp only [aVal, hi0, hiL, ↓reduceDIte] at h
          exact h
        have hvi_le : v ⟨i.val, by omega⟩ ≤ f t := by
          rw [← hftau ⟨i.val, by omega⟩]
          exact hmono htau_le
        rw [hj] at hvi_le
        have hvj_lt : v j < v ⟨i.val, by omega⟩ := hv_strict hgtv
        exact (not_le_of_gt hvj_lt) hvi_le
    have himax : imax = jFin := le_antisymm (Finset.max'_le Sidx _ _ hle_j)
      (Finset.le_max' Sidx _ hj_mem)
    rw [himax, hj]
    have hjL : jFin.val ≠ r + 1 := by dsimp [jFin]; omega
    simp [zMarks, jFin, hjL]

private theorem kingman_semigroup_change_le
    (π : Finpartition (Finset.univ : Finset α)) {h : ℝ} (hh : 0 ≤ h) :
    1 - (partitionChain α).semigroup h π π ≤ ((Fintype.card α).choose 2 : ℝ) * h := by
  let R := partitionChain α
  set C : ℝ := ((Fintype.card α).choose 2 : ℝ)
  have hrate_le : R.rate π ≤ C := by
    rw [partitionChain_rate, coalRate_cast_eq_choose]
    dsimp [C]
    exact_mod_cast Nat.choose_le_choose 2 (by simpa using π.card_parts_le_card)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun u => 1 - R.semigroup u π π - C * u)
        (-(R.semigroup s * R.Q) π π - C) s := fun s _ => by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (R.hasDerivAt_semigroup s π π)).sub
      (by simpa using (hasDerivAt_id s).const_mul C)
    convert h1 using 1
    ring
  have hderiv_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) h, -(R.semigroup s * R.Q) π π - C ≤ 0 := by
    intro s hs
    have hmul : (R.semigroup s * R.Q) π π =
        ∑ ρ, R.semigroup s π ρ * R.Q ρ π := Matrix.mul_apply
    have hge : -(R.semigroup s π π * R.rate π) ≤ (R.semigroup s * R.Q) π π := by
      rw [hmul, ← Finset.add_sum_erase _ _ (Finset.mem_univ π)]
      have hdiag : R.Q π π = -R.rate π := by simp [RateChain.rate]
      have hrest : 0 ≤ ∑ ρ ∈ Finset.univ.erase π, R.semigroup s π ρ * R.Q ρ π :=
        Finset.sum_nonneg fun ρ hρ => mul_nonneg (R.semigroup_nonneg hs.1 π ρ)
          (R.off_diag_nonneg ρ π (Finset.mem_erase.1 hρ).1)
      rw [hdiag]
      linarith
    have hP_le1 : R.semigroup s π π ≤ 1 :=
      (Finset.single_le_sum (f := fun σ => R.semigroup s π σ)
        (fun σ _ => R.semigroup_nonneg hs.1 π σ) (Finset.mem_univ π)).trans_eq
        (R.semigroup_row_sum s π)
    have hP_nn : 0 ≤ R.semigroup s π π := R.semigroup_nonneg hs.1 π π
    have hr_nn : 0 ≤ R.rate π := R.rate_nonneg π
    nlinarith
  have hanti : AntitoneOn (fun u => 1 - R.semigroup u π π - C * u) (Set.Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv s (interior_subset hs)).deriv]
        exact hderiv_nonpos s (interior_subset hs))
  have hle := hanti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  dsimp only at hle
  rw [R.semigroup_zero, Matrix.one_apply_eq, mul_zero, sub_self, sub_zero] at hle
  linarith

private theorem kingman_semigroup_two_drop_le
    (π : Finpartition (Finset.univ : Finset α)) {h : ℝ} (hh : 0 ≤ h) :
    ∑ σ with σ.parts.card + 2 ≤ π.parts.card, (partitionChain α).semigroup h π σ ≤
      ((Fintype.card α).choose 2 : ℝ) ^ 2 * h ^ 2 := by
  let R := partitionChain α
  set C : ℝ := ((Fintype.card α).choose 2 : ℝ)
  have hC_nn : 0 ≤ C := Nat.cast_nonneg _
  let S2 : Finset (Finpartition (Finset.univ : Finset α)) :=
    Finset.univ.filter (fun σ => σ.parts.card + 2 ≤ π.parts.card)
  let g : ℝ → ℝ := fun u => ∑ σ ∈ S2, R.semigroup u π σ
  have hg0 : g 0 = 0 := by
    dsimp [g]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : π ≠ σ := by
      intro heq
      subst heq
      have := (Finset.mem_filter.1 hσ).2
      omega
    rw [R.semigroup_zero, Matrix.one_apply_ne hne]
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun u => g u - C ^ 2 * u ^ 2)
        ((∑ σ ∈ S2, (R.semigroup s * R.Q) π σ) - 2 * C ^ 2 * s) s := by
    intro s _
    have h1 : HasDerivAt g (∑ σ ∈ S2, (R.semigroup s * R.Q) π σ) s :=
      HasDerivAt.fun_sum fun σ _ => R.hasDerivAt_semigroup s π σ
    have h2 : HasDerivAt (fun u : ℝ => C ^ 2 * u ^ 2) (2 * C ^ 2 * s) s := by
      have h := ((hasDerivAt_pow 2 s).const_mul (C ^ 2))
      convert h using 1
      ring
    exact h1.sub h2
  have hderiv_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) h,
      (∑ σ ∈ S2, (R.semigroup s * R.Q) π σ) - 2 * C ^ 2 * s ≤ 0 := by
    intro s hs
    have hswap : ∑ σ ∈ S2, (R.semigroup s * R.Q) π σ =
        ∑ ρ : Finpartition (Finset.univ : Finset α),
          R.semigroup s π ρ * ∑ σ ∈ S2, R.Q ρ σ := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hrow_le : ∀ ρ : Finpartition (Finset.univ : Finset α),
        R.semigroup s π ρ * ∑ σ ∈ S2, R.Q ρ σ ≤
          if ρ = π then 0 else C * R.semigroup s π ρ := by
      intro ρ
      by_cases hρπ : ρ = π
      · rw [ite_eq_left hρπ, hρπ]
        have hsum0 : ∑ σ ∈ S2, R.Q π σ = 0 := by
          refine Finset.sum_eq_zero fun σ hσ => ?_
          have hcard : σ.parts.card + 2 ≤ π.parts.card := (Finset.mem_filter.1 hσ).2
          have hne : π ≠ σ := fun heq => by subst heq; omega
          by_contra hq
          have hm := mem_merges_of_Q_ne_zero hne hq
          have := card_parts_of_mem_merges hm
          omega
        rw [hsum0, mul_zero]
      · rw [ite_eq_right hρπ]
        by_cases hρS2 : ρ ∈ S2
        · have hsum0 : ∑ σ ∈ S2, R.Q ρ σ = 0 := by
            have hcompl0 : ∑ σ ∈ Finset.univ \ S2, R.Q ρ σ = 0 := by
              refine Finset.sum_eq_zero fun σ hσ => ?_
              have hnot : ¬ (σ.parts.card + 2 ≤ π.parts.card) := by
                intro hle
                exact (Finset.mem_sdiff.1 hσ).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
              have hρ_le : ρ.parts.card + 2 ≤ π.parts.card := (Finset.mem_filter.1 hρS2).2
              have hne : ρ ≠ σ := fun heq => hnot (heq ▸ hρ_le)
              by_contra hq
              have hm := mem_merges_of_Q_ne_zero hne hq
              have := card_parts_of_mem_merges hm
              exact hnot (by omega)
            have htot := R.row_sum ρ
            rw [← Finset.sum_sdiff (Finset.subset_univ S2), hcompl0, zero_add] at htot
            exact htot
          rw [hsum0, mul_zero]
          exact mul_nonneg hC_nn (R.semigroup_nonneg hs.1 π ρ)
        · have hsum_le : ∑ σ ∈ S2, R.Q ρ σ ≤ C := by
            have hle_rate : ∑ σ ∈ S2, R.Q ρ σ ≤ R.rate ρ := by
              have htot := R.row_sum ρ
              have hρ_in : ρ ∈ Finset.univ \ S2 :=
                Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hρS2⟩
              rw [← Finset.sum_sdiff (Finset.subset_univ S2),
                ← Finset.add_sum_erase _ _ hρ_in] at htot
              have hdiag : R.Q ρ ρ = -R.rate ρ := by simp [RateChain.rate]
              have hrest : 0 ≤ ∑ σ ∈ (Finset.univ \ S2).erase ρ, R.Q ρ σ :=
                Finset.sum_nonneg fun σ hσ => R.off_diag_nonneg ρ σ
                  (Ne.symm (Finset.mem_erase.1 hσ).1)
              linarith
            have hrate_le : R.rate ρ ≤ C := by
              rw [partitionChain_rate, coalRate_cast_eq_choose]
              dsimp [C]
              exact_mod_cast Nat.choose_le_choose 2 (by simpa using ρ.card_parts_le_card)
            exact hle_rate.trans hrate_le
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left hsum_le (R.semigroup_nonneg hs.1 π ρ)
    have hsum_bd : ∑ ρ, R.semigroup s π ρ * ∑ σ ∈ S2, R.Q ρ σ ≤ C * (1 - R.semigroup s π π) := by
      calc
        _ ≤ ∑ ρ, if ρ = π then 0 else C * R.semigroup s π ρ :=
          Finset.sum_le_sum fun ρ _ => hrow_le ρ
        _ = C * ∑ ρ ∈ Finset.univ.erase π, R.semigroup s π ρ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π), ite_eq_left rfl, zero_add,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ hρ => by rw [ite_eq_right (Finset.mem_erase.1 hρ).1]
        _ = C * (1 - R.semigroup s π π) := by
          have htot := R.semigroup_row_sum s π
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at htot
          congr 1
          linarith
    have hchg := kingman_semigroup_change_le π hs.1
    nlinarith [hs.1, hC_nn]
  have hanti : AntitoneOn (fun u => g u - C ^ 2 * u ^ 2) (Set.Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv s (interior_subset hs)).deriv]
        exact hderiv_nonpos s (interior_subset hs))
  have hle := hanti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  dsimp only at hle
  rw [hg0] at hle
  linarith

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_kingman_skorokhod_of_monotone_fdd
    [MetricSpace (Finpartition (Finset.univ : Finset α))]
    [SecondCountableTopology (Finpartition (Finset.univ : Finset α))]
    [BorelSpace (Finpartition (Finset.univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (Finset.univ : Finset α)))]
    [BorelSpace (D T (Finpartition (Finset.univ : Finset α)))]
    (μ : ℕ → ProbabilityMeasure (D T (Finpartition (Finset.univ : Finset α))))
    (hmesh_ae : ∀ n, ∀ᵐ f ∂(μ n : Measure (D T (Finpartition (Finset.univ : Finset α)))),
      f ∈ finiteMeshPaths T (Finpartition (Finset.univ : Finset α)) ∧ Monotone (⇑f))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t →
      ∀ y : Fin m → Finpartition (Finset.univ : Finset α),
        Tendsto (fun n => (μ n : Measure (D T _)).real {f | ∀ i, f (t i) = y i}) atTop
          (𝓝 (((partitionChain α).pathProbabilityMeasure ⊥ hT :
            Measure (D T _)).real {f | ∀ i, f (t i) = y i}))) :
    Tendsto μ atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  classical
  let Parts := Finpartition (Finset.univ : Finset α)
  let R := partitionChain α
  let ν : ProbabilityMeasure (D T Parts) := R.pathProbabilityMeasure ⊥ hT
  set C : ℝ := ((Fintype.card α).choose 2 : ℝ)
  have hC_nn : 0 ≤ C := Nat.cast_nonneg _
  have h2time_event : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v →
      ∀ (P : Parts → Parts → Prop),
      Tendsto (fun n => (μ n : Measure (D T Parts)).real {f | P (f u) (f v)}) atTop
        (𝓝 ((ν : Measure (D T Parts)).real {f | P (f u) (f v)})) := by
    intro u v huv P
    let E (f : D T Parts) (i : Fin 2) : Parts := f (![u, v] i)
    have hE : Measurable E := measurable_pi_iff.2 fun i => measurable_skorokhod_eval_finite _
    let B : Finset (Fin 2 → Parts) := Finset.univ.filter (fun z => P (z 0) (z 1))
    have hpre : E ⁻¹' (B : Set (Fin 2 → Parts)) = {f | P (f u) (f v)} := by
      ext f; simp [E, B]
    have hsum_meas (m : Measure (D T Parts)) [IsFiniteMeasure m] :
        m.real {f | P (f u) (f v)} =
          ∑ z ∈ B, m.real {f | ∀ i : Fin 2, f (![u, v] i) = z i} := by
      rw [← hpre, ← map_measureReal_apply hE B.finite_toSet.measurableSet,
        ← sum_measureReal_singleton B]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_measureReal_apply hE (measurableSet_singleton z)]
      congr 1; ext f; simp [E, funext_iff]
    have hfun : (fun n => (μ n : Measure (D T Parts)).real {f | P (f u) (f v)}) =
        fun n => ∑ z ∈ B, (μ n : Measure (D T Parts)).real {f | ∀ i : Fin 2, f (![u, v] i) = z i} :=
      funext fun n => hsum_meas (μ n : Measure (D T Parts))
    rw [hfun, hsum_meas (ν : Measure (D T Parts))]
    refine tendsto_finsetSum B fun z _ => ?_
    exact hfdd ![u, v] (Fin.monotone_iff_le_succ.2 fun i => Fin.fin_one_eq_zero i ▸ huv) z
  have hν_mismatch (u v : Set.Icc (0 : ℝ) T) (huv : u ≤ v) :
      (ν : Measure (D T Parts)).real (pathMismatch u v) ≤ C * ((v : ℝ) - (u : ℝ)) := by
    rw [measureReal_pathMismatch]
    have hterm (z : Fin 2 → Parts) :
        (ν : Measure (D T Parts)).real {f | ∀ i, f (![u, v] i) = z i} =
          R.semigroup (u : ℝ) ⊥ (z 0) * R.semigroup ((v : ℝ) - (u : ℝ)) (z 0) (z 1) := by
      rw [R.pathProbabilityMeasure_real_cylinder ⊥ hT ![u, v]
        (Fin.monotone_iff_le_succ.2 fun i => Fin.fin_one_eq_zero i ▸ huv) z]
      simp only [RateChain.fddMass, Fin.prod_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin 2 → Parts => z 0 ≠ z 1),
          R.semigroup (u : ℝ) ⊥ (z 0) * R.semigroup ((v : ℝ) - (u : ℝ)) (z 0) (z 1) =
        ∑ π : Parts, R.semigroup (u : ℝ) ⊥ π *
          (1 - R.semigroup ((v : ℝ) - (u : ℝ)) π π) := by
      let e : (Parts × Parts) ≃ (Fin 2 → Parts) :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun z => (z 0, z 1)
          left_inv := fun p => by cases p; rfl
          right_inv := fun z => funext fun i => by fin_cases i <;> rfl }
      rw [Finset.sum_filter, ← Equiv.sum_comp e]
      simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      have htot := R.semigroup_row_sum ((v : ℝ) - (u : ℝ)) π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at htot
      have hsum_ne : ∑ σ : Parts, (if π ≠ σ then
            R.semigroup (u : ℝ) ⊥ π * R.semigroup ((v : ℝ) - (u : ℝ)) π σ else 0) =
          R.semigroup (u : ℝ) ⊥ π * ∑ σ ∈ Finset.univ.erase π,
            R.semigroup ((v : ℝ) - (u : ℝ)) π σ := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ π),
          ite_eq_right (not_not.2 rfl), zero_add]
        refine Finset.sum_congr rfl fun σ hσ => by
          rw [ite_eq_left (Ne.symm (Finset.mem_erase.1 hσ).1)]
      calc
        _ = ∑ σ : Parts, (if π ≠ σ then
              R.semigroup (u : ℝ) ⊥ π * R.semigroup ((v : ℝ) - (u : ℝ)) π σ else 0) :=
          Finset.sum_congr rfl fun σ _ => by by_cases h : π = σ <;> simp [h]
        _ = R.semigroup (u : ℝ) ⊥ π * ∑ σ ∈ Finset.univ.erase π,
              R.semigroup ((v : ℝ) - (u : ℝ)) π σ := hsum_ne
        _ = R.semigroup (u : ℝ) ⊥ π * (1 - R.semigroup ((v : ℝ) - (u : ℝ)) π π) := by
          congr 1; linarith
    rw [hbij]
    calc
      ∑ π : Parts, R.semigroup (u : ℝ) ⊥ π * (1 - R.semigroup ((v : ℝ) - (u : ℝ)) π π)
          ≤ ∑ π : Parts, R.semigroup (u : ℝ) ⊥ π * (C * ((v : ℝ) - (u : ℝ))) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
          (kingman_semigroup_change_le π (sub_nonneg.2 huv))
          (R.semigroup_nonneg u.property.1 ⊥ π)
      _ = C * ((v : ℝ) - (u : ℝ)) := by
        rw [← Finset.sum_mul, R.semigroup_row_sum, one_mul]
  have hν_twodrop (u v : Set.Icc (0 : ℝ) T) (huv : u ≤ v) :
      (ν : Measure (D T Parts)).real {f | (f v).parts.card + 2 ≤ (f u).parts.card} ≤
        C ^ 2 * ((v : ℝ) - (u : ℝ)) ^ 2 := by
    let E (f : D T Parts) (i : Fin 2) : Parts := f (![u, v] i)
    have hE : Measurable E := measurable_pi_iff.2 fun i => measurable_skorokhod_eval_finite _
    let B : Finset (Fin 2 → Parts) :=
      Finset.univ.filter (fun z => (z 1).parts.card + 2 ≤ (z 0).parts.card)
    have hpre : E ⁻¹' (B : Set (Fin 2 → Parts)) =
        {f | (f v).parts.card + 2 ≤ (f u).parts.card} := by
      ext f; simp [E, B]
    rw [← hpre, ← map_measureReal_apply hE B.finite_toSet.measurableSet,
      ← sum_measureReal_singleton B]
    have hterm (z : Fin 2 → Parts) :
        ((ν : Measure (D T Parts)).map E).real {z} =
          R.semigroup (u : ℝ) ⊥ (z 0) * R.semigroup ((v : ℝ) - (u : ℝ)) (z 0) (z 1) := by
      rw [map_measureReal_apply hE (measurableSet_singleton z)]
      have heq : E ⁻¹' {z} = {f | ∀ i, f (![u, v] i) = z i} := by
        ext f; simp [E, funext_iff]
      rw [heq, R.pathProbabilityMeasure_real_cylinder ⊥ hT ![u, v]
        (Fin.monotone_iff_le_succ.2 fun i => Fin.fin_one_eq_zero i ▸ huv) z]
      simp only [RateChain.fddMass, Fin.prod_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    let e : (Parts × Parts) ≃ (Fin 2 → Parts) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun z => (z 0, z 1)
        left_inv := fun p => by cases p; rfl
        right_inv := fun z => funext fun i => by fin_cases i <;> rfl }
    rw [Finset.sum_filter, ← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.sum_prod_type]
    calc
      ∑ π : Parts, ∑ σ : Parts,
          (if σ.parts.card + 2 ≤ π.parts.card then
            R.semigroup (u : ℝ) ⊥ π * R.semigroup ((v : ℝ) - (u : ℝ)) π σ else 0)
          = ∑ π : Parts, R.semigroup (u : ℝ) ⊥ π *
              ∑ σ with σ.parts.card + 2 ≤ π.parts.card, R.semigroup ((v : ℝ) - (u : ℝ)) π σ := by
        refine Finset.sum_congr rfl fun π _ => by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      _ ≤ ∑ π : Parts, R.semigroup (u : ℝ) ⊥ π * (C ^ 2 * ((v : ℝ) - (u : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
          (kingman_semigroup_two_drop_le π (sub_nonneg.2 huv))
          (R.semigroup_nonneg u.property.1 ⊥ π)
      _ = C ^ 2 * ((v : ℝ) - (u : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, R.semigroup_row_sum, one_mul]
  have hcompact_ev : ∀ ζ : ℝ≥0∞, 0 < ζ →
      ∃ K : Set (D T Parts), IsCompact K ∧ K ⊆ finiteMeshPaths T Parts ∧
        ∀ᶠ n in atTop, (μ n : Measure (D T Parts)) Kᶜ ≤ ζ := by
    intro ζ hζ
    obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    set Mconst : ℝ := 2 * C + 9 * C ^ 2 * (T + 1) + 1
    have hMpos : 0 < Mconst := by dsimp [Mconst]; positivity
    set δ : ℝ := min (T / 4) (min 1 (b / (2 * Mconst)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min one_pos (by positivity))
    have h2δ : 2 * δ < T := by
      have : δ ≤ T / 4 := min_le_left _ _
      linarith
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδb : δ ≤ b / (2 * Mconst) := (min_le_right _ _).trans (min_le_right _ _)
    let u0 : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    let uδ : Set.Icc (0 : ℝ) T := ⟨δ, hδ_pos.le, by linarith⟩
    let vδ : Set.Icc (0 : ℝ) T := ⟨T - δ, by linarith, by linarith⟩
    let vT : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    let ak (k : Fin (⌊T / δ⌋₊ + 1)) : Set.Icc (0 : ℝ) T :=
      ⟨min T ((k : ℕ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩
    let bk (k : Fin (⌊T / δ⌋₊ + 1)) : Set.Icc (0 : ℝ) T :=
      ⟨min T (((k : ℕ) + 3 : ℕ) * δ), le_min hT.le (by positivity), min_le_left _ _⟩
    have hak_le (k : Fin (⌊T / δ⌋₊ + 1)) : ak k ≤ bk k :=
      min_le_min_left T (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (k : ℕ) ≤ k + 3))
        hδ_pos.le)
    have hgap_k (k : Fin (⌊T / δ⌋₊ + 1)) : (bk k : ℝ) - (ak k : ℝ) ≤ 3 * δ := by
      dsimp [ak, bk]
      by_cases h1 : T ≤ (k : ℕ) * δ
      · have h2 : T ≤ ((k : ℕ) + 3 : ℕ) * δ := by push_cast; linarith
        rw [min_eq_left h1, min_eq_left h2, sub_self]
        linarith
      · push Not at h1
        rw [min_eq_right h1.le]
        have h2 : min T (((k : ℕ) + 3 : ℕ) * δ) ≤ ((k : ℕ) + 3 : ℕ) * δ := min_le_right _ _
        have h3 : (((k : ℕ) + 3 : ℕ) : ℝ) * δ = ((k : ℕ) : ℝ) * δ + 3 * δ := by push_cast; ring
        linarith
    let badSum (m : Measure (D T Parts)) : ℝ :=
      m.real (pathMismatch u0 uδ) + m.real (pathMismatch vδ vT) +
        ∑ k : Fin (⌊T / δ⌋₊ + 1),
          m.real {f | (f (bk k)).parts.card + 2 ≤ (f (ak k)).parts.card}
    have hu0δ : u0 ≤ uδ := Subtype.mk_le_mk.2 hδ_pos.le
    have hvδT : vδ ≤ vT := Subtype.mk_le_mk.2 (by linarith)
    have hbad_ν : badSum (ν : Measure (D T Parts)) < b := by
      have h1 : (ν : Measure (D T Parts)).real (pathMismatch u0 uδ) ≤ C * δ := by
        simpa [u0, uδ] using hν_mismatch u0 uδ hu0δ
      have h2 : (ν : Measure (D T Parts)).real (pathMismatch vδ vT) ≤ C * δ := by
        have := hν_mismatch vδ vT hvδT
        simpa [vδ, vT] using this
      have h3 : ∑ k : Fin (⌊T / δ⌋₊ + 1),
            (ν : Measure (D T Parts)).real {f | (f (bk k)).parts.card + 2 ≤ (f (ak k)).parts.card} ≤
          9 * C ^ 2 * (T + 1) * δ := by
        calc
          _ ≤ ∑ k : Fin (⌊T / δ⌋₊ + 1), C ^ 2 * (3 * δ) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => (hν_twodrop (ak k) (bk k) (hak_le k)).trans ?_
            have hnn : 0 ≤ (bk k : ℝ) - (ak k : ℝ) := sub_nonneg.2 (hak_le k)
            gcongr
            exact hgap_k k
          _ = ((⌊T / δ⌋₊ + 1 : ℕ) : ℝ) * (9 * C ^ 2 * δ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          _ ≤ (T / δ + 1) * (9 * C ^ 2 * δ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast
            linarith [Nat.floor_le (div_nonneg hT.le hδ_pos.le)]
          _ = 9 * C ^ 2 * (T + δ) * δ := by field_simp [hδ_pos.ne']
          _ ≤ 9 * C ^ 2 * (T + 1) * δ := by gcongr
      have htot : badSum (ν : Measure (D T Parts)) ≤ (2 * C + 9 * C ^ 2 * (T + 1)) * δ := by
        dsimp [badSum]; linarith
      have hlt : (2 * C + 9 * C ^ 2 * (T + 1)) * δ < Mconst * δ :=
        mul_lt_mul_of_pos_right (by dsimp [Mconst]; linarith) hδ_pos
      have hMb : Mconst * δ ≤ b / 2 := by
        have h := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Mconst)).1 hδb
        linarith
      linarith
    have hbad_lim : Tendsto (fun n => badSum (μ n : Measure (D T Parts))) atTop
        (𝓝 (badSum (ν : Measure (D T Parts)))) := by
      dsimp [badSum]
      refine ((h2time_event u0 uδ hu0δ (fun a b => a ≠ b)).add
        (h2time_event vδ vT hvδT (fun a b => a ≠ b))).add ?_
      exact tendsto_finsetSum Finset.univ fun k _ =>
        h2time_event (ak k) (bk k) (hak_le k) (fun a b => b.parts.card + 2 ≤ a.parts.card)
    have hK_comp : IsCompact (monotoneSeparatedMesh α T δ) :=
      isCompact_separated_timeMeshPaths hδ_pos (Fintype.card Parts)
    have hK_sub : monotoneSeparatedMesh α T δ ⊆ finiteMeshPaths T Parts := by
      rintro _ ⟨n, _, a, z, _, rfl⟩
      exact Set.mem_iUnion.2 ⟨n, (a, z), rfl⟩
    refine ⟨monotoneSeparatedMesh α T δ, hK_comp, hK_sub, ?_⟩
    filter_upwards [(tendsto_order.1 hbad_lim).2 b hbad_ν] with n hn
    have hsub_ae : ∀ᵐ f ∂(μ n : Measure (D T Parts)),
        f ∈ (monotoneSeparatedMesh α T δ)ᶜ →
          f ∈ pathMismatch u0 uδ ∪ pathMismatch vδ vT ∪
            ⋃ k : Fin (⌊T / δ⌋₊ + 1), {g | (g (bk k)).parts.card + 2 ≤ (g (ak k)).parts.card} := by
      filter_upwards [hmesh_ae n] with f hf hnot
      by_contra hnone
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, pathMismatch,
        Set.mem_ofPred_eq, not_not, not_le] at hnone
      exact hnot (monotone_mem_separatedMesh_of_no_bad hT hδ_pos h2δ f hf.2
        hnone.1.1 hnone.1.2 hnone.2)
    have hmeas_le : (μ n : Measure (D T Parts)).real (monotoneSeparatedMesh α T δ)ᶜ ≤
        badSum (μ n : Measure (D T Parts)) := by
      have h1 : (μ n : Measure (D T Parts)) (monotoneSeparatedMesh α T δ)ᶜ ≤
          (μ n : Measure (D T Parts)) (pathMismatch u0 uδ) +
            (μ n : Measure (D T Parts)) (pathMismatch vδ vT) +
            ∑ k : Fin (⌊T / δ⌋₊ + 1),
              (μ n : Measure (D T Parts)) {g | (g (bk k)).parts.card + 2 ≤ (g (ak k)).parts.card} :=
        (measure_mono_ae hsub_ae).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le _ _)))
      have hne1 : (μ n : Measure (D T Parts)) (pathMismatch u0 uδ) ≠ ⊤ := measure_ne_top _ _
      have hne2 : (μ n : Measure (D T Parts)) (pathMismatch vδ vT) ≠ ⊤ := measure_ne_top _ _
      have hne3 : ∑ k : Fin (⌊T / δ⌋₊ + 1),
          (μ n : Measure (D T Parts)) {g | (g (bk k)).parts.card + 2 ≤ (g (ak k)).parts.card} ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _
      have hne12 : (μ n : Measure (D T Parts)) (pathMismatch u0 uδ) +
          (μ n : Measure (D T Parts)) (pathMismatch vδ vT) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hne1, hne2⟩
      have hne123 := ENNReal.add_ne_top.2 ⟨hne12, hne3⟩
      have hreal := ENNReal.toReal_mono hne123 h1
      rw [ENNReal.toReal_add hne12 hne3, ENNReal.toReal_add hne1 hne2,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hreal
      exact hreal
    have hle_b : (μ n : Measure (D T Parts)).real (monotoneSeparatedMesh α T δ)ᶜ ≤ b :=
      hmeas_le.trans hn.le
    have hof := ENNReal.ofReal_le_ofReal hle_b
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
    exact hof.trans (by simpa using hbζ.le)
  have htight : IsTightMeasureSet (Set.range fun n => (μ n : Measure (D T Parts))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ζ hζ
    obtain ⟨K0, hK0, _, hev⟩ := hcompact_ev ζ hζ
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    let Cset (j : ℕ) : Set (D T Parts) :=
      {f | ∃ k ≤ j, ∃ a : StrictTimeMesh k T, ∃ z : Fin (k + 2) → Parts,
        (∀ i l, i < l → (a.val i : ℝ) + d j ≤ (a.val l : ℝ)) ∧ f = timeMeshPath a z}
    have hC_comp (j : ℕ) : IsCompact (Cset j) :=
      isCompact_separated_timeMeshPaths (by dsimp [d]; positivity) j
    have hC_mono : Monotone Cset := by
      intro j1 j2 hj f hf
      obtain ⟨k, hk, a, z, hsep, rfl⟩ := hf
      refine ⟨k, hk.trans hj, a, z, fun i l hil => ?_, rfl⟩
      have hd_le : d j2 ≤ d j1 := by
        dsimp [d]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      linarith [hsep i l hil]
    have hC_union : finiteMeshPaths T Parts = ⋃ j : ℕ, Cset j := by
      ext f
      constructor
      · intro hf
        obtain ⟨k, ⟨a, z⟩, rfl⟩ := Set.mem_iUnion.1 hf
        have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hsmall : ∀ᶠ j in atTop, ∀ i l : Fin (k + 2), i < l →
            (a.val i : ℝ) + d j ≤ (a.val l : ℝ) := by
          refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
          by_cases hil : i < l
          · have hgap : 0 < (a.val l : ℝ) - (a.val i : ℝ) := sub_pos.2 (a.property.1 hil)
            exact (hd0.eventually_lt_const hgap).mono fun j hj _ => by linarith
          · exact Eventually.of_forall fun _ h => (hil h).elim
        obtain ⟨j, hjk, hj⟩ := ((eventually_ge_atTop k).and hsmall).exists
        exact Set.mem_iUnion.2 ⟨j, k, hjk, a, z, hj, rfl⟩
      · intro hf
        obtain ⟨j, k, _, a, z, _, rfl⟩ := Set.mem_iUnion.1 hf
        exact Set.mem_iUnion.2 ⟨k, (a, z), rfl⟩
    have hex_single (n : Fin N0) : ∃ j : ℕ, (μ n.val : Measure (D T Parts)) (Cset j)ᶜ ≤ ζ := by
      have hfull : (μ n.val : Measure (D T Parts)) (⋃ j : ℕ, Cset j) = 1 := by
        rw [← hC_union]
        have hcompl : (μ n.val : Measure (D T Parts)) (finiteMeshPaths T Parts)ᶜ = 0 :=
          ae_iff.1 ((hmesh_ae n.val).mono fun _ hf => hf.1)
        have htot := measure_add_measure_compl (μ := (μ n.val : Measure (D T Parts)))
          (measurableSet_finiteMeshPaths (T := T) (A := Parts))
        rw [hcompl, add_zero, measure_univ] at htot
        exact htot
      have hlim := tendsto_measure_iUnion_atTop (μ := (μ n.val : Measure (D T Parts))) hC_mono
      rw [hfull] at hlim
      have hcompl_lim : Tendsto (fun j => (μ n.val : Measure (D T Parts)) (Cset j)ᶜ)
          atTop (𝓝 0) := by
        have hsub : ∀ j, (μ n.val : Measure (D T Parts)) (Cset j)ᶜ =
            1 - (μ n.val : Measure (D T Parts)) (Cset j) := fun j => by
          rw [measure_compl (hC_comp j).isClosed.measurableSet (measure_ne_top _ _), measure_univ]
        simp_rw [hsub]
        simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim
          (Or.inr ENNReal.one_ne_top)
      obtain ⟨j, hj⟩ := ((tendsto_order.1 hcompl_lim).2 ζ hζ).exists
      exact ⟨j, hj.le⟩
    choose jFn hjFn using hex_single
    let K : Set (D T Parts) := K0 ∪ ⋃ n : Fin N0, Cset (jFn n)
    have hK_comp : IsCompact K := hK0.union (isCompact_iUnion fun n => hC_comp (jFn n))
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N0
    · exact (measure_mono (Set.compl_subset_compl.2
        ((Set.subset_iUnion (fun i : Fin N0 => Cset (jFn i)) ⟨n, hn⟩).trans
          Set.subset_union_right))).trans (hjFn ⟨n, hn⟩)
    · exact (measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)).trans
        (hN0 n (le_of_not_gt hn))
  refine tendsto_skorokhod_probabilityMeasure_of_tight_fdd hT.le μ ν htight hcompact_ev
    (R.pathProbabilityMeasure_ae_finiteMesh ⊥ hT) ?_ ?_
  · intro t ht0 htT ζ hζ
    obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    set δ : ℝ := min (min (t / 2) ((T - t) / 2)) (b / (4 * (C + 1)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    have hδ_t : δ ≤ t / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_Tt : δ ≤ (T - t) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_b : δ ≤ b / (4 * (C + 1)) := min_le_right _ _
    let u : Set.Icc (0 : ℝ) T := ⟨t - δ, by linarith, by linarith⟩
    let v : Set.Icc (0 : ℝ) T := ⟨t + δ, by linarith, by linarith⟩
    have huv : u ≤ v := Subtype.mk_le_mk.2 (by linarith)
    have hν_lt : (ν : Measure (D T Parts)).real (pathMismatch u v) < b := by
      have h1 := hν_mismatch u v huv
      have h2 : (v : ℝ) - (u : ℝ) = 2 * δ := by dsimp [u, v]; ring
      rw [h2] at h1
      have h3 : 4 * (C + 1) * δ ≤ b := (le_div_iff₀' (by positivity)).1 hδ_b
      have h4 : (2 * C) * δ < (4 * (C + 1)) * δ :=
        mul_lt_mul_of_pos_right (by linarith) hδ_pos
      linarith
    have hlim := h2time_event u v huv (fun a b => a ≠ b)
    refine ⟨δ, hδ_pos, ?_⟩
    filter_upwards [(tendsto_order.1 hlim).2 b hν_lt] with n hn
    have hsub_ae : ∀ᵐ f ∂(μ n : Measure (D T Parts)),
        f ∈ pathOscillatesOn (t - δ) (t + δ) → f ∈ pathMismatch u v := by
      filter_upwards [hmesh_ae n] with f hf hosc
      obtain ⟨s1, s2, hs1l, hs1u, hs2l, hs2u, hne⟩ := hosc
      intro heq
      have h1 : f u ≤ f s1 := hf.2 hs1l.le
      have h2 : f s1 ≤ f v := hf.2 hs1u.le
      have h3 : f u ≤ f s2 := hf.2 hs2l.le
      have h4 : f s2 ≤ f v := hf.2 hs2u.le
      rw [← heq] at h2 h4
      exact hne ((le_antisymm h2 h1).trans (le_antisymm h4 h3).symm)
    have h1 := measure_mono_ae hsub_ae
    have h2 : (μ n : Measure (D T Parts)) (pathMismatch u v) ≤ ζ := by
      have hof := ENNReal.ofReal_le_ofReal hn.le
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
      exact hof.trans (by simpa using hbζ.le)
    exact h1.trans h2
  · intro I z
    exact tendsto_skorokhodEvalMarginals_of_monotoneFDD hT.le
      (fun n => (μ n : Measure (D T Parts))) (ν : Measure (D T Parts))
      (fun t ht y => hfdd t ht y) I z

end MonotoneSkorokhod

section MatrixDuhamel

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem matrix_exp_hasDerivAt (A : Matrix S S ℝ) (t : ℝ) (x y : S) :
    HasDerivAt (fun s => (exp (s • A)) x y) ((exp (t • A) * A) x y) t := by
  open scoped Matrix.Norms.Operator in
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasFDerivAt
    (x := exp (t • A))).comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

private theorem matrix_exp_hasDerivAt' (A : Matrix S S ℝ) (t : ℝ) (x y : S) :
    HasDerivAt (fun s => (exp (s • A)) x y) ((A * exp (t • A)) x y) t := by
  open scoped Matrix.Norms.Operator in
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasFDerivAt
    (x := exp (t • A))).comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private theorem matrix_exp_entry_nonneg_of_all_nonneg {B : Matrix S S ℝ}
    (hB : ∀ u v, 0 ≤ B u v) (x y : S) : 0 ≤ (exp B) x y := by
  open scoped Matrix.Norms.Operator in
  have hs := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  refine hasSum_le (fun n => ?_) hasSum_zero hs
  change 0 ≤ (((n.factorial : ℝ)⁻¹) • B ^ n) x y
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hB n x y)

theorem matrix_exp_entry_nonneg_of_off_diag_nonneg {A : Matrix S S ℝ}
    (hA : ∀ x y, x ≠ y → 0 ≤ A x y) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    0 ≤ (exp (t • A)) x y := by
  set c : ℝ := ∑ z : S, max 0 (-A z z)
  set B : Matrix S S ℝ := A + c • (1 : Matrix S S ℝ)
  have hBnn : ∀ u v, 0 ≤ (t • B) u v := by
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg ht ?_
    by_cases huv : u = v
    · subst huv
      have hle : max 0 (-A u u) ≤ c :=
        Finset.single_le_sum (f := fun z => max 0 (-A z z))
          (fun z _ => le_max_left _ _) (Finset.mem_univ u)
      have hle2 : -A u u ≤ c := (le_max_right _ _).trans hle
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
        mul_zero, add_zero]
      exact hA u v huv
  have hdecomp : t • A = t • B + algebraMap ℝ (Matrix S S ℝ) (-(t * c)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, add_assoc, ← add_smul]
    simp
  have hpos : (0 : ℝ) ≤ exp (-(t * c)) := by
    rw [← Real.exp_eq_exp_ℝ]
    exact (Real.exp_pos _).le
  have halg : exp (algebraMap ℝ (Matrix S S ℝ) (-(t * c))) =
      exp (-(t * c)) • (1 : Matrix S S ℝ) := by
    open scoped Matrix.Norms.Operator in
    exact (algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix S S ℝ) (-(t * c))).symm.trans
      (Algebra.algebraMap_eq_smul_one _)
  rw [hdecomp, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    halg, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg hpos (matrix_exp_entry_nonneg_of_all_nonneg hBnn x y)

theorem matrix_exp_duhamel (A B : Matrix S S ℝ) (t : ℝ) (x y : S) :
    (exp (t • A)) x y - (exp (t • B)) x y =
      ∫ s in (0 : ℝ)..t, (exp (s • A) * (A - B) * exp ((t - s) • B)) x y := by
  let φ : ℝ → ℝ := fun s => (exp (s • A) * exp ((t - s) • B)) x y
  have hderiv : ∀ s, HasDerivAt φ ((exp (s • A) * (A - B) * exp ((t - s) • B)) x y) s := by
    intro s
    have hsum : φ = fun u => ∑ z : S, (exp (u • A)) x z * (exp ((t - u) • B)) z y := by
      funext u; exact Matrix.mul_apply
    rw [hsum]
    have hterm (z : S) :
        HasDerivAt (fun u => (exp (u • A)) x z * (exp ((t - u) • B)) z y)
          ((exp (s • A) * A) x z * (exp ((t - s) • B)) z y -
            (exp (s • A)) x z * (B * exp ((t - s) • B)) z y) s := by
      have h1 := matrix_exp_hasDerivAt A s x z
      have h2_inner : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h2 : HasDerivAt (fun u : ℝ => (exp ((t - u) • B)) z y)
          ((B * exp ((t - s) • B)) z y * -1) s :=
        (matrix_exp_hasDerivAt' B (t - s) z y).comp s h2_inner
      convert h1.fun_mul h2 using 1
      ring
    have htot := HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => hterm z
    convert htot using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (exp (s • A)) B, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  have hcont : Continuous (fun s => (exp (s • A) * (A - B) * exp ((t - s) • B)) x y) := by
    have heq : (fun s => (exp (s • A) * (A - B) * exp ((t - s) • B)) x y) =
        fun s => ∑ u : S, ∑ v : S,
          (exp (s • A)) x u * (A - B) u v * (exp ((t - s) • B)) v y := by
      funext s
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [heq]
    refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
    have hc1 : Continuous (fun s => (exp (s • A)) x u) :=
      continuous_iff_continuousAt.2 fun s => (matrix_exp_hasDerivAt A s x u).continuousAt
    have hc2 : Continuous (fun s => (exp ((t - s) • B)) v y) :=
      (continuous_iff_continuousAt.2 fun s => (matrix_exp_hasDerivAt B s v y).continuousAt).comp
        (continuous_const.sub continuous_id)
    exact (hc1.mul continuous_const).mul hc2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 t)
  rw [hftc]
  dsimp [φ]
  simp only [sub_self, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]

theorem matrix_exp_duhamel_right (A B : Matrix S S ℝ) (t : ℝ) (x y : S) :
    (exp (t • A)) x y - (exp (t • B)) x y =
      ∫ s in (0 : ℝ)..t, (exp (s • B) * (A - B) * exp ((t - s) • A)) x y := by
  have h := matrix_exp_duhamel B A t x y
  have hneg : (exp (t • A)) x y - (exp (t • B)) x y =
      -((exp (t • B)) x y - (exp (t • A)) x y) := by ring
  rw [hneg, h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hsub : B - A = -(A - B) := by abel
  rw [hsub, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_neg]

theorem matrix_exp_le_of_le {A B : Matrix S S ℝ}
    (hA : ∀ x y, x ≠ y → 0 ≤ A x y) (hB : ∀ x y, x ≠ y → 0 ≤ B x y)
    (hle : ∀ x y, A x y ≤ B x y) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    (exp (t • A)) x y ≤ (exp (t • B)) x y := by
  have h := matrix_exp_duhamel B A t x y
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (exp (s • B) * (B - A) * exp ((t - s) • A)) x y := by
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact matrix_exp_entry_nonneg_of_off_diag_nonneg hB hs.1 x u
    · exact sub_nonneg.2 (hle u v)
    · exact matrix_exp_entry_nonneg_of_off_diag_nonneg hA (sub_nonneg.2 hs.2) v y
  linarith

theorem matrix_exp_ode_unique (A : Matrix S S ℝ) (M : ℝ → Matrix S S ℝ)
    (hM0 : M 0 = 1)
    (hderiv : ∀ t x y, HasDerivAt (fun s => M s x y) ((A * M t) x y) t) (t : ℝ) :
    M t = exp (t • A) := by
  ext x y
  let φ : ℝ → ℝ := fun s => (exp ((t - s) • A) * M s) x y
  have hφ : ∀ s, HasDerivAt φ 0 s := by
    intro s
    have hsum : φ = fun u => ∑ z : S, (exp ((t - u) • A)) x z * M u z y := by
      funext u; exact Matrix.mul_apply
    rw [hsum]
    have hterm (z : S) :
        HasDerivAt (fun u => (exp ((t - u) • A)) x z * M u z y)
          (-((exp ((t - s) • A) * A) x z) * M s z y +
            (exp ((t - s) • A)) x z * (A * M s) z y) s := by
      have h1_in : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h1 : HasDerivAt (fun u : ℝ => (exp ((t - u) • A)) x z)
          ((exp ((t - s) • A) * A) x z * -1) s :=
        (matrix_exp_hasDerivAt A (t - s) x z).comp s h1_in
      have h2 := hderiv s z y
      convert h1.fun_mul h2 using 1
      ring
    have htot := HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => hterm z
    convert htot using 1
    rw [Finset.sum_add_distrib]
    have h1 : ∑ z : S, -((exp ((t - s) • A) * A) x z) * M s z y =
        -(exp ((t - s) • A) * A * M s) x y := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∑ z : S, (exp ((t - s) • A)) x z * (A * M s) z y =
        (exp ((t - s) • A) * (A * M s)) x y := Matrix.mul_apply.symm
    rw [h1, h2, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
    (fun s => (hφ s).deriv) t 0
  dsimp [φ] at hconst
  simp only [sub_self, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, hM0,
    Matrix.mul_one] at hconst
  exact hconst

theorem matrix_exp_eq_zero_of_preorder {P : Type*} [Preorder P] {A : Matrix S S ℝ} (p : S → P)
    (hA : ∀ x y, A x y ≠ 0 → p x ≤ p y) (t : ℝ) {x y : S} (hnot : ¬ p x ≤ p y) :
    (exp (t • A)) x y = 0 := by
  have hpow : ∀ n : ℕ, ∀ u v : S, ¬ p u ≤ p v → ((t • A) ^ n) u v = 0 := by
    intro n
    induction n with
    | zero =>
      intro u v huv
      rw [pow_zero, Matrix.one_apply_ne (fun h => huv (by subst h; exact le_rfl))]
    | succ n ih =>
      intro u v huv
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hwu : p u ≤ p w
      · have hAwv : A w v = 0 := by
          by_contra hne
          exact huv (hwu.trans (hA w v hne))
        rw [Matrix.smul_apply, hAwv, smul_zero, mul_zero]
      · rw [ih u w hwu, zero_mul]
  open scoped Matrix.Norms.Operator in
  have hs := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have h0 : ∀ n : ℕ, (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y))
      (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) = 0 := fun n => by
    change (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) x y = 0
    rw [Matrix.smul_apply, hpow n x y hnot, smul_zero]
  have hs' : HasSum (fun _ : ℕ => (0 : ℝ)) ((exp (t • A)) x y) := by
    have hfun : (fun n : ℕ => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y))
        (((n.factorial : ℝ)⁻¹) • (t • A) ^ n)) = fun _ => 0 := funext h0
    rwa [hfun] at hs
  exact hs'.unique hasSum_zero

theorem matrix_exp_eq_zero_of_block_diag {P : Type*} {A : Matrix S S ℝ} (p : S → P)
    (hA : ∀ x y, A x y ≠ 0 → p x = p y) (t : ℝ) {x y : S} (hne : p x ≠ p y) :
    (exp (t • A)) x y = 0 := by
  have hpow : ∀ n : ℕ, ∀ u v : S, p u ≠ p v → ((t • A) ^ n) u v = 0 := by
    intro n
    induction n with
    | zero =>
      intro u v huv
      rw [pow_zero, Matrix.one_apply_ne (fun h => huv (congrArg p h))]
    | succ n ih =>
      intro u v huv
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hwu : p u = p w
      · have hAwv : A w v = 0 := by
          by_contra hne
          exact huv (hwu.trans (hA w v hne))
        rw [Matrix.smul_apply, hAwv, smul_zero, mul_zero]
      · rw [ih u w hwu, zero_mul]
  open scoped Matrix.Norms.Operator in
  have hs := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have h0 : ∀ n : ℕ, (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y))
      (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) = 0 := fun n => by
    change (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) x y = 0
    rw [Matrix.smul_apply, hpow n x y hne, smul_zero]
  have hs' : HasSum (fun _ : ℕ => (0 : ℝ)) ((exp (t • A)) x y) := by
    have hfun : (fun n : ℕ => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y))
        (((n.factorial : ℝ)⁻¹) • (t • A) ^ n)) = fun _ => 0 := funext h0
    rwa [hfun] at hs
  exact hs'.unique hasSum_zero

theorem matrix_exp_block_upper_diag {P : Type*} [PartialOrder P] [DecidableEq P]
    {A : Matrix S S ℝ} (p : S → P) (hA : ∀ x y, A x y ≠ 0 → p x ≤ p y) (t : ℝ) :
    let Adiag : Matrix S S ℝ := fun u v => if p u = p v then A u v else 0
    ∀ x y : S, p x = p y → (exp (t • A)) x y = (exp (t • Adiag)) x y := by
  intro Adiag x y hxy
  have hAdiag : ∀ u v, Adiag u v ≠ 0 → p u = p v := by
    intro u v hne; by_contra h; exact hne (by simp [Adiag, h])
  have hduh := matrix_exp_duhamel A Adiag t x y
  have hint0 : ∫ s in (0 : ℝ)..t, (exp (s • A) * (A - Adiag) * exp ((t - s) • Adiag)) x y = 0 := by
    have hzero : ∀ s : ℝ, (exp (s • A) * (A - Adiag) * exp ((t - s) • Adiag)) x y = 0 := by
      intro s
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hxu : p x ≤ p u
      · by_cases hvy : p v = p y
        · by_cases huv : p u = p v
          · have hsub : (A - Adiag) u v = 0 := by
              rw [Matrix.sub_apply]; dsimp [Adiag]; rw [ite_eq_left huv, sub_self]
            rw [hsub, mul_zero, zero_mul]
          · have hAuv : A u v = 0 := by
              by_contra hne
              have hle := hA u v hne
              exact huv (le_antisymm hle (by rw [hvy, ← hxy]; exact hxu))
            have hsub : (A - Adiag) u v = 0 := by
              rw [Matrix.sub_apply]; dsimp [Adiag]; rw [ite_eq_right huv, hAuv, sub_zero]
            rw [hsub, mul_zero, zero_mul]
        · rw [matrix_exp_eq_zero_of_block_diag p hAdiag (t - s) hvy, mul_zero]
      · rw [matrix_exp_eq_zero_of_preorder p hA s hxu, zero_mul, zero_mul]
    simp [hzero]
  linarith

theorem matrix_exp_block_upper_off {P : Type*} [PartialOrder P] [DecidableEq P]
    {A : Matrix S S ℝ} (p : S → P) (_hA : ∀ x y, A x y ≠ 0 → p x ≤ p y) (t : ℝ) :
    let Adiag : Matrix S S ℝ := fun u v => if p u = p v then A u v else 0
    let Aoff : Matrix S S ℝ := fun u v => if p u = p v then 0 else A u v
    ∀ x y : S, p x ≠ p y →
      (exp (t • A)) x y =
        ∫ s in (0 : ℝ)..t, (exp (s • Adiag) * Aoff * exp ((t - s) • A)) x y := by
  intro Adiag Aoff x y hxy
  have hAdiag : ∀ u v, Adiag u v ≠ 0 → p u = p v := by
    intro u v hne; by_contra h; exact hne (by simp [Adiag, h])
  have hsub : A - Adiag = Aoff := by
    ext u v
    rw [Matrix.sub_apply]
    dsimp [Adiag, Aoff]
    split_ifs <;> ring
  have hduh := matrix_exp_duhamel_right A Adiag t x y
  rw [matrix_exp_eq_zero_of_block_diag p hAdiag t hxy, sub_zero, hsub] at hduh
  exact hduh

end MatrixDuhamel

section ProductWalksAndThreeLineage

variable (L : ℕ) [NeZero L]

private theorem torus2WalkQ_translate {ν : ℝ} (hν : 0 ≤ ν) (a b c : FiniteTorus 2 L) :
    (torus2WalkChain L ν hν).Q (a + c) (b + c) = (torus2WalkChain L ν hν).Q a b := by
  simp only [torus2WalkChain, add_sub_add_right_eq_sub, add_left_inj]

private theorem torus2WalkQ_neg {ν : ℝ} (hν : 0 ≤ ν) (a b : FiniteTorus 2 L) :
    (torus2WalkChain L ν hν).Q (-a) (-b) = (torus2WalkChain L ν hν).Q a b := by
  simp only [torus2WalkChain]
  have hsub : -b - -a = -(b - a) := by abel
  rw [hsub, nearestNeighborWeight_symmetric]
  by_cases h : a = b <;> simp [h]

private theorem torus2WalkQ_symm {ν : ℝ} (hν : 0 ≤ ν) (a b : FiniteTorus 2 L) :
    (torus2WalkChain L ν hν).Q a b = (torus2WalkChain L ν hν).Q b a := by
  simp only [torus2WalkChain]
  have hsub : a - b = -(b - a) := by abel
  rw [hsub, nearestNeighborWeight_symmetric]
  by_cases h : a = b <;> simp [h, eq_comm]

theorem torus2WalkChain_semigroup_col_sum {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) (y : FiniteTorus 2 L) :
    ∑ x : FiniteTorus 2 L, (torus2WalkChain L ν hν).semigroup t x y = 1 := by
  let R := torus2WalkChain L ν hν
  have hsymm : R.Qᵀ = R.Q := by ext a b; exact torus2WalkQ_symm L hν b a
  have hsemT : (R.semigroup t)ᵀ = R.semigroup t := by
    let M : ℝ → Matrix (FiniteTorus 2 L) (FiniteTorus 2 L) ℝ := fun s => (R.semigroup s)ᵀ
    have hM0 : M 0 = 1 := by simp [M, R.semigroup_zero]
    have hMd : ∀ s a b, HasDerivAt (fun u => M u a b) ((R.Q * M s) a b) s := by
      intro s a b
      have hd := R.hasDerivAt_semigroup s b a
      change HasDerivAt (fun u => R.semigroup u b a) ((R.Q * M s) a b) s
      convert hd using 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp [M]
      rw [torus2WalkQ_symm L hν a z, mul_comm]
    exact matrix_exp_ode_unique R.Q M hM0 hMd t
  have hEq : ∑ x, R.semigroup t x y = ∑ x, R.semigroup t y x :=
    Finset.sum_congr rfl fun x _ => by
      have := congrFun (congrFun hsemT y) x
      exact this
  rw [hEq, R.semigroup_row_sum]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def pairKilledQ (ν γ : ℝ) (hν : 0 ≤ ν) :
    Matrix (FiniteTorus 2 L × FiniteTorus 2 L) (FiniteTorus 2 L × FiniteTorus 2 L) ℝ :=
  fun x y =>
    (if x.2 = y.2 then (torus2WalkChain L ν hν).Q x.1 y.1 else 0) +
    (if x.1 = y.1 then (torus2WalkChain L ν hν).Q x.2 y.2 else 0) -
    (if x.1 = x.2 ∧ y = x then γ else 0)

theorem pairKilledQ_off_diag_nonneg {ν γ : ℝ} (hν : 0 ≤ ν)
    (x y : FiniteTorus 2 L × FiniteTorus 2 L) (hxy : x ≠ y) :
    0 ≤ pairKilledQ L ν γ hν x y := by
  unfold pairKilledQ
  have hnot : ¬ (x.1 = x.2 ∧ y = x) := fun h => hxy h.2.symm
  rw [ite_eq_right hnot, sub_zero]
  refine add_nonneg ?_ ?_
  · split_ifs with h2
    · have h1 : x.1 ≠ y.1 := fun h => hxy (Prod.ext h h2)
      exact (torus2WalkChain L ν hν).off_diag_nonneg x.1 y.1 h1
    · exact le_rfl
  · split_ifs with h1
    · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
      exact (torus2WalkChain L ν hν).off_diag_nonneg x.2 y.2 h2
    · exact le_rfl

theorem sum_exp_pairKilledQ_eq_torus2PairChain {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (x : FiniteTorus 2 L × FiniteTorus 2 L) (w : FiniteTorus 2 L) :
    ∑ y : FiniteTorus 2 L × FiniteTorus 2 L with y.1 - y.2 = w,
        (exp (t • pairKilledQ L ν γ hν)) x y =
      (torus2PairChain L ν γ hν hγ).semigroup t (some (x.1 - x.2)) (some w) := by
  let R := torus2PairChain L ν γ hν hγ
  let A := pairKilledQ L ν γ hν
  let B : Matrix (FiniteTorus 2 L) (FiniteTorus 2 L) ℝ := fun u v => R.Q (some u) (some v)
  have hB_diag : ∀ u v : FiniteTorus 2 L, R.semigroup t (some u) (some v) = (exp (t • B)) u v := by
    intro u v
    let M : ℝ → Matrix (FiniteTorus 2 L) (FiniteTorus 2 L) ℝ :=
      fun s a b => R.semigroup s (some a) (some b)
    have hM0 : M 0 = 1 := by
      ext a b
      simp [M, R.semigroup_zero, Matrix.one_apply]
    have hMd : ∀ s a b, HasDerivAt (fun r => M r a b) ((B * M s) a b) s := by
      intro s a b
      have hd := R.hasDerivAt_semigroup' s (some a) (some b)
      convert hd using 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
      have hnone : R.semigroup s none (some b) = 0 := by
        have h0 : ∀ r, HasDerivAt (fun u => R.semigroup u none (some b)) 0 r := fun r => by
          have := R.hasDerivAt_semigroup' r none (some b)
          have hq0 : (R.Q * R.semigroup r) none (some b) = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun y _ => by simp [R, torus2PairChain]
          rwa [hq0] at this
        have hc := is_const_of_deriv_eq_zero (fun r => (h0 r).differentiableAt)
          (fun r => (h0 r).deriv) s 0
        rw [hc, R.semigroup_zero, Matrix.one_apply_ne (Option.some_ne_none b).symm]
      rw [hnone, mul_zero, zero_add]
    exact congrFun (congrFun (matrix_exp_ode_unique B M hM0 hMd t) u) v
  rw [hB_diag (x.1 - x.2) w]
  let φ : ℝ → ℝ := fun s =>
    ∑ y : FiniteTorus 2 L × FiniteTorus 2 L,
      (exp ((t - s) • A)) x y * (exp (s • B)) (y.1 - y.2) w
  have hlump : ∀ z : FiniteTorus 2 L × FiniteTorus 2 L, ∀ v : FiniteTorus 2 L,
      ∑ y : FiniteTorus 2 L × FiniteTorus 2 L with y.1 - y.2 = v, A z y = B (z.1 - z.2) v := by
    intro z v
    have hsum_eq : ∑ y : FiniteTorus 2 L × FiniteTorus 2 L with y.1 - y.2 = v, A z y =
        ∑ a : FiniteTorus 2 L, A z (a + v, a) := by
      refine Finset.sum_nbij' (fun y => y.2) (fun a => (a + v, a)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, add_sub_cancel_left a v⟩
      · intro y hy
        exact Prod.ext (by rw [← (Finset.mem_filter.1 hy).2, add_sub_cancel]) rfl
      · intro a _; rfl
      · intro y hy
        have h1 : y.2 + v = y.1 := by rw [← (Finset.mem_filter.1 hy).2, add_sub_cancel]
        exact congrArg (A z) (Prod.ext h1.symm rfl)
    rw [hsum_eq]
    simp only [A, pairKilledQ, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : FiniteTorus 2 L,
        (if z.2 = a then (torus2WalkChain L ν hν).Q z.1 (a + v) else 0) =
        (torus2WalkChain L ν hν).Q (z.1 - z.2) v := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ z.2)]
      have htr := torus2WalkQ_translate L hν (z.1 - z.2) v z.2
      rw [sub_add_cancel, add_comm v z.2] at htr
      exact htr
    have h2 : ∑ a : FiniteTorus 2 L,
        (if z.1 = a + v then (torus2WalkChain L ν hν).Q z.2 a else 0) =
        (torus2WalkChain L ν hν).Q (z.1 - z.2) v := by
      have heq (a : FiniteTorus 2 L) : z.1 = a + v ↔ z.1 - v = a := by
        constructor <;> intro h <;> [rw [h]; rw [← h]] <;> abel
      simp_rw [heq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ (z.1 - v))]
      have hneg := torus2WalkQ_neg L hν z.2 (z.1 - v)
      have htr := torus2WalkQ_translate L hν (-z.2) (-(z.1 - v)) z.1
      have hL : -z.2 + z.1 = z.1 - z.2 := by abel
      have hR : -(z.1 - v) + z.1 = v := by abel
      rw [hL, hR] at htr
      rw [← hneg, htr]
    have h3 : ∑ a : FiniteTorus 2 L,
        (if z.1 = z.2 ∧ (a + v, a) = z then γ else 0) =
        if z.1 - z.2 = 0 ∧ v = 0 then γ else 0 := by
      by_cases hz : z.1 = z.2
      · by_cases hv : v = 0
        · have hsub0 : z.1 - z.2 = 0 := sub_eq_zero.2 hz
          rw [ite_eq_left ⟨hsub0, hv⟩]
          subst hv
          have heq (a : FiniteTorus 2 L) : (z.1 = z.2 ∧ (a + 0, a) = z) ↔ z.2 = a := by
            constructor
            · rintro ⟨_, h⟩; exact (congrArg Prod.snd h).symm
            · intro h; refine ⟨hz, Prod.ext ?_ h.symm⟩; rw [add_zero, ← h, hz]
          simp_rw [heq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ z.2)]
        · have hnot : ¬ (z.1 - z.2 = 0 ∧ v = 0) := fun h => hv h.2
          rw [ite_eq_right hnot]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : ¬ (z.1 = z.2 ∧ (a + v, a) = z) := by
            rintro ⟨h1, h2⟩
            have ha1 : a + v = z.1 := congrArg Prod.fst h2
            have ha2 : a = z.2 := congrArg Prod.snd h2
            have : v = 0 := by
              have : a + v = a := by rw [ha1, h1, ← ha2]
              exact add_left_cancel (this.trans (add_zero a).symm)
            exact hv this
          rw [ite_eq_right hne]
      · have hnot : ¬ (z.1 - z.2 = 0 ∧ v = 0) := fun h => hz (sub_eq_zero.1 h.1)
        rw [ite_eq_right hnot]
        refine Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (fun h => hz h.1)]
    rw [h1, h2, h3]
    dsimp [B, R, torus2PairChain, torus2WalkChain]
    ring
  have hφ : ∀ s, HasDerivAt φ 0 s := by
    intro s
    have hterm (y : FiniteTorus 2 L × FiniteTorus 2 L) :
        HasDerivAt (fun u => (exp ((t - u) • A)) x y * (exp (u • B)) (y.1 - y.2) w)
          (-((exp ((t - s) • A) * A) x y) * (exp (s • B)) (y.1 - y.2) w +
            (exp ((t - s) • A)) x y * (B * exp (s • B)) (y.1 - y.2) w) s := by
      have h1_in : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h1 : HasDerivAt (fun u : ℝ => (exp ((t - u) • A)) x y)
          ((exp ((t - s) • A) * A) x y * -1) s :=
        (matrix_exp_hasDerivAt A (t - s) x y).comp s h1_in
      have h2 := matrix_exp_hasDerivAt' B s (y.1 - y.2) w
      convert h1.fun_mul h2 using 1
      ring
    have htot := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => hterm y
    convert htot using 1
    rw [Finset.sum_add_distrib]
    have hpart1 : ∑ y : FiniteTorus 2 L × FiniteTorus 2 L,
          -((exp ((t - s) • A) * A) x y) * (exp (s • B)) (y.1 - y.2) w =
        -∑ z : FiniteTorus 2 L × FiniteTorus 2 L, (exp ((t - s) • A)) x z *
          (B * exp (s • B)) (z.1 - z.2) w := by
      have h1 : ∑ y : FiniteTorus 2 L × FiniteTorus 2 L,
            ((exp ((t - s) • A) * A) x y) * (exp (s • B)) (y.1 - y.2) w =
          ∑ z : FiniteTorus 2 L × FiniteTorus 2 L, (exp ((t - s) • A)) x z *
            ∑ y : FiniteTorus 2 L × FiniteTorus 2 L, A z y * (exp (s • B)) (y.1 - y.2) w := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      have hinner (z : FiniteTorus 2 L × FiniteTorus 2 L) :
          ∑ y : FiniteTorus 2 L × FiniteTorus 2 L, A z y * (exp (s • B)) (y.1 - y.2) w =
            (B * exp (s • B)) (z.1 - z.2) w := by
        rw [Matrix.mul_apply]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (FiniteTorus 2 L × FiniteTorus 2 L)))
          (t := (Finset.univ : Finset (FiniteTorus 2 L)))
          (g := fun y => y.1 - y.2) (fun _ _ => Finset.mem_univ _)
          (fun y => A z y * (exp (s • B)) (y.1 - y.2) w)
        rw [← hfib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcongr : ∑ y ∈ Finset.univ.filter (fun y : FiniteTorus 2 L × FiniteTorus 2 L =>
              y.1 - y.2 = v), A z y * (exp (s • B)) (y.1 - y.2) w =
            (∑ y ∈ Finset.univ.filter (fun y : FiniteTorus 2 L × FiniteTorus 2 L =>
              y.1 - y.2 = v), A z y) * (exp (s • B)) v w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
        rw [hcongr, hlump z v]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, h1]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by rw [hinner z]
    rw [hpart1, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
    (fun s => (hφ s).deriv) 0 t
  dsimp [φ] at hconst
  simp only [sub_zero, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hconst
  rw [Finset.sum_filter]
  exact hconst

theorem pairCoalDensity_integral {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (t : ℝ)
    (z : FiniteTorus 2 L) :
    ∫ s in (0 : ℝ)..t,
        γ * (torus2PairChain L ν γ hν hγ).semigroup s (some z) (some 0) =
      (torus2PairChain L ν γ hν hγ).semigroup t (some z) none := by
  let R := torus2PairChain L ν γ hν hγ
  have hderiv : ∀ s, HasDerivAt (fun u => R.semigroup u (some z) none)
      (γ * R.semigroup s (some z) (some 0)) s := by
    intro s
    have hd := R.hasDerivAt_semigroup s (some z) none
    convert hd using 1
    rw [Matrix.mul_apply, Fintype.sum_option]
    have hnone : R.Q none none = 0 := by simp [R, torus2PairChain]
    rw [hnone, mul_zero, zero_add]
    have hsum : ∑ w : FiniteTorus 2 L, R.semigroup s (some z) (some w) * R.Q (some w) none =
        γ * R.semigroup s (some z) (some 0) := by
      have heq (w : FiniteTorus 2 L) : R.Q (some w) none = if w = 0 then γ else 0 := rfl
      simp_rw [heq, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [mul_comm]
    exact hsum.symm
  have hcont : Continuous (fun s => γ * R.semigroup s (some z) (some 0)) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
      (R.hasDerivAt_semigroup s (some z) (some 0)).continuousAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 t)
  rw [R.semigroup_zero, Matrix.one_apply_ne (Option.some_ne_none z), sub_zero] at hftc
  exact hftc

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def prodWalkQ (ι : Type*) [Fintype ι] [DecidableEq ι] (ν : ℝ) (hν : 0 ≤ ν) :
    Matrix (ι → FiniteTorus 2 L) (ι → FiniteTorus 2 L) ℝ :=
  fun f g => ∑ i : ι, if g = Function.update f i (g i) then
    (torus2WalkChain L ν hν).Q (f i) (g i) else 0

theorem prodWalkQ_off_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℝ} (hν : 0 ≤ ν)
    (f g : ι → FiniteTorus 2 L) (hfg : f ≠ g) : 0 ≤ prodWalkQ L ι ν hν f g := by
  unfold prodWalkQ
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with hupd
  · have hne : f i ≠ g i := by
      intro hi
      apply hfg
      rw [hupd, ← hi, Function.update_eq_self]
    exact (torus2WalkChain L ν hν).off_diag_nonneg (f i) (g i) hne
  · exact le_rfl

theorem sum_update_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → FiniteTorus 2 L) (i : ι) (F : (ι → FiniteTorus 2 L) → ℝ) :
    ∑ g : ι → FiniteTorus 2 L, (if g = Function.update f i (g i) then F g else 0) =
      ∑ z : FiniteTorus 2 L, F (Function.update f i z) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => g i) (fun z => Function.update f i z) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp
  · intro g hg
    exact (Finset.mem_filter.1 hg).2.symm
  · intro z _; simp
  · intro g hg
    rw [← (Finset.mem_filter.1 hg).2]

theorem prodWalkQ_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℝ} (hν : 0 ≤ ν)
    (f : ι → FiniteTorus 2 L) : ∑ g, prodWalkQ L ι ν hν f g = 0 := by
  unfold prodWalkQ
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sum_update_indicator]
  have heq : ∀ z, (torus2WalkChain L ν hν).Q (f i) (Function.update f i z i) =
      (torus2WalkChain L ν hν).Q (f i) z := fun z => by simp
  simp_rw [heq]
  exact (torus2WalkChain L ν hν).row_sum (f i)

theorem exp_prodWalkQ_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℝ} (hν : 0 ≤ ν)
    (t : ℝ) (f g : ι → FiniteTorus 2 L) :
    (exp (t • prodWalkQ L ι ν hν)) f g =
      ∏ i : ι, (torus2WalkChain L ν hν).semigroup t (f i) (g i) := by
  let W := torus2WalkChain L ν hν
  let M : ℝ → Matrix (ι → FiniteTorus 2 L) (ι → FiniteTorus 2 L) ℝ :=
    fun s a b => ∏ i : ι, W.semigroup s (a i) (b i)
  have hM0 : M 0 = 1 := by
    ext a b
    dsimp [M]
    simp only [W.semigroup_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      have hex : ∃ i : ι, a i ≠ b i := by
        by_contra h
        push Not at h
        exact hab (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hMd : ∀ s a b, HasDerivAt (fun u => M u a b) ((prodWalkQ L ι ν hν * M s) a b) s := by
    intro s a b
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset ι))
      (fun i _ => W.hasDerivAt_semigroup' s (a i) (b i))
    have hfun : (∏ i : ι, fun s => W.semigroup s (a i) (b i)) =
        fun u => ∏ i : ι, W.semigroup u (a i) (b i) := by
      funext u; simp [Finset.prod_apply]
    rw [hfun] at hprod
    change HasDerivAt (fun u => ∏ i : ι, W.semigroup u (a i) (b i))
      ((prodWalkQ L ι ν hν * M s) a b) s
    convert hprod using 1
    rw [Matrix.mul_apply]
    unfold prodWalkQ
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hupd : ∑ c : ι → FiniteTorus 2 L,
        (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) *
          ∏ j : ι, W.semigroup s (c j) (b j) =
        ∑ z : FiniteTorus 2 L, W.Q (a i) z *
          ∏ j : ι, W.semigroup s (Function.update a i z j) (b j) := by
      have hite : ∀ c : ι → FiniteTorus 2 L,
          (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) *
            ∏ j : ι, W.semigroup s (c j) (b j) =
          if c = Function.update a i (c i) then
            W.Q (a i) (c i) * ∏ j : ι, W.semigroup s (c j) (b j) else 0 := fun c => by
        split_ifs <;> ring
      simp_rw [hite, sum_update_indicator]
      refine Finset.sum_congr rfl fun z _ => by simp
    rw [hupd]
    have hfac (z : FiniteTorus 2 L) :
        ∏ j : ι, W.semigroup s (Function.update a i z j) (b j) =
          W.semigroup s z (b i) * ∏ j ∈ Finset.univ.erase i, W.semigroup s (a j) (b j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul, smul_eq_mul]
    rw [mul_comm]
    rfl
  exact (congrFun (congrFun (matrix_exp_ode_unique (prodWalkQ L ι ν hν) M hM0 hMd t) f) g).symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def singlePairWalkQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν γ : ℝ) (hν : 0 ≤ ν) (i0 i1 : ι) :
    Matrix (ι → FiniteTorus 2 L) (ι → FiniteTorus 2 L) ℝ :=
  fun f g => prodWalkQ L ι ν hν f g - if f i0 = f i1 ∧ g = f then γ else 0

theorem exp_singlePairWalkQ_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν γ : ℝ} (hν : 0 ≤ ν) {i0 i1 : ι} (hne : i0 ≠ i1)
    (t : ℝ) (f g : ι → FiniteTorus 2 L) :
    (exp (t • singlePairWalkQ L ν γ hν i0 i1)) f g =
      (exp (t • pairKilledQ L ν γ hν)) (f i0, f i1) (g i0, g i1) *
        ∏ j ∈ (Finset.univ.erase i0).erase i1,
          (torus2WalkChain L ν hν).semigroup t (f j) (g j) := by
  let W := torus2WalkChain L ν hν
  let P := pairKilledQ L ν γ hν
  let rest : Finset ι := (Finset.univ.erase i0).erase i1
  have hi0_not : i0 ∉ rest := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  have hi1_not : i1 ∉ rest := fun h => (Finset.mem_erase.1 h).1 rfl
  have huniv : Finset.univ = insert i0 (insert i1 rest) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_erase, true_iff]
    by_cases h0 : j = i0
    · exact Or.inl h0
    · by_cases h1 : j = i1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, h0, trivial⟩)
  let M : ℝ → Matrix (ι → FiniteTorus 2 L) (ι → FiniteTorus 2 L) ℝ :=
    fun s a b => (exp (s • P)) (a i0, a i1) (b i0, b i1) *
      ∏ j ∈ rest, W.semigroup s (a j) (b j)
  have hM0 : M 0 = 1 := by
    ext a b
    dsimp [M]
    simp only [zero_smul, NormedSpace.exp_zero, W.semigroup_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      have hex : ∃ j : ι, a j ≠ b j := by
        by_contra h; push Not at h; exact hab (funext h)
      obtain ⟨j, hj⟩ := hex
      by_cases h0 : j = i0
      · subst h0
        have : (a j, a i1) ≠ (b j, b i1) := fun h => hj (congrArg Prod.fst h)
        rw [ite_eq_right this, zero_mul]
      · by_cases h1 : j = i1
        · subst h1
          have : (a i0, a j) ≠ (b i0, b j) := fun h => hj (congrArg Prod.snd h)
          rw [ite_eq_right this, zero_mul]
        · have hjr : j ∈ rest := Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩⟩
          rw [Finset.prod_eq_zero hjr (ite_eq_right hj), mul_zero]
  have hMd : ∀ s a b, HasDerivAt (fun u => M u a b)
      ((singlePairWalkQ L ν γ hν i0 i1 * M s) a b) s := by
    intro s a b
    have hd1 := matrix_exp_hasDerivAt' P s (a i0, a i1) (b i0, b i1)
    have hd2 := HasDerivAt.finsetProd (u := rest) (fun j _ => W.hasDerivAt_semigroup' s (a j) (b j))
    have hfun : (∏ j ∈ rest, fun s => W.semigroup s (a j) (b j)) =
        fun u => ∏ j ∈ rest, W.semigroup u (a j) (b j) := by
      funext u; simp [Finset.prod_apply]
    rw [hfun] at hd2
    have hmul := hd1.fun_mul hd2
    change HasDerivAt (fun u => (exp (u • P)) (a i0, a i1) (b i0, b i1) *
        ∏ j ∈ rest, W.semigroup u (a j) (b j))
      ((singlePairWalkQ L ν γ hν i0 i1 * M s) a b) s
    convert hmul using 1
    rw [Matrix.mul_apply]
    unfold singlePairWalkQ prodWalkQ
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hdiag_term : ∑ c : ι → FiniteTorus 2 L,
        (if a i0 = a i1 ∧ c = a then γ else 0) * M s c b =
        (if a i0 = a i1 then γ else 0) * M s a b := by
      by_cases ha : a i0 = a i1
      · simp [ha, ite_mul]
      · simp [ha]
    have hmig_term : ∑ c : ι → FiniteTorus 2 L, ∑ i : ι,
        (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) * M s c b =
        (∑ z : FiniteTorus 2 L, W.Q (a i0) z *
            (exp (s • P)) (z, a i1) (b i0, b i1)) * (∏ j ∈ rest, W.semigroup s (a j) (b j)) +
        (∑ z : FiniteTorus 2 L, W.Q (a i1) z *
            (exp (s • P)) (a i0, z) (b i0, b i1)) * (∏ j ∈ rest, W.semigroup s (a j) (b j)) +
        (exp (s • P)) (a i0, a i1) (b i0, b i1) *
          ∑ j ∈ rest, (W.Q * W.semigroup s) (a j) (b j) *
            ∏ k ∈ rest.erase j, W.semigroup s (a k) (b k) := by
      rw [Finset.sum_comm]
      have hcoord (i : ι) :
          ∑ c : ι → FiniteTorus 2 L,
              (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) * M s c b =
            ∑ z : FiniteTorus 2 L, W.Q (a i) z * M s (Function.update a i z) b := by
        have hite (c : ι → FiniteTorus 2 L) :
            (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) * M s c b =
              if c = Function.update a i (c i) then W.Q (a i) (c i) * M s c b else 0 := by
          split_ifs <;> ring
        simp_rw [hite, sum_update_indicator]
        refine Finset.sum_congr rfl fun z _ => by simp
      simp_rw [hcoord]
      rw [huniv, Finset.sum_insert (by simp [hne, hi0_not]), Finset.sum_insert hi1_not]
      have hi0_eq : ∑ z : FiniteTorus 2 L, W.Q (a i0) z * M s (Function.update a i0 z) b =
          (∑ z : FiniteTorus 2 L, W.Q (a i0) z * (exp (s • P)) (z, a i1) (b i0, b i1)) *
            ∏ j ∈ rest, W.semigroup s (a j) (b j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp [M]
        rw [Function.update_self, Function.update_of_ne hne.symm, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1]
      have hi1_eq : ∑ z : FiniteTorus 2 L, W.Q (a i1) z * M s (Function.update a i1 z) b =
          (∑ z : FiniteTorus 2 L, W.Q (a i1) z * (exp (s • P)) (a i0, z) (b i0, b i1)) *
            ∏ j ∈ rest, W.semigroup s (a j) (b j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp [M]
        rw [Function.update_self, Function.update_of_ne hne, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
      have hrest_eq : ∑ j ∈ rest,
            ∑ z : FiniteTorus 2 L, W.Q (a j) z * M s (Function.update a j z) b =
          (exp (s • P)) (a i0, a i1) (b i0, b i1) *
            ∑ j ∈ rest, (W.Q * W.semigroup s) (a j) (b j) *
              ∏ k ∈ rest.erase j, W.semigroup s (a k) (b k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : i0 ≠ j := fun h => hi0_not (h ▸ hj)
        have hj1 : i1 ≠ j := fun h => hi1_not (h ▸ hj)
        have hterm (z : FiniteTorus 2 L) :
            W.Q (a j) z * M s (Function.update a j z) b =
              (exp (s • P)) (a i0, a i1) (b i0, b i1) *
                (W.Q (a j) z * W.semigroup s z (b j)) *
                ∏ k ∈ rest.erase j, W.semigroup s (a k) (b k) := by
          dsimp [M]
          rw [Function.update_of_ne hj0, Function.update_of_ne hj1,
            ← Finset.mul_prod_erase rest _ hj, Function.update_self]
          have hpr : ∏ k ∈ rest.erase j, W.semigroup s (Function.update a j z k) (b k) =
              ∏ k ∈ rest.erase j, W.semigroup s (a k) (b k) :=
            Finset.prod_congr rfl fun k hk => by
              rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
          rw [hpr]
          ring
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [mul_assoc, Matrix.mul_apply]
      rw [hi0_eq, hi1_eq, hrest_eq]
      ring
    have hP_mul : (P * exp (s • P)) (a i0, a i1) (b i0, b i1) =
        (∑ z : FiniteTorus 2 L, W.Q (a i0) z * (exp (s • P)) (z, a i1) (b i0, b i1)) +
        (∑ z : FiniteTorus 2 L, W.Q (a i1) z * (exp (s • P)) (a i0, z) (b i0, b i1)) -
        (if a i0 = a i1 then γ else 0) * (exp (s • P)) (a i0, a i1) (b i0, b i1) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [P, pairKilledQ, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ z1 : FiniteTorus 2 L, ∑ z2 : FiniteTorus 2 L,
          (if a i1 = z2 then W.Q (a i0) z1 else 0) * (exp (s • P)) (z1, z2) (b i0, b i1) =
          ∑ z1 : FiniteTorus 2 L, W.Q (a i0) z1 * (exp (s • P)) (z1, a i1) (b i0, b i1) := by
        refine Finset.sum_congr rfl fun z1 _ => ?_
        simp [ite_mul]
      have h2 : ∑ z1 : FiniteTorus 2 L, ∑ z2 : FiniteTorus 2 L,
          (if a i0 = z1 then W.Q (a i1) z2 else 0) * (exp (s • P)) (z1, z2) (b i0, b i1) =
          ∑ z2 : FiniteTorus 2 L, W.Q (a i1) z2 * (exp (s • P)) (a i0, z2) (b i0, b i1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z2 _ => ?_
        simp [ite_mul]
      have h3 : ∑ z1 : FiniteTorus 2 L, ∑ z2 : FiniteTorus 2 L,
          (if a i0 = a i1 ∧ (z1, z2) = (a i0, a i1) then γ else 0) *
            (exp (s • P)) (z1, z2) (b i0, b i1) =
          (if a i0 = a i1 then γ else 0) * (exp (s • P)) (a i0, a i1) (b i0, b i1) := by
        by_cases ha : a i0 = a i1
        · rw [ite_eq_left ha]
          rw [Finset.sum_eq_single (a i0)]
          · rw [Finset.sum_eq_single (a i1)]
            · simp [ha]
            · intro z2 _ hz2
              have : ¬ (a i0 = a i1 ∧ (a i0, z2) = (a i0, a i1)) := fun h =>
                hz2 (congrArg Prod.snd h.2)
              rw [ite_eq_right this, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro z1 _ hz1
            refine Finset.sum_eq_zero fun z2 _ => ?_
            have : ¬ (a i0 = a i1 ∧ (z1, z2) = (a i0, a i1)) := fun h =>
              hz1 (congrArg Prod.fst h.2)
            rw [ite_eq_right this, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [ha]
      rw [h1, h2, h3]
    change (∑ c : ι → FiniteTorus 2 L, ∑ i : ι,
        (if c = Function.update a i (c i) then W.Q (a i) (c i) else 0) * M s c b) -
        ∑ c : ι → FiniteTorus 2 L, (if a i0 = a i1 ∧ c = a then γ else 0) * M s c b = _
    rw [hmig_term, hdiag_term, hP_mul]
    dsimp [M]
    have hcomm : ∑ j ∈ rest, (W.Q * W.semigroup s) (a j) (b j) *
          ∏ k ∈ rest.erase j, W.semigroup s (a k) (b k) =
        ∑ j ∈ rest, (∏ k ∈ rest.erase j, W.semigroup s (a k) (b k)) *
          (W.Q * W.semigroup s) (a j) (b j) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    ring
  exact (congrFun (congrFun (matrix_exp_ode_unique (singlePairWalkQ L ν γ hν i0 i1)
    M hM0 hMd t) f) g).symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def threeLineageAlarmChain (ν γ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    RateChain (Bool × Bool × (Fin 3 → FiniteTorus 2 L)) where
  Q x y :=
    (if x.1 = y.1 ∧ x.2.1 = y.2.1 then prodWalkQ L (Fin 3) ν hν x.2.2 y.2.2 else 0) +
    (if x.1 = false ∧ x.2.2 0 = x.2.2 1 then
      (if y = (true, x.2.1, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0) +
    (if x.2.1 = false ∧ x.2.2 0 = x.2.2 2 then
      (if y = (x.1, true, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0)
  off_diag_nonneg x y hxy := by
    have h1 : 0 ≤ if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        prodWalkQ L (Fin 3) ν hν x.2.2 y.2.2 else 0 := by
      split_ifs with hb
      · have hne : x.2.2 ≠ y.2.2 := fun h => hxy (Prod.ext hb.1 (Prod.ext hb.2 h))
        exact prodWalkQ_off_diag_nonneg L hν x.2.2 y.2.2 hne
      · exact le_rfl
    have h2 : 0 ≤ if x.1 = false ∧ x.2.2 0 = x.2.2 1 then
        (if y = (true, x.2.1, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0 := by
      split_ifs <;> try exact (hxy ‹y = x›.symm).elim
      all_goals linarith
    have h3 : 0 ≤ if x.2.1 = false ∧ x.2.2 0 = x.2.2 2 then
        (if y = (x.1, true, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0 := by
      split_ifs <;> try exact (hxy ‹y = x›.symm).elim
      all_goals linarith
    linarith
  row_sum x := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ y : Bool × Bool × (Fin 3 → FiniteTorus 2 L),
        (if x.1 = y.1 ∧ x.2.1 = y.2.1 then prodWalkQ L (Fin 3) ν hν x.2.2 y.2.2 else 0) = 0 := by
      simp_rw [Fintype.sum_prod_type]
      have h1a : ∑ b1 : Bool, ∑ b2 : Bool, ∑ f : Fin 3 → FiniteTorus 2 L,
          (if x.1 = b1 ∧ x.2.1 = b2 then prodWalkQ L (Fin 3) ν hν x.2.2 f else 0) =
          ∑ f : Fin 3 → FiniteTorus 2 L, prodWalkQ L (Fin 3) ν hν x.2.2 f := by
        cases hx1 : x.1 <;> cases hx2 : x.2.1 <;> simp
      rw [h1a, prodWalkQ_row_sum]
    have h2 : ∑ y : Bool × Bool × (Fin 3 → FiniteTorus 2 L),
        (if x.1 = false ∧ x.2.2 0 = x.2.2 1 then
          (if y = (true, x.2.1, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0) = 0 := by
      by_cases h : x.1 = false ∧ x.2.2 0 = x.2.2 1
      · simp [h, Finset.sum_sub_distrib]
      · simp [h]
    have h3 : ∑ y : Bool × Bool × (Fin 3 → FiniteTorus 2 L),
        (if x.2.1 = false ∧ x.2.2 0 = x.2.2 2 then
          (if y = (x.1, true, x.2.2) then γ else 0) - (if y = x then γ else 0) else 0) = 0 := by
      by_cases h : x.2.1 = false ∧ x.2.2 0 = x.2.2 2
      · simp [h, Finset.sum_sub_distrib]
      · simp [h]
    rw [h1, h2, h3, add_zero, add_zero]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_three_lineage_double_coal_le {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    let R3 := threeLineageAlarmChain L ν γ hν hγ
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    (((L : ℝ) ^ 2)⁻¹ ^ 3) *
      ∑ x : Fin 3 → FiniteTorus 2 L, ∑ y : Fin 3 → FiniteTorus 2 L,
        R3.semigroup t (false, false, x) (true, true, y) ≤ 2 * (p2 t) ^ 2 := by
  intro R3 R2 p2
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  let pBit : Bool × Bool × (Fin 3 → FiniteTorus 2 L) → Bool × Bool := fun s => (s.1, s.2.1)
  have hR3_mono : ∀ u v, R3.Q u v ≠ 0 → pBit u ≤ pBit v := by
    intro u v hne
    by_contra hnot
    apply hne
    dsimp [R3, threeLineageAlarmChain, pBit] at hnot ⊢
    have h1 : ¬ (u.1 = v.1 ∧ u.2.1 = v.2.1) := fun h => hnot ⟨h.1.le, h.2.le⟩
    have h2 : ¬ (v = (true, u.2.1, u.2.2)) := by
      intro h; subst h; exact hnot ⟨Bool.le_true _, le_rfl⟩
    have h3 : ¬ (v = u) := fun h => hnot (h ▸ le_rfl)
    have h4 : ¬ (v = (u.1, true, u.2.2)) := by
      intro h; subst h; exact hnot ⟨le_rfl, Bool.le_true _⟩
    simp [h1, h2, h3, h4]
  let Adiag : Matrix (Bool × Bool × (Fin 3 → FiniteTorus 2 L))
      (Bool × Bool × (Fin 3 → FiniteTorus 2 L)) ℝ :=
    fun u v => if pBit u = pBit v then R3.Q u v else 0
  let Aoff : Matrix (Bool × Bool × (Fin 3 → FiniteTorus 2 L))
      (Bool × Bool × (Fin 3 → FiniteTorus 2 L)) ℝ :=
    fun u v => if pBit u = pBit v then 0 else R3.Q u v
  have htf_prob : ∀ (u : ℝ), 0 ≤ u → ∀ f : Fin 3 → FiniteTorus 2 L,
      ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (true, false, f) (true, true, y) =
        R2.semigroup u (some (f 0 - f 2)) none := by
    intro u hu f
    have hsum1 : ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (true, false, f) (true, true, y) =
        1 - ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (true, false, f) (true, false, y) := by
      have htot := R3.semigroup_row_sum u (true, false, f)
      simp_rw [Fintype.sum_prod_type] at htot
      have hzero_f (b : Bool) (y : Fin 3 → FiniteTorus 2 L) :
          R3.semigroup u (true, false, f) (false, b, y) = 0 :=
        matrix_exp_eq_zero_of_preorder pBit hR3_mono u (by simp [pBit])
      simp only [Fintype.sum_bool, hzero_f, Finset.sum_const_zero, add_zero] at htot
      linarith
    rw [hsum1]
    have hdiag_eq (y : Fin 3 → FiniteTorus 2 L) :
        R3.semigroup u (true, false, f) (true, false, y) =
          (exp (u • singlePairWalkQ L ν γ hν (0 : Fin 3) 2)) f y := by
      have h1 := matrix_exp_block_upper_diag pBit hR3_mono u (true, false, f) (true, false, y) rfl
      change R3.semigroup u (true, false, f) (true, false, y) =
        (exp (u • Adiag)) (true, false, f) (true, false, y) at h1
      rw [h1]
      let M : ℝ → Matrix (Fin 3 → FiniteTorus 2 L) (Fin 3 → FiniteTorus 2 L) ℝ :=
        fun r a b => (exp (r • Adiag)) (true, false, a) (true, false, b)
      have hM0 : M 0 = 1 := by
        ext a b; simp [M, Matrix.one_apply]
      have hMd : ∀ r a b, HasDerivAt (fun s => M s a b)
          ((singlePairWalkQ L ν γ hν (0 : Fin 3) 2 * M r) a b) r := by
        intro r a b
        have hd := matrix_exp_hasDerivAt' Adiag r (true, false, a) (true, false, b)
        convert hd using 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hA0 (b1 b2 : Bool) (c : Fin 3 → FiniteTorus 2 L)
            (h : (true, false) ≠ (b1, b2)) :
            Adiag (true, false, a) (b1, b2, c) = 0 := by
          dsimp [Adiag, pBit]; rw [ite_eq_right h]
        simp only [hA0 false true _ (by decide), hA0 false false _ (by decide),
          hA0 true true _ (by decide), zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        simp only [Adiag, pBit, ↓reduceIte, R3, threeLineageAlarmChain, Bool.true_eq_false,
          false_and, true_and, ↓reduceIte, add_zero, singlePairWalkQ]
        by_cases hc : c = a
        · subst hc; simp; split_ifs <;> ring
        · have hne_t : (true, false, c) ≠ (true, false, a) := fun h =>
            hc (congrArg (fun p => p.2.2) h)
          have hne_tt : (true, false, c) ≠ (true, true, a) := by simp
          simp [hc, hne_t, hne_tt]
      exact congrFun (congrFun (matrix_exp_ode_unique (singlePairWalkQ L ν γ hν (0 : Fin 3) 2)
        M hM0 hMd u) f) y
    simp_rw [hdiag_eq, exp_singlePairWalkQ_eq_prod L hν (by decide : (0 : Fin 3) ≠ 2)]
    have hsum_prod :
        ∑ y : Fin 3 → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (f 0, f 2) (y 0, y 2) *
            ∏ j ∈ (Finset.univ.erase (0 : Fin 3)).erase 2,
              (torus2WalkChain L ν hν).semigroup u (f j) (y j) =
        ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (f 0, f 2) p := by
      let e3 : ((FiniteTorus 2 L × FiniteTorus 2 L) × FiniteTorus 2 L) ≃
          (Fin 3 → FiniteTorus 2 L) :=
        { toFun := fun q i => match i with | 0 => q.1.1 | 1 => q.2 | 2 => q.1.2
          invFun := fun y => ((y 0, y 2), y 1)
          left_inv := fun q => by rcases q with ⟨⟨a, c⟩, b⟩; rfl
          right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 2 = {1} := by decide
      simp only [herase, Finset.prod_singleton, e3, Equiv.coe_fn_mk]
      rw [← Finset.mul_sum, (torus2WalkChain L ν hν).semigroup_row_sum u (f 1), mul_one]
    rw [hsum_prod]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (FiniteTorus 2 L × FiniteTorus 2 L)))
      (t := (Finset.univ : Finset (FiniteTorus 2 L)))
      (g := fun p => p.1 - p.2) (fun _ _ => Finset.mem_univ _)
      (fun p => (exp (u • pairKilledQ L ν γ hν)) (f 0, f 2) p)
    rw [← hfib]
    simp_rw [sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ u (f 0, f 2)]
    have htot := R2.semigroup_row_sum u (some (f 0 - f 2))
    rw [Fintype.sum_option] at htot
    linarith
  have hft_prob : ∀ (u : ℝ), 0 ≤ u → ∀ f : Fin 3 → FiniteTorus 2 L,
      ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (false, true, f) (true, true, y) =
        R2.semigroup u (some (f 0 - f 1)) none := by
    intro u hu f
    have hsum1 : ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (false, true, f) (true, true, y) =
        1 - ∑ y : Fin 3 → FiniteTorus 2 L, R3.semigroup u (false, true, f) (false, true, y) := by
      have htot := R3.semigroup_row_sum u (false, true, f)
      simp_rw [Fintype.sum_prod_type] at htot
      have hzero_f (b : Bool) (y : Fin 3 → FiniteTorus 2 L) :
          R3.semigroup u (false, true, f) (b, false, y) = 0 :=
        matrix_exp_eq_zero_of_preorder pBit hR3_mono u (by simp [pBit])
      simp only [Fintype.sum_bool, hzero_f, Finset.sum_const_zero, add_zero] at htot
      linarith
    rw [hsum1]
    have hdiag_eq (y : Fin 3 → FiniteTorus 2 L) :
        R3.semigroup u (false, true, f) (false, true, y) =
          (exp (u • singlePairWalkQ L ν γ hν (0 : Fin 3) 1)) f y := by
      have h1 := matrix_exp_block_upper_diag pBit hR3_mono u (false, true, f) (false, true, y) rfl
      change R3.semigroup u (false, true, f) (false, true, y) =
        (exp (u • Adiag)) (false, true, f) (false, true, y) at h1
      rw [h1]
      let M : ℝ → Matrix (Fin 3 → FiniteTorus 2 L) (Fin 3 → FiniteTorus 2 L) ℝ :=
        fun r a b => (exp (r • Adiag)) (false, true, a) (false, true, b)
      have hM0 : M 0 = 1 := by
        ext a b; simp [M, Matrix.one_apply]
      have hMd : ∀ r a b, HasDerivAt (fun s => M s a b)
          ((singlePairWalkQ L ν γ hν (0 : Fin 3) 1 * M r) a b) r := by
        intro r a b
        have hd := matrix_exp_hasDerivAt' Adiag r (false, true, a) (false, true, b)
        convert hd using 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hA0 (b1 b2 : Bool) (c : Fin 3 → FiniteTorus 2 L)
            (h : (false, true) ≠ (b1, b2)) :
            Adiag (false, true, a) (b1, b2, c) = 0 := by
          dsimp [Adiag, pBit]; rw [ite_eq_right h]
        simp only [hA0 true true _ (by decide), hA0 true false _ (by decide),
          hA0 false false _ (by decide), zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        simp only [Adiag, pBit, ↓reduceIte, R3, threeLineageAlarmChain, Bool.true_eq_false,
          false_and, true_and, ↓reduceIte, add_zero, singlePairWalkQ]
        by_cases hc : c = a
        · subst hc; simp; split_ifs <;> ring
        · have hne_t : (false, true, c) ≠ (false, true, a) := fun h =>
            hc (congrArg (fun p => p.2.2) h)
          have hne_tt : (false, true, c) ≠ (true, true, a) := by simp
          simp [hc, hne_t, hne_tt]
      exact congrFun (congrFun (matrix_exp_ode_unique (singlePairWalkQ L ν γ hν (0 : Fin 3) 1)
        M hM0 hMd u) f) y
    simp_rw [hdiag_eq, exp_singlePairWalkQ_eq_prod L hν (by decide : (0 : Fin 3) ≠ 1)]
    have hsum_prod :
        ∑ y : Fin 3 → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (f 0, f 1) (y 0, y 1) *
            ∏ j ∈ (Finset.univ.erase (0 : Fin 3)).erase 1,
              (torus2WalkChain L ν hν).semigroup u (f j) (y j) =
        ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (f 0, f 1) p := by
      let e3 : ((FiniteTorus 2 L × FiniteTorus 2 L) × FiniteTorus 2 L) ≃
          (Fin 3 → FiniteTorus 2 L) :=
        { toFun := fun q i => match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2
          invFun := fun y => ((y 0, y 1), y 2)
          left_inv := fun q => by rcases q with ⟨⟨a, b⟩, c⟩; rfl
          right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
      simp only [herase, Finset.prod_singleton, e3, Equiv.coe_fn_mk]
      rw [← Finset.mul_sum, (torus2WalkChain L ν hν).semigroup_row_sum u (f 2), mul_one]
    rw [hsum_prod]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (FiniteTorus 2 L × FiniteTorus 2 L)))
      (t := (Finset.univ : Finset (FiniteTorus 2 L)))
      (g := fun p => p.1 - p.2) (fun _ _ => Finset.mem_univ _)
      (fun p => (exp (u • pairKilledQ L ν γ hν)) (f 0, f 1) p)
    rw [← hfib]
    simp_rw [sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ u (f 0, f 1)]
    have htot := R2.semigroup_row_sum u (some (f 0 - f 1))
    rw [Fintype.sum_option] at htot
    linarith
  let Q00 : Matrix (Fin 3 → FiniteTorus 2 L) (Fin 3 → FiniteTorus 2 L) ℝ :=
    fun a b => Adiag (false, false, a) (false, false, b)
  have h00_eq : ∀ (s : ℝ) a b, (exp (s • Adiag)) (false, false, a) (false, false, b) =
      (exp (s • Q00)) a b := by
    intro s a b
    let M : ℝ → Matrix (Fin 3 → FiniteTorus 2 L) (Fin 3 → FiniteTorus 2 L) ℝ :=
      fun r x y => (exp (r • Adiag)) (false, false, x) (false, false, y)
    have hM0 : M 0 = 1 := by ext x y; simp [M, Matrix.one_apply]
    have hMd : ∀ r x y, HasDerivAt (fun u => M u x y) ((Q00 * M r) x y) r := by
      intro r x y
      have hd := matrix_exp_hasDerivAt' Adiag r (false, false, x) (false, false, y)
      convert hd using 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hA0 (b1 b2 : Bool) (c : Fin 3 → FiniteTorus 2 L) (h : (false, false) ≠ (b1, b2)) :
          Adiag (false, false, x) (b1, b2, c) = 0 := by
        dsimp [Adiag, pBit]; rw [ite_eq_right h]
      simp [hA0 true true _ (by decide), hA0 true false _ (by decide),
        hA0 false true _ (by decide), Q00, M]
    exact congrFun (congrFun (matrix_exp_ode_unique Q00 M hM0 hMd s) a) b
  have hQ00_off : ∀ a b, a ≠ b → 0 ≤ Q00 a b := by
    intro a b hab
    have hne : (false, false, a) ≠ (false, false, b) := fun h =>
      hab (congrArg (fun p => p.2.2) h)
    simpa [Q00, Adiag, pBit] using R3.off_diag_nonneg _ _ hne
  have hQ00_le_01 : ∀ a b, Q00 a b ≤ singlePairWalkQ L ν γ hν (0 : Fin 3) 1 a b := by
    intro a b
    dsimp [Q00, Adiag, pBit, R3, threeLineageAlarmChain, singlePairWalkQ]
    by_cases hba : b = a
    · subst hba
      by_cases h01 : b 0 = b 1 <;> by_cases h02 : b 0 = b 2 <;>
        simp [h01, h02] <;> split_ifs <;> linarith
    · have hne : (false, false, b) ≠ (false, false, a) := fun h =>
        hba (congrArg (fun p => p.2.2) h)
      simp [hba, hne]
  have hQ00_le_02 : ∀ a b, Q00 a b ≤ singlePairWalkQ L ν γ hν (0 : Fin 3) 2 a b := by
    intro a b
    dsimp [Q00, Adiag, pBit, R3, threeLineageAlarmChain, singlePairWalkQ]
    by_cases hba : b = a
    · subst hba
      by_cases h01 : b 0 = b 1 <;> by_cases h02 : b 0 = b 2 <;>
        simp [h01, h02] <;> split_ifs <;> linarith
    · have hne : (false, false, b) ≠ (false, false, a) := fun h =>
        hba (congrArg (fun p => p.2.2) h)
      simp [hba, hne]
  have hsp_off (i0 i1 : Fin 3) : ∀ a b, a ≠ b → 0 ≤ singlePairWalkQ L ν γ hν i0 i1 a b := by
    intro a b hab
    unfold singlePairWalkQ
    rw [ite_eq_right (fun h => hab h.2.symm), sub_zero]
    exact prodWalkQ_off_diag_nonneg L hν a b hab
  have hduh (x y : Fin 3 → FiniteTorus 2 L) :
      R3.semigroup t (false, false, x) (true, true, y) =
        ∫ s in (0 : ℝ)..t,
          (∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) *
                R3.semigroup (t - s) (true, false, z) (true, true, y) +
               (if z 0 = z 2 then γ else 0) *
                R3.semigroup (t - s) (false, true, z) (true, true, y))) := by
    have h := matrix_exp_block_upper_off pBit hR3_mono t (false, false, x) (true, true, y)
      (by simp [pBit])
    change R3.semigroup t (false, false, x) (true, true, y) =
      ∫ s in (0 : ℝ)..t, (exp (s • Adiag) * Aoff * R3.semigroup (t - s))
        (false, false, x) (true, true, y) at h
    rw [h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Matrix.mul_apply]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hAdiag_z (b1 b2 : Bool) (z : Fin 3 → FiniteTorus 2 L)
        (hb : (false, false) ≠ (b1, b2)) :
        (exp (s • Adiag)) (false, false, x) (b1, b2, z) = 0 :=
      matrix_exp_eq_zero_of_block_diag pBit (fun u v h => by
        by_contra hne; exact h (by dsimp [Adiag]; rw [ite_eq_right hne])) s hb
    simp only [hAdiag_z true true _ (by decide), hAdiag_z true false _ (by decide),
      hAdiag_z false true _ (by decide), zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have h1 : ∀ z : Fin 3 → FiniteTorus 2 L,
        ∑ w : Fin 3 → FiniteTorus 2 L,
          ((exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (true, true, w)) *
            R3.semigroup (t - s) (true, true, w) (true, true, y) = 0 := fun z =>
      Finset.sum_eq_zero fun w _ => by
        have : Aoff (false, false, z) (true, true, w) = 0 := by
          simp [Aoff, pBit, R3, threeLineageAlarmChain]
        rw [this, mul_zero, zero_mul]
    have h2 : ∀ z : Fin 3 → FiniteTorus 2 L,
        ∑ w : Fin 3 → FiniteTorus 2 L,
          ((exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (false, false, w)) *
            R3.semigroup (t - s) (false, false, w) (true, true, y) = 0 := fun z =>
      Finset.sum_eq_zero fun w _ => by dsimp [Aoff, pBit]; simp
    have htf (z : Fin 3 → FiniteTorus 2 L) :
        ∑ w : Fin 3 → FiniteTorus 2 L,
          ((exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (true, false, w)) *
            R3.semigroup (t - s) (true, false, w) (true, true, y) =
        (exp (s • Q00)) x z *
          ((if z 0 = z 1 then γ else 0) *
            R3.semigroup (t - s) (true, false, z) (true, true, y)) := by
      have hAoff (w : Fin 3 → FiniteTorus 2 L) :
          Aoff (false, false, z) (true, false, w) =
            if w = z then (if z 0 = z 1 then γ else 0) else 0 := by
        dsimp [Aoff, pBit, R3, threeLineageAlarmChain]
        by_cases hw : w = z
        · subst hw; simp
        · have hne : (true, false, w) ≠ (true, false, z) := fun h =>
            hw (congrArg (fun p => p.2.2) h)
          simp [hw, hne]
      simp_rw [hAoff, h00_eq]
      rw [Finset.sum_eq_single z]
      · simp [mul_assoc]
      · intro w _ hw; simp [hw]
      · intro h; exact (h (Finset.mem_univ z)).elim
    have hft (z : Fin 3 → FiniteTorus 2 L) :
        ∑ w : Fin 3 → FiniteTorus 2 L,
          ((exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (false, true, w)) *
            R3.semigroup (t - s) (false, true, w) (true, true, y) =
        (exp (s • Q00)) x z *
          ((if z 0 = z 2 then γ else 0) *
            R3.semigroup (t - s) (false, true, z) (true, true, y)) := by
      have hAoff (w : Fin 3 → FiniteTorus 2 L) :
          Aoff (false, false, z) (false, true, w) =
            if w = z then (if z 0 = z 2 then γ else 0) else 0 := by
        dsimp [Aoff, pBit, R3, threeLineageAlarmChain]
        by_cases hw : w = z
        · subst hw; simp
        · have hne : (false, true, w) ≠ (false, true, z) := fun h =>
            hw (congrArg (fun p => p.2.2) h)
          simp [hw, hne]
      simp_rw [hAoff, h00_eq]
      rw [Finset.sum_eq_single z]
      · simp [mul_assoc]
      · intro w _ hw; simp [hw]
      · intro h; exact (h (Finset.mem_univ z)).elim
    have hreord :
        ∑ w : Fin 3 → FiniteTorus 2 L,
          ((∑ z, (exp (s • Adiag)) (false, false, x) (false, false, z) *
              Aoff (false, false, z) (true, true, w)) *
            R3.semigroup (t - s) (true, true, w) (true, true, y) +
           (∑ z, (exp (s • Adiag)) (false, false, x) (false, false, z) *
              Aoff (false, false, z) (true, false, w)) *
            R3.semigroup (t - s) (true, false, w) (true, true, y) +
           (∑ z, (exp (s • Adiag)) (false, false, x) (false, false, z) *
              Aoff (false, false, z) (false, true, w)) *
            R3.semigroup (t - s) (false, true, w) (true, true, y) +
           (∑ z, (exp (s • Adiag)) (false, false, x) (false, false, z) *
              Aoff (false, false, z) (false, false, w)) *
            R3.semigroup (t - s) (false, false, w) (true, true, y)) =
        ∑ z : Fin 3 → FiniteTorus 2 L,
          (exp (s • Q00)) x z *
            ((if z 0 = z 1 then γ else 0) *
              R3.semigroup (t - s) (true, false, z) (true, true, y) +
             (if z 0 = z 2 then γ else 0) *
              R3.semigroup (t - s) (false, true, z) (true, true, y)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun w z =>
        (exp (s • Adiag)) (false, false, x) (false, false, z) *
          Aoff (false, false, z) (true, false, w) *
          R3.semigroup (t - s) (true, false, w) (true, true, y)),
        Finset.sum_comm (s := Finset.univ) (f := fun w z =>
          (exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (false, true, w) *
            R3.semigroup (t - s) (false, true, w) (true, true, y)),
        Finset.sum_comm (s := Finset.univ) (f := fun w z =>
          (exp (s • Adiag)) (false, false, x) (false, false, z) *
            Aoff (false, false, z) (false, false, w) *
            R3.semigroup (t - s) (false, false, w) (true, true, y))]
      simp_rw [h1, h2, htf, hft, Finset.sum_const_zero, zero_add, add_zero,
        ← Finset.sum_add_distrib, ← mul_add]
    simpa only [Finset.sum_add_distrib, add_assoc] using hreord
  have hcont_xy (x y : Fin 3 → FiniteTorus 2 L) :
      Continuous (fun s => ∑ z : Fin 3 → FiniteTorus 2 L,
        (exp (s • Q00)) x z *
          ((if z 0 = z 1 then γ else 0) * R3.semigroup (t - s) (true, false, z) (true, true, y) +
           (if z 0 = z 2 then γ else 0) *
            R3.semigroup (t - s) (false, true, z) (true, true, y))) := by
    refine continuous_finsetSum _ fun z _ => ?_
    have hc1 : Continuous (fun s => (exp (s • Q00)) x z) :=
      continuous_iff_continuousAt.2 fun s => (matrix_exp_hasDerivAt Q00 s x z).continuousAt
    have hc2 : Continuous (fun s => R3.semigroup (t - s) (true, false, z) (true, true, y)) :=
      (continuous_iff_continuousAt.2 fun u =>
        (R3.hasDerivAt_semigroup u (true, false, z) (true, true, y)).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hc3 : Continuous (fun s => R3.semigroup (t - s) (false, true, z) (true, true, y)) :=
      (continuous_iff_continuousAt.2 fun u =>
        (R3.hasDerivAt_semigroup u (false, true, z) (true, true, y)).continuousAt).comp
        (continuous_const.sub continuous_id)
    exact hc1.mul ((continuous_const.mul hc2).add (continuous_const.mul hc3))
  simp_rw [hduh]
  have hsum_int :
      (((L : ℝ) ^ 2)⁻¹ ^ 3) *
        ∑ x : Fin 3 → FiniteTorus 2 L, ∑ y : Fin 3 → FiniteTorus 2 L,
          ∫ s in (0 : ℝ)..t, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) *
                R3.semigroup (t - s) (true, false, z) (true, true, y) +
               (if z 0 = z 2 then γ else 0) *
                R3.semigroup (t - s) (false, true, z) (true, true, y)) =
        ∫ s in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none +
               (if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) := by
    have h1 : ∀ x : Fin 3 → FiniteTorus 2 L,
        ∑ y : Fin 3 → FiniteTorus 2 L,
          ∫ s in (0 : ℝ)..t, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) *
                R3.semigroup (t - s) (true, false, z) (true, true, y) +
               (if z 0 = z 2 then γ else 0) *
                R3.semigroup (t - s) (false, true, z) (true, true, y)) =
        ∫ s in (0 : ℝ)..t, ∑ y : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) *
                R3.semigroup (t - s) (true, false, z) (true, true, y) +
               (if z 0 = z 2 then γ else 0) *
                R3.semigroup (t - s) (false, true, z) (true, true, y)) :=
      fun x => (intervalIntegral.integral_finsetSum fun y _ =>
        (hcont_xy x y).intervalIntegrable 0 t).symm
    simp_rw [h1]
    rw [← intervalIntegral.integral_finsetSum fun x _ =>
      (continuous_finsetSum _ fun y _ => hcont_xy x y).intervalIntegrable 0 t,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htf_prob (t - s) hts z, hft_prob (t - s) hts z, ← mul_add]
  rw [hsum_int]
  let dens : ℝ → ℝ := fun s =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, γ * R2.semigroup s (some z) (some 0)
  have hdens_int : ∫ s in (0 : ℝ)..t, dens s = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun z _ => pairCoalDensity_integral L hν hγ t z
    · intro z _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
        (R2.hasDerivAt_semigroup s (some z) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (((L : ℝ) ^ 2)⁻¹ ^ 3) *
        ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
          (exp (s • Q00)) x z *
            ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none +
             (if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) ≤
        2 * dens s * p2 t := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hterm1 :
        (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) ≤
          dens s * p2 t := by
      have hdom :
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) ≤
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 1)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right
            (matrix_exp_le_of_le hQ00_off (hsp_off 0 1) hQ00_le_01 hs.1 x z)
            (mul_nonneg (by split_ifs <;> linarith) (R2.semigroup_nonneg hts _ _))
      have heval :
          (((L : ℝ) ^ 2)⁻¹ ^ 3) *
            ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
              (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 1)) x z *
                ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) =
            dens s * p2 (t - s) := by
        simp_rw [exp_singlePairWalkQ_eq_prod L hν (by decide : (0 : Fin 3) ≠ 1)]
        let e3 : ((FiniteTorus 2 L × FiniteTorus 2 L) × FiniteTorus 2 L) ≃
            (Fin 3 → FiniteTorus 2 L) :=
          { toFun := fun q i => match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2
            invFun := fun y => ((y 0, y 1), y 2)
            left_inv := fun q => by rcases q with ⟨⟨a, b⟩, c⟩; rfl
            right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
        have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
        simp only [herase, Finset.prod_singleton]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        have hcomp : ∀ p : FiniteTorus 2 L × FiniteTorus 2 L, ∀ x2 : FiniteTorus 2 L,
            ∑ z : Fin 3 → FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) (e3 (p, x2) 0, e3 (p, x2) 1) (z 0, z 1) *
                (torus2WalkChain L ν hν).semigroup s (e3 (p, x2) 2) (z 2) *
                ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) =
            ∑ q : FiniteTorus 2 L × FiniteTorus 2 L, ∑ z2 : FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) p q *
                (torus2WalkChain L ν hν).semigroup s x2 z2 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) := by
          intro p x2
          rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
          rfl
        simp_rw [hcomp]
        have hsum_x2 (p q : FiniteTorus 2 L × FiniteTorus 2 L) (z2 : FiniteTorus 2 L) :
            ∑ x2 : FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) p q * (torus2WalkChain L ν hν).semigroup s x2 z2 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) =
            (exp (s • pairKilledQ L ν γ hν)) p q *
              ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) := by
          have : ∀ x2, (exp (s • pairKilledQ L ν γ hν)) p q *
                (torus2WalkChain L ν hν).semigroup s x2 z2 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) =
              (torus2WalkChain L ν hν).semigroup s x2 z2 *
                ((exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none)) :=
            fun _ => by ring
          simp_rw [this, ← Finset.sum_mul, torus2WalkChain_semigroup_col_sum, one_mul]
        have hswap1 :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ x2 : FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L, ∑ z2 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  (torus2WalkChain L ν hν).semigroup s x2 z2 *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) =
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ z2 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z2 _ => hsum_x2 p q z2
        rw [hswap1]
        have hsum_z2 (q : FiniteTorus 2 L × FiniteTorus 2 L) :
            ∑ z2 : FiniteTorus 2 L, R2.semigroup (t - s) (some (q.1 - z2)) none =
              (L : ℝ) ^ 2 * p2 (t - s) := by
          dsimp [p2]
          have hbij : ∑ z2 : FiniteTorus 2 L, R2.semigroup (t - s) (some (q.1 - z2)) none =
              ∑ w : FiniteTorus 2 L, R2.semigroup (t - s) (some w) none :=
            Equiv.sum_comp (Equiv.subLeft q.1) (fun w => R2.semigroup (t - s) (some w) none)
          rw [hbij, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hstep2 :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ z2 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z2)) none) =
            (∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                (exp (s • pairKilledQ L ν γ hν)) p q * γ) * ((L : ℝ) ^ 2 * p2 (t - s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp_rw [← mul_assoc, ← Finset.mul_sum, hsum_z2]
          by_cases hq : q.1 = q.2
          · simp [hq, mul_assoc]
          · simp [hq, sub_ne_zero.2 hq]
        rw [hstep2]
        have hsum_p :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                (exp (s • pairKilledQ L ν γ hν)) p q * γ =
            (L : ℝ) ^ 2 * ∑ w : FiniteTorus 2 L, γ * R2.semigroup s (some w) (some 0) := by
          have hinner (p : FiniteTorus 2 L × FiniteTorus 2 L) :
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                  (exp (s • pairKilledQ L ν γ hν)) p q * γ =
                γ * R2.semigroup s (some (p.1 - p.2)) (some 0) := by
            rw [← Finset.sum_mul, sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ s p 0, mul_comm]
          simp_rw [hinner]
          let e2 : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
            { toFun := fun q => (q.2 + q.1, q.2)
              invFun := fun p => (p.1 - p.2, p.2)
              left_inv := fun q => Prod.ext (add_sub_cancel_left _ _) rfl
              right_inv := fun p => Prod.ext (add_sub_cancel _ _) rfl }
          rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
          simp only [e2, Equiv.coe_fn_mk, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
            show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
            nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
        rw [hsum_p]
        dsimp [dens]
        field_simp [hLpos.ne']
      have hp2_mono : p2 (t - s) ≤ p2 t := by
        dsimp [p2]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
        have hadd : R2.semigroup t (some z) none =
            ∑ w, R2.semigroup (t - s) (some z) w * R2.semigroup s w none := by
          have := R2.semigroup_add (t - s) s
          rw [sub_add_cancel] at this
          rw [this, Matrix.mul_apply]
        rw [hadd]
        calc
          R2.semigroup (t - s) (some z) none
              = R2.semigroup (t - s) (some z) none * R2.semigroup s none none := by
            rw [torus2PairChain_semigroup_none L hν hγ s, mul_one]
          _ ≤ ∑ w, R2.semigroup (t - s) (some z) w * R2.semigroup s w none :=
            Finset.single_le_sum
              (f := fun w => R2.semigroup (t - s) (some z) w * R2.semigroup s w none)
              (fun w _ => mul_nonneg (R2.semigroup_nonneg hts _ _) (R2.semigroup_nonneg hs.1 _ _))
              (Finset.mem_univ none)
      have hdens_nn : 0 ≤ dens s :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
          mul_nonneg hγ (R2.semigroup_nonneg hs.1 _ _))
      calc
        _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ 3) *
              ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
                (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 1)) x z *
                  ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = dens s * p2 (t - s) := heval
        _ ≤ dens s * p2 t := mul_le_mul_of_nonneg_left hp2_mono hdens_nn
    have hterm2 :
        (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) ≤
          dens s * p2 t := by
      have hdom :
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) ≤
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 2)) x z *
              ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right
            (matrix_exp_le_of_le hQ00_off (hsp_off 0 2) hQ00_le_02 hs.1 x z)
            (mul_nonneg (by split_ifs <;> linarith) (R2.semigroup_nonneg hts _ _))
      have heval :
          (((L : ℝ) ^ 2)⁻¹ ^ 3) *
            ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
              (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 2)) x z *
                ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) =
            dens s * p2 (t - s) := by
        simp_rw [exp_singlePairWalkQ_eq_prod L hν (by decide : (0 : Fin 3) ≠ 2)]
        let e3 : ((FiniteTorus 2 L × FiniteTorus 2 L) × FiniteTorus 2 L) ≃
            (Fin 3 → FiniteTorus 2 L) :=
          { toFun := fun q i => match i with | 0 => q.1.1 | 1 => q.2 | 2 => q.1.2
            invFun := fun y => ((y 0, y 2), y 1)
            left_inv := fun q => by rcases q with ⟨⟨a, c⟩, b⟩; rfl
            right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
        have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 2 = {1} := by decide
        simp only [herase, Finset.prod_singleton]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        have hcomp : ∀ p : FiniteTorus 2 L × FiniteTorus 2 L, ∀ x1 : FiniteTorus 2 L,
            ∑ z : Fin 3 → FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) (e3 (p, x1) 0, e3 (p, x1) 2) (z 0, z 2) *
                (torus2WalkChain L ν hν).semigroup s (e3 (p, x1) 1) (z 1) *
                ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) =
            ∑ q : FiniteTorus 2 L × FiniteTorus 2 L, ∑ z1 : FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) p q *
                (torus2WalkChain L ν hν).semigroup s x1 z1 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) := by
          intro p x1
          rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
          rfl
        simp_rw [hcomp]
        have hsum_x1 (p q : FiniteTorus 2 L × FiniteTorus 2 L) (z1 : FiniteTorus 2 L) :
            ∑ x1 : FiniteTorus 2 L,
              (exp (s • pairKilledQ L ν γ hν)) p q * (torus2WalkChain L ν hν).semigroup s x1 z1 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) =
            (exp (s • pairKilledQ L ν γ hν)) p q *
              ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) := by
          have : ∀ x1, (exp (s • pairKilledQ L ν γ hν)) p q *
                (torus2WalkChain L ν hν).semigroup s x1 z1 *
                ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) =
              (torus2WalkChain L ν hν).semigroup s x1 z1 *
                ((exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none)) :=
            fun _ => by ring
          simp_rw [this, ← Finset.sum_mul, torus2WalkChain_semigroup_col_sum, one_mul]
        have hswap1 :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ x1 : FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L, ∑ z1 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  (torus2WalkChain L ν hν).semigroup s x1 z1 *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) =
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ z1 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z1 _ => hsum_x1 p q z1
        rw [hswap1]
        have hsum_z1 (q : FiniteTorus 2 L × FiniteTorus 2 L) :
            ∑ z1 : FiniteTorus 2 L, R2.semigroup (t - s) (some (q.1 - z1)) none =
              (L : ℝ) ^ 2 * p2 (t - s) := by
          dsimp [p2]
          have hbij : ∑ z1 : FiniteTorus 2 L, R2.semigroup (t - s) (some (q.1 - z1)) none =
              ∑ w : FiniteTorus 2 L, R2.semigroup (t - s) (some w) none :=
            Equiv.sum_comp (Equiv.subLeft q.1) (fun w => R2.semigroup (t - s) (some w) none)
          rw [hbij, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hstep2 :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ z1 : FiniteTorus 2 L,
                (exp (s • pairKilledQ L ν γ hν)) p q *
                  ((if q.1 = q.2 then γ else 0) * R2.semigroup (t - s) (some (q.1 - z1)) none) =
            (∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                (exp (s • pairKilledQ L ν γ hν)) p q * γ) * ((L : ℝ) ^ 2 * p2 (t - s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp_rw [← mul_assoc, ← Finset.mul_sum, hsum_z1]
          by_cases hq : q.1 = q.2
          · simp [hq, mul_assoc]
          · simp [hq, sub_ne_zero.2 hq]
        rw [hstep2]
        have hsum_p :
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                (exp (s • pairKilledQ L ν γ hν)) p q * γ =
            (L : ℝ) ^ 2 * ∑ w : FiniteTorus 2 L, γ * R2.semigroup s (some w) (some 0) := by
          have hinner (p : FiniteTorus 2 L × FiniteTorus 2 L) :
              ∑ q : FiniteTorus 2 L × FiniteTorus 2 L with q.1 - q.2 = 0,
                  (exp (s • pairKilledQ L ν γ hν)) p q * γ =
                γ * R2.semigroup s (some (p.1 - p.2)) (some 0) := by
            rw [← Finset.sum_mul, sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ s p 0, mul_comm]
          simp_rw [hinner]
          let e2 : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
            { toFun := fun q => (q.2 + q.1, q.2)
              invFun := fun p => (p.1 - p.2, p.2)
              left_inv := fun q => Prod.ext (add_sub_cancel_left _ _) rfl
              right_inv := fun p => Prod.ext (add_sub_cancel _ _) rfl }
          rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
          simp only [e2, Equiv.coe_fn_mk, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
            show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
            nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
        rw [hsum_p]
        dsimp [dens]
        field_simp [hLpos.ne']
      have hp2_mono : p2 (t - s) ≤ p2 t := by
        dsimp [p2]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
        have hadd : R2.semigroup t (some z) none =
            ∑ w, R2.semigroup (t - s) (some z) w * R2.semigroup s w none := by
          have := R2.semigroup_add (t - s) s
          rw [sub_add_cancel] at this
          rw [this, Matrix.mul_apply]
        rw [hadd]
        calc
          R2.semigroup (t - s) (some z) none
              = R2.semigroup (t - s) (some z) none * R2.semigroup s none none := by
            rw [torus2PairChain_semigroup_none L hν hγ s, mul_one]
          _ ≤ ∑ w, R2.semigroup (t - s) (some z) w * R2.semigroup s w none :=
            Finset.single_le_sum
              (f := fun w => R2.semigroup (t - s) (some z) w * R2.semigroup s w none)
              (fun w _ => mul_nonneg (R2.semigroup_nonneg hts _ _) (R2.semigroup_nonneg hs.1 _ _))
              (Finset.mem_univ none)
      have hdens_nn : 0 ≤ dens s :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
          mul_nonneg hγ (R2.semigroup_nonneg hs.1 _ _))
      calc
        _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ 3) *
              ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
                (exp (s • singlePairWalkQ L ν γ hν (0 : Fin 3) 2)) x z *
                  ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = dens s * p2 (t - s) := heval
        _ ≤ dens s * p2 t := mul_le_mul_of_nonneg_left hp2_mono hdens_nn
    have hsplit :
        (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none +
               (if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) =
        (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none) +
        (((L : ℝ) ^ 2)⁻¹ ^ 3) *
          ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
            (exp (s • Q00)) x z *
              ((if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
    rw [hsplit]
    linarith
  have hcont_L : Continuous (fun s => (((L : ℝ) ^ 2)⁻¹ ^ 3) *
      ∑ x : Fin 3 → FiniteTorus 2 L, ∑ z : Fin 3 → FiniteTorus 2 L,
        (exp (s • Q00)) x z *
          ((if z 0 = z 1 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 2)) none +
           (if z 0 = z 2 then γ else 0) * R2.semigroup (t - s) (some (z 0 - z 1)) none)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun z _ => ?_)
    have hc1 : Continuous (fun s => (exp (s • Q00)) x z) :=
      continuous_iff_continuousAt.2 fun s => (matrix_exp_hasDerivAt Q00 s x z).continuousAt
    have hc2 : Continuous (fun s => R2.semigroup (t - s) (some (z 0 - z 2)) none) :=
      (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some (z 0 - z 2)) none).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hc3 : Continuous (fun s => R2.semigroup (t - s) (some (z 0 - z 1)) none) :=
      (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some (z 0 - z 1)) none).continuousAt).comp
        (continuous_const.sub continuous_id)
    exact hc1.mul ((continuous_const.mul hc2).add (continuous_const.mul hc3))
  have hcont_R : Continuous (fun s => 2 * dens s * p2 t) := by
    refine (continuous_const.mul ?_).mul continuous_const
    exact continuous_const.mul (continuous_finsetSum _ fun z _ => continuous_const.mul
      (continuous_iff_continuousAt.2 fun s =>
        (R2.hasDerivAt_semigroup s (some z) (some 0)).continuousAt))
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, 2 * dens s * p2 t :=
      intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
        (hcont_R.intervalIntegrable 0 t) hbound_s
    _ = 2 * (∫ s in (0 : ℝ)..t, dens s) * p2 t := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    _ = 2 * (p2 t) ^ 2 := by rw [hdens_int]; ring

end ProductWalksAndThreeLineage

section SpatialCoalescent

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (L : ℕ) [NeZero L]

private theorem exp_pairKilledQ_translate {ν γ : ℝ} (hν : 0 ≤ ν) (t : ℝ)
    (c : FiniteTorus 2 L) (p q : FiniteTorus 2 L × FiniteTorus 2 L) :
    (exp (t • pairKilledQ L ν γ hν)) (p.1 + c, p.2 + c) (q.1 + c, q.2 + c) =
      (exp (t • pairKilledQ L ν γ hν)) p q := by
  let A := pairKilledQ L ν γ hν
  have htr : ∀ a b : FiniteTorus 2 L × FiniteTorus 2 L,
      A (a.1 + c, a.2 + c) (b.1 + c, b.2 + c) = A a b := by
    intro a b
    dsimp [A, pairKilledQ, torus2WalkChain]
    simp only [add_left_inj, add_sub_add_right_eq_sub, Prod.ext_iff]
  let M : ℝ → Matrix (FiniteTorus 2 L × FiniteTorus 2 L)
      (FiniteTorus 2 L × FiniteTorus 2 L) ℝ :=
    fun s a b => (exp (s • A)) (a.1 + c, a.2 + c) (b.1 + c, b.2 + c)
  have hM0 : M 0 = 1 := by
    ext a b
    simp [M, Matrix.one_apply, Prod.ext_iff]
  have hMd : ∀ s a b, HasDerivAt (fun u => M u a b) ((A * M s) a b) s := by
    intro s a b
    open scoped Matrix.Norms.Operator in
    have hd := ((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ (a.1 + c, a.2 + c) (b.1 + c, b.2 + c))).hasFDerivAt
        (x := exp (s • A))).comp_hasDerivAt s (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s)
    have hd' : HasDerivAt (fun u => M u a b)
        ((A * exp (s • A)) (a.1 + c, a.2 + c) (b.1 + c, b.2 + c)) s := hd
    refine hd'.congr_deriv ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let e : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
      { toFun := fun z => (z.1 + c, z.2 + c)
        invFun := fun z => (z.1 - c, z.2 - c)
        left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
        right_inv := fun z => Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _) }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [e, M]
    rw [htr a z]
  exact congrFun (congrFun (matrix_exp_ode_unique A M hM0 hMd t) p) q

theorem sum_exp_pairKilledQ_diag_eq {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (z0 : FiniteTorus 2 L) :
    ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
        (exp (t • pairKilledQ L ν γ hν)) p (z0, z0) =
      ∑ w : FiniteTorus 2 L, (torus2PairChain L ν γ hν hγ).semigroup t (some w) (some 0) := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  have hinv (z : FiniteTorus 2 L) :
      ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (exp (t • pairKilledQ L ν γ hν)) p (z, z) =
        ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (exp (t • pairKilledQ L ν γ hν)) p (z0, z0) := by
    let e : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
      { toFun := fun p => (p.1 + (z - z0), p.2 + (z - z0))
        invFun := fun p => (p.1 - (z - z0), p.2 - (z - z0))
        left_inv := fun p => Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
        right_inv := fun p => Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _) }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [e]
    have hzz : (z, z) = (z0 + (z - z0), z0 + (z - z0)) := by
      ext <;> simp [add_sub_cancel]
    rw [hzz]
    exact exp_pairKilledQ_translate L hν t (z - z0) p (z0, z0)
  have htot : (L : ℝ) ^ 2 *
      ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (exp (t • pairKilledQ L ν γ hν)) p (z0, z0) =
      (L : ℝ) ^ 2 * ∑ w : FiniteTorus 2 L,
        (torus2PairChain L ν γ hν hγ).semigroup t (some w) (some 0) := by
    have hLcard : (Fintype.card (FiniteTorus 2 L) : ℝ) = (L : ℝ) ^ 2 := by
      simp [FiniteTorus, ZMod.card]
    have h1 : (L : ℝ) ^ 2 * ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
        (exp (t • pairKilledQ L ν γ hν)) p (z0, z0) =
        ∑ z : FiniteTorus 2 L, ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
          (exp (t • pairKilledQ L ν γ hν)) p (z, z) := by
      simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hLcard]
    rw [h1, Finset.sum_comm]
    have hinner (p : FiniteTorus 2 L × FiniteTorus 2 L) :
        ∑ z : FiniteTorus 2 L, (exp (t • pairKilledQ L ν γ hν)) p (z, z) =
          (torus2PairChain L ν γ hν hγ).semigroup t (some (p.1 - p.2)) (some 0) := by
      rw [← sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ t p 0]
      refine (Finset.sum_nbij' (fun q => q.1) (fun z => (z, z)) ?_ ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro z _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_self z⟩
      · intro q hq
        exact Prod.ext rfl (sub_eq_zero.1 (Finset.mem_filter.1 hq).2)
      · intro _ _; rfl
      · intro q hq
        have h12 : q.1 = q.2 := sub_eq_zero.1 (Finset.mem_filter.1 hq).2
        exact congrArg (exp (t • pairKilledQ L ν γ hν) p) (Prod.ext rfl h12.symm)
    simp_rw [hinner]
    let e2 : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
      { toFun := fun q => (q.2 + q.1, q.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun q => Prod.ext (add_sub_cancel_left _ _) rfl
        right_inv := fun p => Prod.ext (add_sub_cancel _ _) rfl }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp only [e2, Equiv.coe_fn_mk, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hLcard, ← Finset.mul_sum]
  exact mul_left_cancel₀ hLpos.ne' htot

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
abbrev SpatialConfig (α : Type*) [Fintype α] [DecidableEq α] (L : ℕ) :=
  Σ π : Finpartition (univ : Finset α), (π.parts → FiniteTorus 2 L)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
def SpatialConfig.part (x : SpatialConfig α L) : Finpartition (univ : Finset α) := x.1

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
abbrev pairCoLocated {π : Finpartition (univ : Finset α)} (f : π.parts → FiniteTorus 2 L)
    (s : Finset (Finset α)) : Prop :=
  ∀ a : π.parts, a.1 ∈ s → ∀ b : π.parts, b.1 ∈ s → f a = f b

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def mergeLoc {π : Finpartition (univ : Finset α)} (f : π.parts → FiniteTorus 2 L)
    (s : Finset (Finset α)) : (mergeBlocks π s).parts → FiniteTorus 2 L :=
  fun c =>
    if hc : c.1 ∈ π.parts then f ⟨c.1, hc⟩
    else if h : ∃ a : π.parts, a.1 ∈ s then f (Classical.choose h) else 0

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def mergeConfig {π : Finpartition (univ : Finset α)} (f : π.parts → FiniteTorus 2 L)
    (s : Finset (Finset α)) : SpatialConfig α L :=
  ⟨mergeBlocks π s, mergeLoc L f s⟩

omit [NeZero L] in
theorem pairCoLocated_pair_iff {π : Finpartition (univ : Finset α)} (f : π.parts → FiniteTorus 2 L)
    (a b : π.parts) : pairCoLocated L f ({a.1, b.1} : Finset (Finset α)) ↔ f a = f b := by
  constructor
  · intro h
    exact h a (by simp) b (by simp)
  · intro hab u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · have : u = a := Subtype.ext hu
      have : v = a := Subtype.ext hv
      subst_vars; rfl
    · have : u = a := Subtype.ext hu
      have : v = b := Subtype.ext hv
      subst_vars; exact hab
    · have : u = b := Subtype.ext hu
      have : v = a := Subtype.ext hv
      subst_vars; exact hab.symm
    · have : u = b := Subtype.ext hu
      have : v = b := Subtype.ext hv
      subst_vars; rfl

omit [NeZero L] in
theorem mergeLoc_sup {π : Finpartition (univ : Finset α)} {f : π.parts → FiniteTorus 2 L}
    {s : Finset (Finset α)} (hs : s ⊆ π.parts) (hc : s.card = 2) (hcol : pairCoLocated L f s)
    (a : π.parts) (ha : a.1 ∈ s) :
    mergeLoc L f s ⟨s.sup id, by
      rw [parts_mergeBlocks hs (Finset.card_pos.1 (by omega))]
      exact Finset.mem_insert_self _ _⟩ = f a := by
  dsimp [mergeLoc]
  rw [dite_eq_right (sup_notMem_parts hs hc)]
  have hex : ∃ u : π.parts, u.1 ∈ s := ⟨a, ha⟩
  rw [dite_eq_left hex]
  exact hcol (Classical.choose hex) (Classical.choose_spec hex) a ha

omit [NeZero L] in
theorem mergeLoc_old {π : Finpartition (univ : Finset α)} (f : π.parts → FiniteTorus 2 L)
    (s : Finset (Finset α)) (c : (mergeBlocks π s).parts) (hc : c.1 ∈ π.parts) :
    mergeLoc L f s c = f ⟨c.1, hc⟩ := by
  dsimp [mergeLoc]
  rw [dite_eq_left hc]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2CoalChain (α : Type*) [Fintype α] [DecidableEq α] (L : ℕ) [NeZero L]
    (ν γ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) : RateChain (SpatialConfig α L) where
  Q x y :=
    (if h : x.1 = y.1 then prodWalkQ L x.1.parts ν hν x.2 (h ▸ y.2) else 0) +
    ∑ s ∈ powersetCard 2 x.1.parts,
      if pairCoLocated L x.2 s then
        (if y = mergeConfig L x.2 s then γ else 0) - (if y = x then γ else 0)
      else 0
  off_diag_nonneg x y hxy := by
    refine add_nonneg ?_ (Finset.sum_nonneg fun s _ => ?_)
    · split_ifs with h
      · have hne : x.2 ≠ (h ▸ y.2) := by
          intro heq
          apply hxy
          cases x; cases y; dsimp at h heq; subst h; subst heq; rfl
        exact prodWalkQ_off_diag_nonneg L hν x.2 (h ▸ y.2) hne
      · exact le_rfl
    · rw [ite_eq_right hxy.symm, sub_zero]
      split_ifs <;> linarith
  row_sum x := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ y : SpatialConfig α L,
        (if h : x.1 = y.1 then prodWalkQ L x.1.parts ν hν x.2 (h ▸ y.2) else 0) = 0 := by
      rw [Fintype.sum_sigma]
      have hfib (σ : Finpartition (univ : Finset α)) :
          ∑ g : σ.parts → FiniteTorus 2 L,
              (if h : x.1 = σ then prodWalkQ L x.1.parts ν hν x.2 (h ▸ g) else 0) = 0 := by
        by_cases h : x.1 = σ
        · subst h
          simp only [↓reduceDIte]
          exact prodWalkQ_row_sum L hν x.2
        · simp [h]
      exact Finset.sum_eq_zero fun σ _ => hfib σ
    have h2 : ∑ y : SpatialConfig α L, ∑ s ∈ powersetCard 2 x.1.parts,
        (if pairCoLocated L x.2 s then
          (if y = mergeConfig L x.2 s then γ else 0) - (if y = x then γ else 0) else 0) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hcol : pairCoLocated L x.2 s
      · simp_rw [ite_eq_left hcol]; simp [Finset.sum_sub_distrib]
      · simp_rw [ite_eq_right hcol]; simp
    rw [h1, h2, add_zero]

theorem torus2CoalChain_Q_mono {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (x y : SpatialConfig α L) (h : (torus2CoalChain α L ν γ hν hγ).Q x y ≠ 0) :
    x.1 ≤ y.1 := by
  by_contra hnot
  apply h
  dsimp [torus2CoalChain]
  have hne : x.1 ≠ y.1 := fun heq => hnot (heq ▸ le_rfl)
  rw [dite_eq_right hne, zero_add]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hne1 : y ≠ mergeConfig L x.2 s := fun heq => by
    apply hnot
    rw [heq]
    exact le_mergeBlocks x.1 s
  have hne2 : y ≠ x := fun heq => hne (congrArg Sigma.fst heq).symm
  simp [hne1, hne2]

theorem torus2CoalChain_scale_semigroup {ν γ h t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    (torus2CoalChain α L (h * ν) (h * γ) (mul_nonneg hh hν) (mul_nonneg hh hγ)).semigroup t =
      (torus2CoalChain α L ν γ hν hγ).semigroup (t * h) := by
  have hQ : (torus2CoalChain α L (h * ν) (h * γ) (mul_nonneg hh hν) (mul_nonneg hh hγ)).Q =
      h • (torus2CoalChain α L ν γ hν hγ).Q := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul]
    dsimp [torus2CoalChain]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with hxy
      · dsimp [prodWalkQ, torus2WalkChain]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · ring
    · refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
  change exp (t • (torus2CoalChain α L (h * ν) (h * γ) _ _).Q) =
    exp ((t * h) • (torus2CoalChain α L ν γ hν hγ).Q)
  rw [hQ, smul_smul]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def fiberUnif (π : Finpartition (univ : Finset α)) (x : SpatialConfig α L) : ℝ :=
  if x.1 = π then ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card else 0

omit [NeZero L] in
theorem fiberUnif_nonneg (π : Finpartition (univ : Finset α)) (x : SpatialConfig α L) :
    0 ≤ fiberUnif L π x := by
  dsimp [fiberUnif]
  split_ifs <;> positivity

theorem fiberUnif_sum (π : Finpartition (univ : Finset α)) :
    ∑ x : SpatialConfig α L, fiberUnif L π x = 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  rw [Fintype.sum_sigma]
  have h0 (σ : Finpartition (univ : Finset α)) (h : σ ≠ π) :
      ∑ g : σ.parts → FiniteTorus 2 L, fiberUnif L π ⟨σ, g⟩ = 0 :=
    Finset.sum_eq_zero fun g _ => by simp [fiberUnif, h]
  rw [Finset.sum_eq_single π (fun σ _ h => h0 σ h) (fun h => (h (Finset.mem_univ π)).elim)]
  simp only [fiberUnif, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
    nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem uniform_singlePair_merge_eval {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) {s : Finset (Finset α)}
    (hs : s ∈ powersetCard 2 π.parts) {a b : π.parts} (hab : a ≠ b) (hsab : s = {a.1, b.1})
    (u : ℝ) (hfun : ((mergeBlocks π s).parts → FiniteTorus 2 L) → ℝ) :
    (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
          (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) =
      (((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L,
        γ * (torus2PairChain L ν γ hν hγ).semigroup u (some w) (some 0)) *
      ((((L : ℝ) ^ 2)⁻¹ ^ (mergeBlocks π s).parts.card) *
        ∑ g' : (mergeBlocks π s).parts → FiniteTorus 2 L, hfun g') := by
  have hs_sub : s ⊆ π.parts := (Finset.mem_powersetCard.1 hs).1
  have hs_card : s.card = 2 := (Finset.mem_powersetCard.1 hs).2
  have hs_ne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hcard_m : (mergeBlocks π s).parts.card + 1 = π.parts.card :=
    card_parts_mergeBlocks hs_sub hs_card
  have hparts_eq : (mergeBlocks π s).parts = insert (s.sup id) (π.parts \ s) :=
    parts_mergeBlocks hs_sub hs_ne
  let rest : Finset π.parts := (Finset.univ.erase a).erase b
  have ha_not : a ∉ rest := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  have hb_not : b ∉ rest := fun h => (Finset.mem_erase.1 h).1 rfl
  let eSplit : ((FiniteTorus 2 L × FiniteTorus 2 L) × (rest → FiniteTorus 2 L)) ≃
      (π.parts → FiniteTorus 2 L) :=
    { toFun := fun q i =>
        if hi : i = a then q.1.1
        else if hi' : i = b then q.1.2
        else q.2 ⟨i, Finset.mem_erase.2 ⟨hi', Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩⟩
      invFun := fun f => ((f a, f b), fun j => f j.1)
      left_inv := fun q => by
        rcases q with ⟨⟨z1, z2⟩, r⟩
        refine Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) ?_
        ext ⟨j, hj⟩
        have hja : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        have hjb : j ≠ b := (Finset.mem_erase.1 hj).1
        simp [hja, hjb]
      right_inv := fun f => by
        ext i
        by_cases hia : i = a
        · subst hia; simp
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib] }
  let supPart : (mergeBlocks π s).parts :=
    ⟨s.sup id, by rw [hparts_eq]; exact Finset.mem_insert_self _ _⟩
  have hmem_merge (c : (mergeBlocks π s).parts) :
      c.1 ∈ insert (s.sup id) (π.parts \ s) := hparts_eq ▸ c.2
  let eMerge : (FiniteTorus 2 L × (rest → FiniteTorus 2 L)) ≃
      ((mergeBlocks π s).parts → FiniteTorus 2 L) :=
    { toFun := fun q c =>
        if hc : c.1 ∈ π.parts then
          have hne_a : (⟨c.1, hc⟩ : π.parts) ≠ a := fun h => by
            rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
            · exact sup_notMem_parts hs_sub hs_card (h1 ▸ hc)
            · have hmem : c.1 ∈ ({a.1, b.1} : Finset (Finset α)) :=
                Finset.mem_insert.2 (Or.inl (congrArg Subtype.val h))
              exact (Finset.mem_sdiff.1 h2).2 (hsab.symm ▸ hmem)
          have hne_b : (⟨c.1, hc⟩ : π.parts) ≠ b := fun h => by
            rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
            · exact sup_notMem_parts hs_sub hs_card (h1 ▸ hc)
            · have hmem : c.1 ∈ ({a.1, b.1} : Finset (Finset α)) :=
                Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (congrArg Subtype.val h)))
              exact (Finset.mem_sdiff.1 h2).2 (hsab.symm ▸ hmem)
          q.2 ⟨⟨c.1, hc⟩, Finset.mem_erase.2 ⟨hne_b, Finset.mem_erase.2 ⟨hne_a, Finset.mem_univ _⟩⟩⟩
        else q.1
      invFun := fun g' =>
        (g' supPart, fun j => g' ⟨j.1.1, by
          rw [hparts_eq]
          refine Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨j.1.2, ?_⟩)
          rw [hsab]
          intro hmem
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · exact (Finset.mem_erase.1 (Finset.mem_erase.1 j.2).2).1 (Subtype.ext h1)
          · exact (Finset.mem_erase.1 j.2).1 (Subtype.ext (Finset.mem_singleton.1 h2))⟩)
      left_inv := fun q => by
        rcases q with ⟨z0, r⟩
        refine Prod.ext ?_ ?_
        · dsimp [supPart]
          rw [dite_eq_right (sup_notMem_parts hs_sub hs_card)]
        · funext ⟨j, hj⟩
          dsimp
          rw [ite_eq_left j.2]
      right_inv := fun g' => by
        funext c
        by_cases hc : c.1 ∈ π.parts
        · dsimp; rw [ite_eq_left hc]
        · dsimp; rw [ite_eq_right hc]
          rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
          · exact congrArg g' (Subtype.ext h1.symm)
          · exact (hc (Finset.mem_sdiff.1 h2).1).elim }
  have hmergeLoc_eq (z0 : FiniteTorus 2 L) (r : rest → FiniteTorus 2 L) :
      mergeLoc L (eSplit ((z0, z0), r)) s = eMerge (z0, r) := by
    funext c
    by_cases hc : c.1 ∈ π.parts
    · rw [mergeLoc_old L _ s c hc]
      dsimp [eMerge]
      rw [dite_eq_left hc]
      have hne_a : (⟨c.1, hc⟩ : π.parts) ≠ a := fun h => by
        rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
        · exact sup_notMem_parts hs_sub hs_card (h1 ▸ hc)
        · have hmem : c.1 ∈ ({a.1, b.1} : Finset (Finset α)) :=
            Finset.mem_insert.2 (Or.inl (congrArg Subtype.val h))
          exact (Finset.mem_sdiff.1 h2).2 (hsab.symm ▸ hmem)
      have hne_b : (⟨c.1, hc⟩ : π.parts) ≠ b := fun h => by
        rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
        · exact sup_notMem_parts hs_sub hs_card (h1 ▸ hc)
        · have hmem : c.1 ∈ ({a.1, b.1} : Finset (Finset α)) :=
            Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (congrArg Subtype.val h)))
          exact (Finset.mem_sdiff.1 h2).2 (hsab.symm ▸ hmem)
      dsimp [eSplit]
      rw [dite_eq_right hne_a, dite_eq_right hne_b]
    · rcases Finset.mem_insert.1 (hmem_merge c) with h1 | h2
      · have hc_eq : c = supPart := Subtype.ext h1
        rw [hc_eq]
        have hcol : pairCoLocated L (eSplit ((z0, z0), r)) s := by
          rw [hsab, pairCoLocated_pair_iff]
          simp [eSplit, hab.symm]
        have ha_mem : a.1 ∈ s := by rw [hsab]; simp
        rw [mergeLoc_sup L hs_sub hs_card hcol a ha_mem]
        dsimp [eSplit, eMerge, supPart]
        rw [dite_eq_right (sup_notMem_parts hs_sub hs_card)]
        simp
      · exact (hc (Finset.mem_sdiff.1 h2).1).elim
  simp_rw [exp_singlePairWalkQ_eq_prod L hν hab]
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hinner_g (p : FiniteTorus 2 L × FiniteTorus 2 L) (rf : rest → FiniteTorus 2 L) :
      ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • pairKilledQ L ν γ hν)) (eSplit (p, rf) a, eSplit (p, rf) b) (g a, g b) *
          (∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u (eSplit (p, rf) j) (g j)) *
          (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) =
      ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
        (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) *
          (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
          γ * hfun (eMerge (z0, rg)) := by
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    have h1 (z1 z2 : FiniteTorus 2 L) (rg : rest → FiniteTorus 2 L) :
        pairCoLocated L (eSplit ((z1, z2), rg)) s ↔ z1 = z2 := by
      rw [hsab, pairCoLocated_pair_iff]
      simp [eSplit, hab.symm]
    have h2 (z1 : FiniteTorus 2 L) :
        ∑ z2 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (eSplit (p, rf) a, eSplit (p, rf) b)
              (eSplit ((z1, z2), rg) a, eSplit ((z1, z2), rg) b) *
            (∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u
              (eSplit (p, rf) j) (eSplit ((z1, z2), rg) j)) *
            (if pairCoLocated L (eSplit ((z1, z2), rg)) s then γ else 0) *
            hfun (mergeLoc L (eSplit ((z1, z2), rg)) s) =
        ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z1, z1) *
            (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
            γ * hfun (eMerge (z1, rg)) := by
      rw [Finset.sum_eq_single z1]
      · refine Finset.sum_congr rfl fun rg _ => ?_
        rw [ite_eq_left ((h1 z1 z1 rg).2 rfl), hmergeLoc_eq z1 rg]
        have hpa : eSplit (p, rf) a = p.1 := by simp [eSplit]
        have hpb : eSplit (p, rf) b = p.2 := by simp [eSplit, hab.symm]
        have hga : eSplit ((z1, z1), rg) a = z1 := by simp [eSplit]
        have hgb : eSplit ((z1, z1), rg) b = z1 := by simp [eSplit, hab.symm]
        have hprod : ∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u
              (eSplit (p, rf) j) (eSplit ((z1, z1), rg) j) =
            ∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j) := by
          rw [← Finset.prod_coe_sort rest]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hja : j.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 j.2).2).1
          have hjb : j.1 ≠ b := (Finset.mem_erase.1 j.2).1
          simp [eSplit, hja, hjb]
        rw [hpa, hpb, hga, hgb, hprod]
      · intro z2 _ hz2
        refine Finset.sum_eq_zero fun rg _ => ?_
        rw [ite_eq_right (mt (h1 z1 z2 rg).1 (Ne.symm hz2)), mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ z1)).elim
    exact Finset.sum_congr rfl fun z1 _ => h2 z1
  have hinner_all :
      ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ rf : rest → FiniteTorus 2 L,
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) (eSplit (p, rf) a, eSplit (p, rf) b) (g a, g b) *
            (∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u (eSplit (p, rf) j) (g j)) *
            (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) =
      ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ rf : rest → FiniteTorus 2 L,
        ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) *
            (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
            γ * hfun (eMerge (z0, rg)) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun rf _ => hinner_g p rf
  rw [hinner_all]
  have hcol_prod (rg : rest → FiniteTorus 2 L) :
      ∑ rf : rest → FiniteTorus 2 L,
          ∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j) = 1 := by
    rw [← Fintype.prod_sum
      (fun (j : rest) (z : FiniteTorus 2 L) => (torus2WalkChain L ν hν).semigroup u z (rg j))]
    exact Finset.prod_eq_one fun j _ => torus2WalkChain_semigroup_col_sum L hν u (rg j)
  have hsum_main :
      ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ rf : rest → FiniteTorus 2 L,
        ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) *
            (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
            γ * hfun (eMerge (z0, rg)) =
      (∑ w : FiniteTorus 2 L,
          γ * (torus2PairChain L ν γ hν hγ).semigroup u (some w) (some 0)) *
        ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L, hfun (eMerge (z0, rg)) := by
    have hstep1 (p : FiniteTorus 2 L × FiniteTorus 2 L) :
        ∑ rf : rest → FiniteTorus 2 L, ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) *
            (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
            γ * hfun (eMerge (z0, rg)) =
        ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) * (γ * hfun (eMerge (z0, rg))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rg _ => ?_
      have hre (rf : rest → FiniteTorus 2 L) :
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) *
              (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
              γ * hfun (eMerge (z0, rg)) =
            (∏ j : rest, (torus2WalkChain L ν hν).semigroup u (rf j) (rg j)) *
              ((exp (u • pairKilledQ L ν γ hν)) p (z0, z0) * (γ * hfun (eMerge (z0, rg)))) := by
        ring
      simp_rw [hre, ← Finset.sum_mul, hcol_prod rg, one_mul]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 (z0 : FiniteTorus 2 L) :
        ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L,
          (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) * (γ * hfun (eMerge (z0, rg))) =
        (∑ w : FiniteTorus 2 L,
            γ * (torus2PairChain L ν γ hν hγ).semigroup u (some w) (some 0)) *
          ∑ rg : rest → FiniteTorus 2 L, hfun (eMerge (z0, rg)) := by
      rw [Finset.sum_comm]
      have h3 (rg : rest → FiniteTorus 2 L) :
          ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
            (exp (u • pairKilledQ L ν γ hν)) p (z0, z0) * (γ * hfun (eMerge (z0, rg))) =
          (∑ w : FiniteTorus 2 L,
              γ * (torus2PairChain L ν γ hν hγ).semigroup u (some w) (some 0)) *
            hfun (eMerge (z0, rg)) := by
        rw [← Finset.sum_mul, sum_exp_pairKilledQ_diag_eq L hν hγ u z0, ← Finset.mul_sum]
        ring
      simp_rw [h3, ← Finset.mul_sum]
    simp_rw [hstep2, ← Finset.mul_sum]
  rw [hsum_main]
  have hmerge_sum :
      ∑ z0 : FiniteTorus 2 L, ∑ rg : rest → FiniteTorus 2 L, hfun (eMerge (z0, rg)) =
        ∑ g' : (mergeBlocks π s).parts → FiniteTorus 2 L, hfun g' := by
    rw [← Fintype.sum_prod_type
      (fun q : FiniteTorus 2 L × (rest → FiniteTorus 2 L) => hfun (eMerge q)),
      Equiv.sum_comp eMerge]
  rw [hmerge_sum, ← hcard_m, pow_succ]
  ring

end SpatialCoalescent

end Rhone.Coalescent
