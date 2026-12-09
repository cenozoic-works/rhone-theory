/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Rhone.Dynamics.Clines.FisherKppWaveTheory
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Dynamics.FitnessWave

/-!
# Stochastic Fisher–KPP SPDE, branching–coalescing duality, and asymptotic MMQ/BD wave speed law

Source: mueller_mytnik_quastel2011, Thm 1.1; brunet_derrida1997, eq. (4). -/

@[expose] public section

namespace Rhone.Statistics.StochasticFisherKpp

open Filter
open scoped Topology

section DispersionAndLatticeSpde

noncomputable def fkppMinSpeed (D s : ℝ) : ℝ :=
  2 * Real.sqrt (D * s)

noncomputable def fkppDispersion (D s lam : ℝ) : ℝ :=
  D * lam + s / lam

noncomputable def fkppCriticalSlope (D s : ℝ) : ℝ :=
  Real.sqrt (s / D)

theorem fkppMinSpeed_eq_criticalSpeed (D s : ℝ) :
    fkppMinSpeed D s = Rhone.Dynamics.FisherKppWaveTheory.criticalSpeed D s := by
  simp only [fkppMinSpeed, Rhone.Dynamics.FisherKppWaveTheory.criticalSpeed, mul_comm]

theorem fkppMinSpeed_pos {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    0 < fkppMinSpeed D s :=
  mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hD hs))

theorem fkppCriticalSlope_pos {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    0 < fkppCriticalSlope D s :=
  Real.sqrt_pos.mpr (div_pos hs hD)

private lemma fkppDispersion_sub_minSpeed {D s lam : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hlam : 0 < lam) :
    fkppDispersion D s lam - fkppMinSpeed D s =
      (Real.sqrt (D * lam) - Real.sqrt (s / lam)) ^ 2 := by
  have hDl : 0 ≤ D * lam := le_of_lt (mul_pos hD hlam)
  have hsl : 0 ≤ s / lam := le_of_lt (div_pos hs hlam)
  have hprod : D * lam * (s / lam) = D * s := by
    field_simp [ne_of_gt hlam]
  have hmul : Real.sqrt (D * lam) * Real.sqrt (s / lam) = Real.sqrt (D * s) := by
    rw [← Real.sqrt_mul hDl, hprod]
  unfold fkppDispersion fkppMinSpeed
  calc
    D * lam + s / lam - 2 * Real.sqrt (D * s)
        = Real.sqrt (D * lam) ^ 2 + Real.sqrt (s / lam) ^ 2 -
            2 * (Real.sqrt (D * lam) * Real.sqrt (s / lam)) := by
          rw [Real.sq_sqrt hDl, Real.sq_sqrt hsl, hmul]
    _ = (Real.sqrt (D * lam) - Real.sqrt (s / lam)) ^ 2 := by ring

theorem fkpp_dispersion_ge_minSpeed {D s lam : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hlam : 0 < lam) :
    fkppMinSpeed D s ≤ fkppDispersion D s lam := by
  have hsub := fkppDispersion_sub_minSpeed hD hs hlam
  have hsq : 0 ≤ (Real.sqrt (D * lam) - Real.sqrt (s / lam)) ^ 2 := sq_nonneg _
  linarith

theorem fkpp_dispersion_attained_at_critical_slope {D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) :
    fkppDispersion D s (fkppCriticalSlope D s) = fkppMinSpeed D s := by
  have hlam : 0 < fkppCriticalSlope D s := fkppCriticalSlope_pos hD hs
  have hsub := fkppDispersion_sub_minSpeed hD hs hlam
  have heq : D * fkppCriticalSlope D s = s / fkppCriticalSlope D s := by
    rw [eq_div_iff (ne_of_gt hlam)]
    unfold fkppCriticalSlope
    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt (div_pos hs hD)),
      mul_div_cancel₀ s (ne_of_gt hD)]
  rw [heq, sub_self, zero_pow two_ne_zero] at hsub
  linarith

theorem fkpp_dispersion_eq_minSpeed_iff {D s lam : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hlam : 0 < lam) :
    fkppDispersion D s lam = fkppMinSpeed D s ↔ lam = fkppCriticalSlope D s := by
  constructor
  · intro h
    have hsub := fkppDispersion_sub_minSpeed hD hs hlam
    rw [h, sub_self] at hsub
    have hsq0 : Real.sqrt (D * lam) - Real.sqrt (s / lam) = 0 :=
      sq_eq_zero_iff.mp hsub.symm
    have hsqrt : Real.sqrt (D * lam) = Real.sqrt (s / lam) := sub_eq_zero.mp hsq0
    have hDl : 0 ≤ D * lam := le_of_lt (mul_pos hD hlam)
    have hsl : 0 ≤ s / lam := le_of_lt (div_pos hs hlam)
    have hbal : D * lam = s / lam := (Real.sqrt_inj hDl hsl).mp hsqrt
    have hsq : lam ^ 2 = s / D := by
      have hmul : D * lam * lam = s := by
        rw [hbal, div_mul_cancel₀ s (ne_of_gt hlam)]
      rw [eq_div_iff (ne_of_gt hD)]
      linarith [show lam ^ 2 * D = D * lam * lam by ring]
    unfold fkppCriticalSlope
    rw [← hsq, Real.sqrt_sq (le_of_lt hlam)]
  · intro h
    rw [h]
    exact fkpp_dispersion_attained_at_critical_slope hD hs

theorem fkpp_dispersion_isGLB {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    IsGLB (fkppDispersion D s '' Set.Ioi 0) (fkppMinSpeed D s) := by
  refine IsLeast.isGLB ⟨?_, ?_⟩
  · exact ⟨fkppCriticalSlope D s, fkppCriticalSlope_pos hD hs,
      fkpp_dispersion_attained_at_critical_slope hD hs⟩
  · intro y hy
    rcases hy with ⟨lam, hlam, rfl⟩
    exact fkpp_dispersion_ge_minSpeed hD hs hlam

def discreteLaplacian (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u (i + 1) - 2 * u i + u (i - 1)

def latticeFkppDrift (D s : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  D * discreteLaplacian u i + s * u i * (1 - u i)

def latticeFkppNoiseVar (eps : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  eps * u i * (1 - u i)

noncomputable def latticeFkppNoiseAmp (eps : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  Real.sqrt (latticeFkppNoiseVar eps u i)

theorem latticeFkppDrift_const_zero (D s : ℝ) (i : ℤ) :
    latticeFkppDrift D s (fun _ => 0) i = 0 := by
  simp only [latticeFkppDrift, discreteLaplacian]
  ring

theorem latticeFkppDrift_const_one (D s : ℝ) (i : ℤ) :
    latticeFkppDrift D s (fun _ => 1) i = 0 := by
  simp only [latticeFkppDrift, discreteLaplacian]
  ring

theorem latticeFkppNoiseVar_const_zero (eps : ℝ) (i : ℤ) :
    latticeFkppNoiseVar eps (fun _ => 0) i = 0 := by
  simp only [latticeFkppNoiseVar]
  ring

theorem latticeFkppNoiseVar_const_one (eps : ℝ) (i : ℤ) :
    latticeFkppNoiseVar eps (fun _ => 1) i = 0 := by
  simp only [latticeFkppNoiseVar]
  ring

theorem latticeFkppNoiseAmp_const_zero (eps : ℝ) (i : ℤ) :
    latticeFkppNoiseAmp eps (fun _ => 0) i = 0 := by
  rw [latticeFkppNoiseAmp, latticeFkppNoiseVar_const_zero, Real.sqrt_zero]

theorem latticeFkppNoiseAmp_const_one (eps : ℝ) (i : ℤ) :
    latticeFkppNoiseAmp eps (fun _ => 1) i = 0 := by
  rw [latticeFkppNoiseAmp, latticeFkppNoiseVar_const_one, Real.sqrt_zero]

theorem latticeFkppNoiseVar_eq_zero_iff {eps : ℝ} {u : ℤ → ℝ} {i : ℤ}
    (heps : eps ≠ 0) :
    latticeFkppNoiseVar eps u i = 0 ↔ u i = 0 ∨ u i = 1 := by
  simp only [latticeFkppNoiseVar, mul_eq_zero, heps, false_or, sub_eq_zero,
    eq_comm (a := (1 : ℝ))]

theorem latticeFkppNoiseVar_nonneg {eps : ℝ} {u : ℤ → ℝ} {i : ℤ}
    (heps : 0 ≤ eps) (hu0 : 0 ≤ u i) (hu1 : u i ≤ 1) :
    0 ≤ latticeFkppNoiseVar eps u i :=
  mul_nonneg (mul_nonneg heps hu0) (sub_nonneg.mpr hu1)

theorem latticeFkppNoiseVar_le_quarter {eps : ℝ} (heps : 0 ≤ eps)
    (u : ℤ → ℝ) (i : ℤ) :
    latticeFkppNoiseVar eps u i ≤ eps / 4 := by
  have hdiff : eps / 4 - latticeFkppNoiseVar eps u i = eps * (u i - 1 / 2) ^ 2 := by
    unfold latticeFkppNoiseVar
    ring
  have hsq : 0 ≤ eps * (u i - 1 / 2) ^ 2 := mul_nonneg heps (sq_nonneg _)
  linarith

theorem latticeFkppDrift_nonneg_at_zero {D s : ℝ} {u : ℤ → ℝ} {i : ℤ}
    (hD : 0 ≤ D) (hu : ∀ j, 0 ≤ u j) (hui : u i = 0) :
    0 ≤ latticeFkppDrift D s u i := by
  have hval : latticeFkppDrift D s u i = D * (u (i + 1) + u (i - 1)) := by
    unfold latticeFkppDrift discreteLaplacian
    rw [hui]
    ring
  rw [hval]
  exact mul_nonneg hD (add_nonneg (hu (i + 1)) (hu (i - 1)))

theorem latticeFkppDrift_nonpos_at_one {D s : ℝ} {u : ℤ → ℝ} {i : ℤ}
    (hD : 0 ≤ D) (hu : ∀ j, u j ≤ 1) (hui : u i = 1) :
    latticeFkppDrift D s u i ≤ 0 := by
  have hval : latticeFkppDrift D s u i = D * ((u (i + 1) - 1) + (u (i - 1) - 1)) := by
    unfold latticeFkppDrift discreteLaplacian
    rw [hui]
    ring
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos hD
    (add_nonpos (sub_nonpos.mpr (hu (i + 1))) (sub_nonpos.mpr (hu (i - 1))))

def latticeFkppEulerStep (D s dt : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i + dt * latticeFkppDrift D s u i

theorem latticeFkppEulerStep_mem_Icc {D s dt : ℝ} {u : ℤ → ℝ} {i : ℤ}
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hdt : 0 ≤ dt) (hcfl : dt * (2 * D + s) ≤ 1)
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) :
    latticeFkppEulerStep D s dt u i ∈ Set.Icc (0 : ℝ) 1 := by
  have hui0 : 0 ≤ u i := (hu i).1
  have hui1 : u i ≤ 1 := (hu i).2
  have hup0 : 0 ≤ u (i + 1) := (hu (i + 1)).1
  have hup1 : u (i + 1) ≤ 1 := (hu (i + 1)).2
  have hum0 : 0 ≤ u (i - 1) := (hu (i - 1)).1
  have hum1 : u (i - 1) ≤ 1 := (hu (i - 1)).2
  have hdtD : 0 ≤ dt * D := mul_nonneg hdt hD
  have hdts : 0 ≤ dt * s := mul_nonneg hdt hs
  constructor
  · have hdecomp :
        latticeFkppEulerStep D s dt u i =
          dt * D * u (i + 1) + dt * D * u (i - 1) +
            u i * (1 - 2 * dt * D + dt * s * (1 - u i)) := by
      unfold latticeFkppEulerStep latticeFkppDrift discreteLaplacian
      ring
    have hcoeff : 0 ≤ 1 - 2 * dt * D + dt * s * (1 - u i) := by
      have h1 : 0 ≤ dt * s * (1 - u i) := mul_nonneg hdts (sub_nonneg.mpr hui1)
      linarith
    rw [hdecomp]
    exact add_nonneg (add_nonneg (mul_nonneg hdtD hup0) (mul_nonneg hdtD hum0))
      (mul_nonneg hui0 hcoeff)
  · have hdecomp :
        1 - latticeFkppEulerStep D s dt u i =
          dt * D * (1 - u (i + 1)) + dt * D * (1 - u (i - 1)) +
            (1 - u i) * (1 - 2 * dt * D - dt * s * u i) := by
      unfold latticeFkppEulerStep latticeFkppDrift discreteLaplacian
      ring
    have hcoeff : 0 ≤ 1 - 2 * dt * D - dt * s * u i := by
      have h1 : dt * s * u i ≤ dt * s := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hui1 hdts
      linarith
    have hnonneg : 0 ≤ 1 - latticeFkppEulerStep D s dt u i := by
      rw [hdecomp]
      exact add_nonneg
        (add_nonneg (mul_nonneg hdtD (sub_nonneg.mpr hup1))
          (mul_nonneg hdtD (sub_nonneg.mpr hum1)))
        (mul_nonneg (sub_nonneg.mpr hui1) hcoeff)
    linarith

theorem latticeFkppEulerStep_mono {D s dt : ℝ} {u v : ℤ → ℝ} {i : ℤ}
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hdt : 0 ≤ dt) (hcfl : dt * (2 * D + s) ≤ 1)
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (huv : ∀ j, u j ≤ v j) :
    latticeFkppEulerStep D s dt u i ≤ latticeFkppEulerStep D s dt v i := by
  have hdtD : 0 ≤ dt * D := mul_nonneg hdt hD
  have hdts : 0 ≤ dt * s := mul_nonneg hdt hs
  have hdiff :
      latticeFkppEulerStep D s dt v i - latticeFkppEulerStep D s dt u i =
        dt * D * (v (i + 1) - u (i + 1)) + dt * D * (v (i - 1) - u (i - 1)) +
          (v i - u i) * (1 - 2 * dt * D + dt * s * (1 - u i - v i)) := by
    unfold latticeFkppEulerStep latticeFkppDrift discreteLaplacian
    ring
  have hbound : -1 ≤ 1 - u i - v i := by
    linarith [(hu i).2, (hv i).2]
  have hcoeff : 0 ≤ 1 - 2 * dt * D + dt * s * (1 - u i - v i) := by
    have h1 : -(dt * s) ≤ dt * s * (1 - u i - v i) := by
      simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hbound hdts
    linarith
  have hnonneg :
      0 ≤ latticeFkppEulerStep D s dt v i - latticeFkppEulerStep D s dt u i := by
    rw [hdiff]
    exact add_nonneg
      (add_nonneg (mul_nonneg hdtD (sub_nonneg.mpr (huv (i + 1))))
        (mul_nonneg hdtD (sub_nonneg.mpr (huv (i - 1)))))
      (mul_nonneg (sub_nonneg.mpr (huv i)) hcoeff)
  linarith

theorem sum_discreteLaplacian_Icc (u : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, discreteLaplacian u i =
      (u (b + 1) - u b) - (u a - u (a - 1)) := by
  induction b, hab using Int.leInduction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, discreteLaplacian]
    ring
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc a k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    unfold discreteLaplacian
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    ring

end DispersionAndLatticeSpde

section BranchingCoalescingDuality

noncomputable def fkppGenerator (s γ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  s * u * (1 - u) * deriv f u + (γ / 2) * u * (1 - u) * deriv (deriv f) u

def dualityTestFn (u : ℝ) (n : ℕ) : ℝ := (1 - u) ^ n

noncomputable def branchingCoalescingGenerator (s γ : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  s * (n : ℝ) * (g (n + 1) - g n) +
    (γ / 2) * (n : ℝ) * ((n : ℝ) - 1) * (g (n - 1) - g n)

private lemma hasDerivAt_one_sub_pow (n : ℕ) (v : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ n) (-(n : ℝ) * (1 - v) ^ (n - 1)) v := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
    simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
  have h2 := h1.pow n
  convert h2 using 1
  ring

private lemma deriv_one_sub_pow (n : ℕ) :
    deriv (fun x : ℝ => (1 - x) ^ n) = fun v => -(n : ℝ) * (1 - v) ^ (n - 1) := by
  ext v
  exact (hasDerivAt_one_sub_pow n v).deriv

private lemma deriv_deriv_one_sub_pow (n : ℕ) (v : ℝ) :
    deriv (deriv (fun x : ℝ => (1 - x) ^ n)) v =
      (n : ℝ) * ((n : ℝ) - 1) * (1 - v) ^ (n - 2) := by
  rw [deriv_one_sub_pow]
  have h := ((hasDerivAt_one_sub_pow (n - 1) v).const_mul (-(n : ℝ))).deriv
  rw [h]
  rcases n with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one]
    ring

theorem fkpp_branching_coalescing_generator_duality (s γ u : ℝ) (n : ℕ) :
    fkppGenerator s γ (fun v => dualityTestFn v n) u =
      branchingCoalescingGenerator s γ (dualityTestFn u) n := by
  unfold fkppGenerator branchingCoalescingGenerator dualityTestFn
  rw [deriv_deriv_one_sub_pow, deriv_one_sub_pow]
  rcases n with _ | _ | k
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero,
      Nat.reduceAdd, pow_one]
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.reduceSubDiff]
    ring

def spatialDualityFn {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) : ℝ :=
  ∏ x : Fin M, (1 - u x) ^ (n x)

noncomputable def spatialFkppGenerator {M : ℕ} (D s γ : ℝ) (m : Fin M → Fin M → ℝ)
    (F : (Fin M → ℝ) → ℝ) (u : Fin M → ℝ) : ℝ :=
  ∑ x : Fin M,
    ((D * (∑ y : Fin M, m x y * (u y - u x)) + s * u x * (1 - u x)) *
      deriv (fun v => F (Function.update u x v)) (u x) +
      (γ / 2) * u x * (1 - u x) *
        deriv (deriv (fun v => F (Function.update u x v))) (u x))

def addOne {M : ℕ} (n : Fin M → ℕ) (x : Fin M) : Fin M → ℕ :=
  Function.update n x (n x + 1)

def subOne {M : ℕ} (n : Fin M → ℕ) (x : Fin M) : Fin M → ℕ :=
  Function.update n x (n x - 1)

def jumpParticle {M : ℕ} (n : Fin M → ℕ) (x y : Fin M) : Fin M → ℕ :=
  if x = y then n else Function.update (Function.update n x (n x - 1)) y (n y + 1)

noncomputable def spatialBranchingCoalescingGenerator {M : ℕ} (D s γ : ℝ)
    (m : Fin M → Fin M → ℝ) (G : (Fin M → ℕ) → ℝ) (n : Fin M → ℕ) : ℝ :=
  ∑ x : Fin M,
    (D * (∑ y : Fin M, m x y * (n x : ℝ) * (G (jumpParticle n x y) - G n)) +
      s * (n x : ℝ) * (G (addOne n x) - G n) +
      (γ / 2) * (n x : ℝ) * ((n x : ℝ) - 1) * (G (subOne n x) - G n))

private lemma spatialDualityFn_update_u {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) (x : Fin M)
    (v : ℝ) :
    spatialDualityFn (Function.update u x v) n =
      (1 - v) ^ (n x) * ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
  unfold spatialDualityFn
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]

private lemma spatialDualityFn_update_n {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) (x : Fin M)
    (k : ℕ) :
    spatialDualityFn u (Function.update n x k) =
      (1 - u x) ^ k * ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
  unfold spatialDualityFn
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]

private lemma spatialDualityFn_split_one {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) (x : Fin M) :
    spatialDualityFn u n =
      (1 - u x) ^ (n x) * ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
  simpa [Function.update_eq_self] using spatialDualityFn_update_u u n x (u x)

private lemma spatialDualityFn_jump_diff {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ)
    (x y : Fin M) :
    (n x : ℝ) * (spatialDualityFn u (jumpParticle n x y) - spatialDualityFn u n) =
      (u y - u x) *
        (-(n x : ℝ) * (1 - u x) ^ (n x - 1) *
          ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z)) := by
  by_cases hxy : x = y
  · subst hxy
    simp [jumpParticle]
  · cases hnx : n x with
    | zero => simp
    | succ k =>
      have hy_mem : y ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
      have hPx :
          ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) =
            (1 - u y) ^ (n y) * ∏ z ∈ (Finset.univ.erase x).erase y, (1 - u z) ^ (n z) :=
        (Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem).symm
      have hjump :
          spatialDualityFn u (jumpParticle n x y) =
            (1 - u x) ^ k * (1 - u y) ^ (n y + 1) *
              ∏ z ∈ (Finset.univ.erase x).erase y, (1 - u z) ^ (n z) := by
        unfold spatialDualityFn jumpParticle
        rw [ite_eq_right_iff.mpr (fun h => (hxy h).elim)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem]
        rw [Function.update_of_ne hxy, Function.update_self, hnx, Nat.add_sub_cancel,
          Function.update_self, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun z hz => ?_
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        rw [Function.update_of_ne hzy, Function.update_of_ne hzx]
      rw [spatialDualityFn_split_one u n x, hjump, hPx, hnx]
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

private lemma deriv_spatialDualityFn {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) (x : Fin M) :
    deriv (fun v => spatialDualityFn (Function.update u x v) n) =
      fun v =>
        -(n x : ℝ) * (1 - v) ^ (n x - 1) *
          ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
  have hfun :
      (fun v => spatialDualityFn (Function.update u x v) n) =
        fun v => (1 - v) ^ (n x) * ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
    ext v
    exact spatialDualityFn_update_u u n x v
  rw [hfun]
  ext v
  exact ((hasDerivAt_one_sub_pow (n x) v).mul_const _).deriv

private lemma deriv_deriv_spatialDualityFn {M : ℕ} (u : Fin M → ℝ) (n : Fin M → ℕ) (x : Fin M) :
    deriv (deriv (fun v => spatialDualityFn (Function.update u x v) n)) (u x) =
      (n x : ℝ) * ((n x : ℝ) - 1) * (1 - u x) ^ (n x - 2) *
        ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z) := by
  rw [deriv_spatialDualityFn]
  have h :
      HasDerivAt
        (fun v =>
          -(n x : ℝ) * (1 - v) ^ (n x - 1) *
            ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z))
        (-(n x : ℝ) * (-((n x - 1 : ℕ) : ℝ) * (1 - u x) ^ (n x - 1 - 1)) *
          ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z))
        (u x) :=
    ((hasDerivAt_one_sub_pow (n x - 1) (u x)).const_mul (-(n x : ℝ))).mul_const _
  rw [h.deriv]
  rcases hnx : n x with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one]
    ring

theorem spatial_fkpp_branching_coalescing_generator_duality {M : ℕ} (D s γ : ℝ)
    (m : Fin M → Fin M → ℝ) (u : Fin M → ℝ) (n : Fin M → ℕ) :
    spatialFkppGenerator D s γ m (fun v => spatialDualityFn v n) u =
      spatialBranchingCoalescingGenerator D s γ m (spatialDualityFn u) n := by
  unfold spatialFkppGenerator spatialBranchingCoalescingGenerator
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [deriv_deriv_spatialDualityFn, deriv_spatialDualityFn]
  have hdiff :
      D * (∑ y : Fin M, m x y * (u y - u x)) *
          (-(n x : ℝ) * (1 - u x) ^ (n x - 1) *
            ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z)) =
        D * ∑ y : Fin M,
          m x y * (n x : ℝ) *
            (spatialDualityFn u (jumpParticle n x y) - spatialDualityFn u n) := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc (m x y), mul_assoc (m x y), spatialDualityFn_jump_diff]
  have hsel :
      s * u x * (1 - u x) *
          (-(n x : ℝ) * (1 - u x) ^ (n x - 1) *
            ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z)) =
        s * (n x : ℝ) * (spatialDualityFn u (addOne n x) - spatialDualityFn u n) := by
    rw [addOne, spatialDualityFn_update_n, spatialDualityFn_split_one u n x]
    cases hnx : n x with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hcoal :
      (γ / 2) * u x * (1 - u x) *
          ((n x : ℝ) * ((n x : ℝ) - 1) * (1 - u x) ^ (n x - 2) *
            ∏ z ∈ Finset.univ.erase x, (1 - u z) ^ (n z)) =
        (γ / 2) * (n x : ℝ) * ((n x : ℝ) - 1) *
          (spatialDualityFn u (subOne n x) - spatialDualityFn u n) := by
    rw [subOne, spatialDualityFn_update_n, spatialDualityFn_split_one u n x]
    rcases hnx : n x with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, pow_succ]
      ring
  rw [add_mul, hdiff, hsel, hcoal]

noncomputable def fkppSurvivalProb (s γ u : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * s / γ) * u)) / (1 - Real.exp (-(2 * s / γ)))

noncomputable def dualStationaryProb (θ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (θ ^ n / (Nat.factorial n : ℝ)) / (Real.exp θ - 1)

theorem fkppSurvivalProb_zero (s γ : ℝ) : fkppSurvivalProb s γ 0 = 0 := by
  simp [fkppSurvivalProb]

theorem fkppSurvivalProb_one {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    fkppSurvivalProb s γ 1 = 1 := by
  unfold fkppSurvivalProb
  rw [mul_one]
  have hθ : 0 < 2 * s / γ := by positivity
  have hlt : Real.exp (-(2 * s / γ)) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ)
  exact div_self (sub_ne_zero.mpr (ne_of_gt hlt))

theorem fkppSurvivalProb_mem_Icc {s γ u : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : fkppSurvivalProb s γ u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fkppSurvivalProb
  have hθ : 0 < 2 * s / γ := by positivity
  have hden : 0 < 1 - Real.exp (-(2 * s / γ)) :=
    sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ))
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-(2 * s / γ) * u) := by
    have hle : -(2 * s / γ) * u ≤ 0 := by nlinarith
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hle)
  have hnum_le : 1 - Real.exp (-(2 * s / γ) * u) ≤ 1 - Real.exp (-(2 * s / γ)) := by
    have hle : -(2 * s / γ) ≤ -(2 * s / γ) * u := by nlinarith
    linarith [Real.exp_le_exp.mpr hle]
  exact ⟨div_nonneg hnum_nonneg hden.le, (div_le_one hden).mpr hnum_le⟩

theorem fkppSurvivalProb_harmonic {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (u : ℝ) :
    fkppGenerator s γ (fkppSurvivalProb s γ) u = 0 := by
  unfold fkppGenerator
  set θ : ℝ := 2 * s / γ
  set c : ℝ := 1 - Real.exp (-θ)
  have hd1 :
      ∀ v, HasDerivAt (fkppSurvivalProb s γ) (θ * Real.exp (-θ * v) / c) v := by
    intro v
    have hlin : HasDerivAt (fun x : ℝ => -θ * x) (-θ) v := by
      simpa using (hasDerivAt_id v).const_mul (-θ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-θ * x)) (Real.exp (-θ * v) * (-θ)) v :=
      hlin.exp
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-θ * x)) (θ * Real.exp (-θ * v)) v := by
      convert (hasDerivAt_const v (1 : ℝ)).fun_sub hexp using 1
      ring
    exact hsub.div_const c
  have hderiv1 : deriv (fkppSurvivalProb s γ) = fun v => θ * Real.exp (-θ * v) / c := by
    ext v
    exact (hd1 v).deriv
  have hd2 :
      HasDerivAt (fun v => θ * Real.exp (-θ * v) / c) (-(θ ^ 2) * Real.exp (-θ * u) / c) u := by
    have hlin : HasDerivAt (fun x : ℝ => -θ * x) (-θ) u := by
      simpa using (hasDerivAt_id u).const_mul (-θ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-θ * x)) (Real.exp (-θ * u) * (-θ)) u :=
      hlin.exp
    convert (hexp.const_mul θ).div_const c using 1
    ring
  rw [hderiv1, hd2.deriv]
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hθ_def : θ = 2 * s / γ := rfl
  have hkey : s * θ + (γ / 2) * -(θ ^ 2) = 0 := by
    rw [hθ_def]
    field_simp [hγ_ne]
    ring
  have _ := hs
  calc
    s * u * (1 - u) * (θ * Real.exp (-θ * u) / c) +
        γ / 2 * u * (1 - u) * (-(θ ^ 2) * Real.exp (-θ * u) / c)
      = u * (1 - u) * (Real.exp (-θ * u) / c) * (s * θ + (γ / 2) * -(θ ^ 2)) := by ring
    _ = 0 := by rw [hkey, mul_zero]

theorem dualStationaryProb_detailed_balance {s γ : ℝ} (hγ : 0 < γ) (n : ℕ) (hn : 1 ≤ n) :
    dualStationaryProb (2 * s / γ) n * (s * (n : ℝ)) =
      dualStationaryProb (2 * s / γ) (n + 1) *
        ((γ / 2) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
  unfold dualStationaryProb
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [ite_eq_right_iff.mpr (fun h => (hn0 h).elim),
    ite_eq_right_iff.mpr (fun h => (Nat.succ_ne_zero n h).elim)]
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsucc_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcore :
      (2 * s / γ) ^ n / (Nat.factorial n : ℝ) * (s * (n : ℝ)) =
        (2 * s / γ) ^ n * (2 * s / γ) / (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) *
          ((γ / 2) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
    simp only [Nat.cast_add, Nat.cast_one]
    have hsucc_ne' : (n : ℝ) + 1 ≠ 0 := by exact_mod_cast hsucc_ne
    field_simp [hγ_ne, hfac_ne, hsucc_ne']
    ring
  calc
    (2 * s / γ) ^ n / (Nat.factorial n : ℝ) / (Real.exp (2 * s / γ) - 1) * (s * (n : ℝ))
      = ((2 * s / γ) ^ n / (Nat.factorial n : ℝ) * (s * (n : ℝ))) /
          (Real.exp (2 * s / γ) - 1) := by ring
    _ = ((2 * s / γ) ^ n * (2 * s / γ) / (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) *
          ((γ / 2) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) /
          (Real.exp (2 * s / γ) - 1) := by rw [hcore]
    _ = (2 * s / γ) ^ n * (2 * s / γ) / (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) /
          (Real.exp (2 * s / γ) - 1) *
          ((γ / 2) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by ring

private lemma hasSum_zero_trunc_exp (x : ℝ) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else x ^ n / (Nat.factorial n : ℝ))
      (Real.exp x - 1) := by
  have hexp : HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hzero : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hsub := hexp.sub hzero
  refine hsub.congr_fun fun n => ?_
  cases n with
  | zero => simp
  | succ k => simp

theorem dualStationaryProb_hasSum_one {θ : ℝ} (hθ : 0 < θ) :
    HasSum (dualStationaryProb θ) 1 := by
  have hne : Real.exp θ - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by simpa using Real.exp_lt_exp.mpr hθ))
  have h := (hasSum_zero_trunc_exp θ).div_const (Real.exp θ - 1)
  rw [div_self hne] at h
  refine h.congr_fun fun n => ?_
  unfold dualStationaryProb
  split_ifs <;> simp

theorem fkpp_extinction_duality_hasSum {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (u : ℝ) :
    HasSum (fun n => dualStationaryProb (2 * s / γ) n * dualityTestFn u n)
      (1 - fkppSurvivalProb s γ u) := by
  set θ : ℝ := 2 * s / γ
  have hθ : 0 < θ := by positivity
  have hsum := (hasSum_zero_trunc_exp (θ * (1 - u))).div_const (Real.exp θ - 1)
  have hval :
      (Real.exp (θ * (1 - u)) - 1) / (Real.exp θ - 1) = 1 - fkppSurvivalProb s γ u := by
    change (Real.exp (θ * (1 - u)) - 1) / (Real.exp θ - 1) =
      1 - (1 - Real.exp (-θ * u)) / (1 - Real.exp (-θ))
    have hden1 : Real.exp θ - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by simpa using Real.exp_lt_exp.mpr hθ))
    have hden2 : 1 - Real.exp (-θ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ)))
    have hexp_mul1 : Real.exp (θ * (1 - u)) * Real.exp (-θ) = Real.exp (-(θ * u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_mul2 : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_mul3 : Real.exp θ * Real.exp (-(θ * u)) = Real.exp (θ * (1 - u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [eq_sub_iff_add_eq]
    field_simp [hden1, hden2]
    nlinarith [hexp_mul1, hexp_mul2, hexp_mul3]
  rw [hval] at hsum
  refine hsum.congr_fun fun n => ?_
  unfold dualStationaryProb dualityTestFn
  split_ifs with hn
  · simp
  · rw [mul_pow]
    ring

theorem fkpp_survival_eq_one_sub_dual_tsum {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (u : ℝ) :
    fkppSurvivalProb s γ u =
      1 - ∑' n, dualStationaryProb (2 * s / γ) n * dualityTestFn u n := by
  have h := (fkpp_extinction_duality_hasSum hs hγ u).tsum_eq
  linarith

theorem fkpp_survival_strictMono_theta {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    StrictMonoOn (fun θ => (1 - Real.exp (-θ * u)) / (1 - Real.exp (-θ))) (Set.Ioi 0) := by
  set g : ℝ → ℝ := fun θ => (1 - Real.exp (-θ * u)) / (1 - Real.exp (-θ))
  have hderiv :
      ∀ θ ∈ Set.Ioi (0 : ℝ),
        HasDerivAt g
          ((u * Real.exp (-θ * u) * (1 - Real.exp (-θ)) -
              (1 - Real.exp (-θ * u)) * Real.exp (-θ)) /
            (1 - Real.exp (-θ)) ^ 2)
          θ := by
    intro θ hθ
    have hθ_pos : 0 < θ := hθ
    have hden_ne : 1 - Real.exp (-θ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ_pos)))
    have hlin1 : HasDerivAt (fun x : ℝ => -x * u) (-u) θ := by
      have h := (hasDerivAt_id θ).neg.mul_const u
      simpa using h
    have hnum : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x * u)) (u * Real.exp (-θ * u)) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).fun_sub hlin1.exp using 1
      ring
    have hlin2 : HasDerivAt (fun x : ℝ => -x) (-1) θ := (hasDerivAt_id θ).neg
    have hden : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-θ)) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).fun_sub hlin2.exp using 1
      ring
    exact hnum.div hden hden_ne
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun θ hθ => (hderiv θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioi] at hθ
    have hθ_pos : 0 < θ := hθ
    rw [(hderiv θ hθ).deriv]
    have hden_pos : 0 < (1 - Real.exp (-θ)) ^ 2 := by
      have hlt : Real.exp (-θ) < 1 := by
        simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ_pos)
      exact sq_pos_of_pos (sub_pos.mpr hlt)
    refine div_pos ?_ hden_pos
    have hconv : Real.exp (θ * u) < (1 - u) * Real.exp 0 + u * Real.exp θ := by
      have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
        (ne_of_lt hθ_pos) (sub_pos.mpr hu1) hu0 (sub_add_cancel 1 u)
      simpa [smul_eq_mul, mul_comm] using h
    rw [Real.exp_zero, mul_one] at hconv
    have hscale : 0 < Real.exp θ * Real.exp (θ * u) := by positivity
    have hmul :
        (u * Real.exp (-θ * u) * (1 - Real.exp (-θ)) -
            (1 - Real.exp (-θ * u)) * Real.exp (-θ)) *
          (Real.exp θ * Real.exp (θ * u)) =
        u * (Real.exp θ - 1) - (Real.exp (θ * u) - 1) := by
      have h1 : Real.exp (-θ * u) * Real.exp (θ * u) = 1 := by
        rw [← Real.exp_add]
        have : -θ * u + θ * u = 0 := by ring
        rw [this, Real.exp_zero]
      have h2 : Real.exp (-θ) * Real.exp θ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        (u * Real.exp (-θ * u) * (1 - Real.exp (-θ)) -
            (1 - Real.exp (-θ * u)) * Real.exp (-θ)) *
          (Real.exp θ * Real.exp (θ * u))
          = u * (Real.exp (-θ * u) * Real.exp (θ * u)) *
              (Real.exp θ - Real.exp (-θ) * Real.exp θ) -
            (Real.exp (θ * u) - Real.exp (-θ * u) * Real.exp (θ * u)) *
              (Real.exp (-θ) * Real.exp θ) := by ring
        _ = u * (Real.exp θ - 1) - (Real.exp (θ * u) - 1) := by
          rw [h1, h2]
          ring
    have hpos : 0 < u * (Real.exp θ - 1) - (Real.exp (θ * u) - 1) := by linarith
    nlinarith

theorem fkpp_survival_mono_in_s {γ u s1 s2 : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) (hu1 : u < 1)
    (hs1 : 0 < s1) (hlt : s1 < s2) :
    fkppSurvivalProb s1 γ u < fkppSurvivalProb s2 γ u := by
  have hs2 : 0 < s2 := lt_trans hs1 hlt
  have h1 : 0 < 2 * s1 / γ := by positivity
  have h2 : 0 < 2 * s2 / γ := by positivity
  have hθ : 2 * s1 / γ < 2 * s2 / γ :=
    div_lt_div_of_pos_right (by linarith) hγ
  exact fkpp_survival_strictMono_theta hu0 hu1 h1 h2 hθ

theorem fkpp_survival_anti_in_noise {s u γ1 γ2 : ℝ} (hs : 0 < s) (hu0 : 0 < u) (hu1 : u < 1)
    (hγ1 : 0 < γ1) (hlt : γ1 < γ2) :
    fkppSurvivalProb s γ2 u < fkppSurvivalProb s γ1 u := by
  have hγ2 : 0 < γ2 := lt_trans hγ1 hlt
  have h1 : 0 < 2 * s / γ2 := by positivity
  have h2 : 0 < 2 * s / γ1 := by positivity
  have hθ : 2 * s / γ2 < 2 * s / γ1 :=
    div_lt_div_of_pos_left (mul_pos two_pos hs) hγ1 hlt
  exact fkpp_survival_strictMono_theta hu0 hu1 h1 h2 hθ

theorem fkpp_survival_gt_neutral {s γ u : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hu0 : 0 < u) (hu1 : u < 1) : u < fkppSurvivalProb s γ u := by
  unfold fkppSurvivalProb
  set θ : ℝ := 2 * s / γ
  have hθ : 0 < θ := by positivity
  have hden : 0 < 1 - Real.exp (-θ) :=
    sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hθ))
  rw [lt_div_iff₀ hden]
  have hconv : Real.exp (-θ * u) < (1 - u) * Real.exp 0 + u * Real.exp (-θ) := by
    have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-θ))
      (ne_of_gt (neg_lt_zero.mpr hθ)) (sub_pos.mpr hu1) hu0 (sub_add_cancel 1 u)
    have harg : (1 - u) • (0 : ℝ) + u • (-θ) = -θ * u := by
      simp [smul_eq_mul]
      ring
    rw [harg] at h
    simpa [smul_eq_mul] using h
  rw [Real.exp_zero, mul_one] at hconv
  linarith

theorem fkpp_survival_tendsto_one_as_noise_zero {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    Tendsto (fun γ => fkppSurvivalProb s γ u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hinv : Tendsto (fun γ : ℝ => γ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hexp_den :
      Tendsto (fun γ : ℝ => Real.exp (-(2 * s / γ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun γ : ℝ => (2 * s) * γ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop (by positivity) hinv
    have h2 : Tendsto (fun γ : ℝ => -((2 * s) * γ⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 := Real.tendsto_exp_atBot.comp h2
    refine h3.congr fun γ => ?_
    simp [div_eq_mul_inv]
  have hexp_num :
      Tendsto (fun γ : ℝ => Real.exp (-(2 * s / γ) * u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun γ : ℝ => (2 * s * u) * γ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop (by positivity) hinv
    have h2 : Tendsto (fun γ : ℝ => -((2 * s * u) * γ⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 := Real.tendsto_exp_atBot.comp h2
    refine h3.congr fun γ => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have hnum :
      Tendsto (fun γ : ℝ => 1 - Real.exp (-(2 * s / γ) * u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp_num
  have hden :
      Tendsto (fun γ : ℝ => 1 - Real.exp (-(2 * s / γ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp_den
  have hquot :
      Tendsto (fun γ : ℝ => (1 - Real.exp (-(2 * s / γ) * u)) / (1 - Real.exp (-(2 * s / γ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) / (1 - 0))) :=
    (hnum.div hden (by norm_num)).congr fun _ => rfl
  simpa [fkppSurvivalProb] using hquot

end BranchingCoalescingDuality

section MmqNoiseSlowedWaveSpeed

noncomputable def mmqWaveSpeed (D s eps : ℝ) : ℝ :=
  2 * Real.sqrt (D * s) - Real.pi ^ 2 * Real.sqrt (D * s) / (Real.log (1 / eps)) ^ 2

noncomputable def mmqSlowdownDeficit (D s eps : ℝ) : ℝ :=
  fkppMinSpeed D s - mmqWaveSpeed D s eps

theorem mmqSlowdownDeficit_eq (D s eps : ℝ) :
    mmqSlowdownDeficit D s eps =
      Real.pi ^ 2 * Real.sqrt (D * s) / (Real.log (1 / eps)) ^ 2 := by
  unfold mmqSlowdownDeficit fkppMinSpeed mmqWaveSpeed
  ring

theorem mmqWaveSpeed_eq_brunetDerridaSpeed (D s eps : ℝ) :
    mmqWaveSpeed D s eps =
      Rhone.Dynamics.FitnessWave.brunetDerridaSpeed (fkppMinSpeed D s) (1 / eps) := by
  unfold mmqWaveSpeed Rhone.Dynamics.FitnessWave.brunetDerridaSpeed fkppMinSpeed
  ring

theorem mmqWaveSpeed_mmq2011_conversion {ε : ℝ} (hε : 0 < ε) :
    mmqWaveSpeed (1 / 2) 1 (ε ^ 2) =
      Real.sqrt 2 - Real.pi ^ 2 / (4 * Real.sqrt 2 * (Real.log (1 / ε)) ^ 2) := by
  have _ := hε
  unfold mmqWaveSpeed
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
  have hsqrt_half : Real.sqrt ((1 / 2 : ℝ) * 1) = 1 / Real.sqrt 2 := by
    rw [mul_one, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h2_sqrt : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2_ne]
    linarith
  have hlog : Real.log (1 / ε ^ 2) = 2 * Real.log (1 / ε) := by
    have hpow : (1 : ℝ) / ε ^ 2 = (1 / ε) ^ 2 := by ring
    rw [hpow, Real.log_pow]
    norm_num
  rw [hsqrt_half, h2_sqrt, hlog]
  by_cases hL : Real.log (1 / ε) = 0
  · rw [hL]
    simp
  · field_simp [hsqrt2_ne, hL]
    ring

theorem mmqWaveSpeed_lt_fkppMinSpeed {D s eps : ℝ}
    (hD : 0 < D) (hs : 0 < s) (he0 : 0 < eps) (he1 : eps < 1) :
    mmqWaveSpeed D s eps < fkppMinSpeed D s := by
  have hc : 0 < fkppMinSpeed D s := fkppMinSpeed_pos hD hs
  have hN : 1 < 1 / eps := (one_lt_div he0).mpr he1
  rw [mmqWaveSpeed_eq_brunetDerridaSpeed]
  exact Rhone.Dynamics.FitnessWave.brunetDerridaSpeed_lt_c0 hc hN

theorem mmqWaveSpeed_pos_of_log_sq_gt {D s eps : ℝ}
    (hD : 0 < D) (hs : 0 < s) (he0 : 0 < eps) (he1 : eps < 1)
    (hlog : Real.pi ^ 2 / 2 < (Real.log (1 / eps)) ^ 2) :
    0 < mmqWaveSpeed D s eps := by
  have hc : 0 < fkppMinSpeed D s := fkppMinSpeed_pos hD hs
  have hN : 1 < 1 / eps := (one_lt_div he0).mpr he1
  rw [mmqWaveSpeed_eq_brunetDerridaSpeed]
  exact Rhone.Dynamics.FitnessWave.brunetDerridaSpeed_pos hc hN hlog

theorem mmqWaveSpeed_pos {D s eps : ℝ}
    (hD : 0 < D) (hs : 0 < s) (he0 : 0 < eps) (he_small : eps < Real.exp (-Real.pi)) :
    0 < mmqWaveSpeed D s eps := by
  have hexp_lt : Real.exp (-Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have he1 : eps < 1 := lt_trans he_small hexp_lt
  have hlog_eps : Real.log eps < -Real.pi := by
    have h := Real.log_lt_log he0 he_small
    rwa [Real.log_exp] at h
  have hlog_inv : Real.pi < Real.log (1 / eps) := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog_sq : Real.pi ^ 2 / 2 < (Real.log (1 / eps)) ^ 2 := by
    nlinarith [Real.pi_pos]
  exact mmqWaveSpeed_pos_of_log_sq_gt hD hs he0 he1 hlog_sq

theorem mmqWaveSpeed_strictAnti_eps {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    StrictAntiOn (mmqWaveSpeed D s) (Set.Ioo 0 1) := by
  intro e1 he1 e2 he2 hlt
  have hc : 0 < fkppMinSpeed D s := fkppMinSpeed_pos hD hs
  have hN1 : 1 < 1 / e1 := (one_lt_div he1.1).mpr he1.2
  have hN2 : 1 < 1 / e2 := (one_lt_div he2.1).mpr he2.2
  have hinv_lt : 1 / e2 < 1 / e1 := one_div_lt_one_div_of_lt he1.1 hlt
  rw [mmqWaveSpeed_eq_brunetDerridaSpeed, mmqWaveSpeed_eq_brunetDerridaSpeed]
  exact Rhone.Dynamics.FitnessWave.brunetDerridaSpeed_strictMono hc hN2 hN1 hinv_lt

theorem mmqWaveSpeed_scaled_deficit {D s eps : ℝ} (he0 : 0 < eps) (he1 : eps < 1) :
    (Real.log (1 / eps)) ^ 2 * (fkppMinSpeed D s - mmqWaveSpeed D s eps) =
      Real.pi ^ 2 * Real.sqrt (D * s) := by
  have hlog : Real.log (1 / eps) ≠ 0 :=
    (Real.log_pos ((one_lt_div he0).mpr he1)).ne'
  rw [← mmqSlowdownDeficit, mmqSlowdownDeficit_eq]
  field_simp [hlog]

theorem mmqWaveSpeed_tendsto_fkppMinSpeed (D s : ℝ) :
    Tendsto (mmqWaveSpeed D s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (fkppMinSpeed D s)) := by
  have hfun :
      mmqWaveSpeed D s =
        fun eps => Rhone.Dynamics.FitnessWave.brunetDerridaSpeed (fkppMinSpeed D s) (1 / eps) := by
    funext eps
    exact mmqWaveSpeed_eq_brunetDerridaSpeed D s eps
  rw [hfun]
  have hinv : Tendsto (fun eps : ℝ => 1 / eps) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact (Rhone.Dynamics.FitnessWave.brunetDerridaSpeed_tendsto_c0 (fkppMinSpeed D s)).comp hinv

theorem mmq_slowdown_slower_than_power_law {D s α : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hα : 0 < α) :
    Tendsto
      (fun eps : ℝ => eps ^ α / (fkppMinSpeed D s - mmqWaveSpeed D s eps))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : 0 < fkppMinSpeed D s := fkppMinSpeed_pos hD hs
  have hinv : Tendsto (fun eps : ℝ => 1 / eps) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hcomp :=
    (Rhone.Dynamics.FitnessWave.brunetDerrida_slower_than_power_law hc hα).comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have he0 : 0 < eps := heps
  change (1 / eps) ^ (-α) /
      (fkppMinSpeed D s -
        Rhone.Dynamics.FitnessWave.brunetDerridaSpeed (fkppMinSpeed D s) (1 / eps)) =
    eps ^ α / (fkppMinSpeed D s - mmqWaveSpeed D s eps)
  rw [← mmqWaveSpeed_eq_brunetDerridaSpeed]
  have hrpow : (1 / eps) ^ (-α) = eps ^ α := by
    rw [one_div, Real.inv_rpow he0.le, Real.rpow_neg he0.le, inv_inv]
  rw [hrpow]

theorem mmq_slowdown_eventually_gt_power_law {D s α C : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hα : 0 < α) (hC : 0 < C) :
    ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
      C * eps ^ α < fkppMinSpeed D s - mmqWaveSpeed D s eps := by
  have hratio :
      ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
        eps ^ α / (fkppMinSpeed D s - mmqWaveSpeed D s eps) < C⁻¹ :=
    (mmq_slowdown_slower_than_power_law hD hs hα).eventually
      (Iio_mem_nhds (inv_pos.mpr hC))
  have hlt1 : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), eps < (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hratio, self_mem_nhdsWithin, hlt1] with eps hlt he0 he1
  have hdef : 0 < fkppMinSpeed D s - mmqWaveSpeed D s eps :=
    sub_pos.mpr (mmqWaveSpeed_lt_fkppMinSpeed hD hs he0 he1)
  have h1 : eps ^ α < C⁻¹ * (fkppMinSpeed D s - mmqWaveSpeed D s eps) :=
    (div_lt_iff₀ hdef).mp hlt
  have h2 := mul_lt_mul_of_pos_left h1 hC
  rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h2

def piIntervalRat : Rhone.Statistics.EValues.RatInterval :=
  ⟨3141592 / 1000000, 3141593 / 1000000, by norm_num⟩

theorem piIntervalRat_mem : piIntervalRat.containsReal Real.pi := by
  constructor
  · have h : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    norm_num [piIntervalRat]
    linarith
  · have h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    norm_num [piIntervalRat]
    linarith

def logTwoIntervalRat (n : ℕ) : Rhone.Statistics.EValues.RatInterval :=
  (Rhone.Statistics.EValues.RatInterval.point 2).logEnclose n (by norm_num [Rhone.Statistics.EValues.RatInterval.point])

theorem logTwoIntervalRat_mem (n : ℕ) :
    (logTwoIntervalRat n).containsReal (Real.log 2) := by
  unfold logTwoIntervalRat
  exact Rhone.Statistics.EValues.RatInterval.logEnclose_mem n (by norm_num [Rhone.Statistics.EValues.RatInterval.point])
    (by simpa using Rhone.Statistics.EValues.RatInterval.point_mem 2)

def evalLogPowTwoRat (n k : ℕ) : Rhone.Statistics.EValues.RatInterval :=
  (logTwoIntervalRat n).scale (k : ℚ)

theorem evalLogPowTwoRat_mem (n k : ℕ) :
    (evalLogPowTwoRat n k).containsReal (Real.log (1 / ((1 / 2 : ℝ) ^ k))) := by
  have hlog : Real.log (1 / ((1 / 2 : ℝ) ^ k)) = (((k : ℚ) : ℝ) * Real.log 2) := by
    have hpow : (1 : ℝ) / ((1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ k := by
      rw [one_div_pow, one_div_div, div_one]
    rw [hpow, Real.log_pow]
    norm_num
  rw [hlog]
  exact Rhone.Statistics.EValues.RatInterval.scale_mem (k : ℚ) (logTwoIntervalRat_mem n)

def evalMmqDeficitPowTwoRat (logTerms sqrtIters k : ℕ) (D s : ℚ)
    (hpos : 0 < (evalLogPowTwoRat logTerms k).sq.lo) : Rhone.Statistics.EValues.RatInterval :=
  (piIntervalRat.sq.mul
    (Rhone.Statistics.EValues.evalSqrtRat sqrtIters (Rhone.Statistics.EValues.RatInterval.point (D * s)))).divPos
    (evalLogPowTwoRat logTerms k).sq hpos

theorem evalMmqDeficitPowTwoRat_mem (logTerms sqrtIters k : ℕ) {D s : ℚ}
    (hDs : 0 ≤ D * s) (hpos : 0 < (evalLogPowTwoRat logTerms k).sq.lo) :
    (evalMmqDeficitPowTwoRat logTerms sqrtIters k D s hpos).containsReal
      (mmqSlowdownDeficit (D : ℝ) (s : ℝ) ((1 / 2 : ℝ) ^ k)) := by
  rw [mmqSlowdownDeficit_eq]
  have hpi2 : piIntervalRat.sq.containsReal (Real.pi ^ 2) :=
    Rhone.Statistics.EValues.RatInterval.sq_mem piIntervalRat_mem
  have hsqrt :
      (Rhone.Statistics.EValues.evalSqrtRat sqrtIters (Rhone.Statistics.EValues.RatInterval.point (D * s))).containsReal
        (Real.sqrt ((D : ℝ) * (s : ℝ))) := by
    refine Rhone.Statistics.EValues.evalSqrtRat_mem sqrtIters ?_ ?_
    · exact_mod_cast hDs
    · simpa [Rat.cast_mul] using Rhone.Statistics.EValues.RatInterval.point_mem (D * s)
  have hlog2 :
      (evalLogPowTwoRat logTerms k).sq.containsReal
        ((Real.log (1 / ((1 / 2 : ℝ) ^ k))) ^ 2) :=
    Rhone.Statistics.EValues.RatInterval.sq_mem (evalLogPowTwoRat_mem logTerms k)
  exact Rhone.Statistics.EValues.RatInterval.divPos_mem hpos
    (Rhone.Statistics.EValues.RatInterval.mul_mem hpi2 hsqrt) hlog2

def evalMmqSpeedPowTwoRat (logTerms sqrtIters k : ℕ) (D s : ℚ)
    (hpos : 0 < (evalLogPowTwoRat logTerms k).sq.lo) : Rhone.Statistics.EValues.RatInterval :=
  ((Rhone.Statistics.EValues.evalSqrtRat sqrtIters (Rhone.Statistics.EValues.RatInterval.point (D * s))).scale 2).sub
    (evalMmqDeficitPowTwoRat logTerms sqrtIters k D s hpos)

theorem evalMmqSpeedPowTwoRat_mem (logTerms sqrtIters k : ℕ) {D s : ℚ}
    (hDs : 0 ≤ D * s) (hpos : 0 < (evalLogPowTwoRat logTerms k).sq.lo) :
    (evalMmqSpeedPowTwoRat logTerms sqrtIters k D s hpos).containsReal
      (mmqWaveSpeed (D : ℝ) (s : ℝ) ((1 / 2 : ℝ) ^ k)) := by
  have heq :
      mmqWaveSpeed (D : ℝ) (s : ℝ) ((1 / 2 : ℝ) ^ k) =
        ((2 : ℚ) : ℝ) * Real.sqrt ((D : ℝ) * (s : ℝ)) -
          mmqSlowdownDeficit (D : ℝ) (s : ℝ) ((1 / 2 : ℝ) ^ k) := by
    unfold mmqSlowdownDeficit fkppMinSpeed
    norm_num
  rw [heq]
  have hsqrt :
      (Rhone.Statistics.EValues.evalSqrtRat sqrtIters (Rhone.Statistics.EValues.RatInterval.point (D * s))).containsReal
        (Real.sqrt ((D : ℝ) * (s : ℝ))) := by
    refine Rhone.Statistics.EValues.evalSqrtRat_mem sqrtIters ?_ ?_
    · exact_mod_cast hDs
    · simpa [Rat.cast_mul] using Rhone.Statistics.EValues.RatInterval.point_mem (D * s)
  exact Rhone.Statistics.EValues.RatInterval.sub_mem
    (Rhone.Statistics.EValues.RatInterval.scale_mem 2 hsqrt)
    (evalMmqDeficitPowTwoRat_mem logTerms sqrtIters k hDs hpos)

theorem mmqWitnessLogPos : 0 < (evalLogPowTwoRat 4 10).sq.lo := by
  decide +kernel

theorem witness_mmq_deficit_ball_bounds :
    (1 / 5 : ℚ) < (evalMmqDeficitPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).lo ∧
      (evalMmqDeficitPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).hi < (21 / 100 : ℚ) := by
  decide +kernel

theorem witness_mmq_speed_ball_bounds :
    (179 / 100 : ℚ) < (evalMmqSpeedPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).lo ∧
      (evalMmqSpeedPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).hi < (9 / 5 : ℚ) := by
  decide +kernel

theorem witness_mmq_deficit_exceeds_200_eps :
    (200 * (1 / 2 : ℚ) ^ 10) <
      (evalMmqDeficitPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).lo := by
  decide +kernel

theorem mmq_unit_pow10_real_bounds :
    (1 / 5 : ℝ) < mmqSlowdownDeficit 1 1 ((1 / 2 : ℝ) ^ 10) ∧
      mmqSlowdownDeficit 1 1 ((1 / 2 : ℝ) ^ 10) < 21 / 100 ∧
      (179 / 100 : ℝ) < mmqWaveSpeed 1 1 ((1 / 2 : ℝ) ^ 10) ∧
      mmqWaveSpeed 1 1 ((1 / 2 : ℝ) ^ 10) < 9 / 5 := by
  have hdef :=
    evalMmqDeficitPowTwoRat_mem 4 10 10 (D := 1) (s := 1) (by norm_num) mmqWitnessLogPos
  have hspd :=
    evalMmqSpeedPowTwoRat_mem 4 10 10 (D := 1) (s := 1) (by norm_num) mmqWitnessLogPos
  have hdefB := witness_mmq_deficit_ball_bounds
  have hspdB := witness_mmq_speed_ball_bounds
  have hdefLo : (1 / 5 : ℝ) <
      ((evalMmqDeficitPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).lo : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hdefB.1
  have hdefHi : ((evalMmqDeficitPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).hi : ℝ) <
      (21 / 100 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hdefB.2
  have hspdLo : (179 / 100 : ℝ) <
      ((evalMmqSpeedPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).lo : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hspdB.1
  have hspdHi : ((evalMmqSpeedPowTwoRat 4 10 10 1 1 mmqWitnessLogPos).hi : ℝ) <
      (9 / 5 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hspdB.2
  simpa using (⟨lt_of_lt_of_le hdefLo hdef.1, lt_of_le_of_lt hdef.2 hdefHi,
    lt_of_lt_of_le hspdLo hspd.1, lt_of_le_of_lt hspd.2 hspdHi⟩ :
      (1 / 5 : ℝ) < mmqSlowdownDeficit ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((1 / 2 : ℝ) ^ 10) ∧
        mmqSlowdownDeficit ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((1 / 2 : ℝ) ^ 10) < 21 / 100 ∧
        (179 / 100 : ℝ) < mmqWaveSpeed ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((1 / 2 : ℝ) ^ 10) ∧
        mmqWaveSpeed ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((1 / 2 : ℝ) ^ 10) < 9 / 5)

end MmqNoiseSlowedWaveSpeed

end Rhone.Statistics.StochasticFisherKpp
