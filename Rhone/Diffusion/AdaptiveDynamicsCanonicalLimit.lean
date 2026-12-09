/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.ChainPathLimitDrift
public import Rhone.Diffusion.Polynomial.PureDriftMartingaleProblem
public import Rhone.Diffusion.GeneratorLimit
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Canonical equation of adaptive dynamics as a small-step trait-substitution path limit

Constructs both the Section 3 ecological trait-substitution Markov chain (invasion survival
`max(f(s', s), 0) / b(s)`) and the Moran trait-substitution chain (exact Moran single-mutant
fixation probability `ρ_N(1 + f(s', s))`) on `[0, 1]`, proves whole-path weak convergence in
`C(ℝ≥0, ℝ)` to the unique deterministic solution of Dieckmann & Law's (1996) canonical equation
`s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`, and formalizes the exact finite-step non-exactness
witnesses (Moran ratio `1/(1 + κ h)`, ecological quadratic ratio `1 + c h/(2 κ)`, and pure-jump
second-derivative gap `h³ λ² s₀² ≠ 0`).

Source: dieckmann_law1996, secs. 3.1–3.2, pp. 587–591; sec. 4.2, eq. (4.12), p. 594;
sec. 5.1; sec. 7, pt. 3, p. 609. -/

@[expose] public section

namespace Rhone.Diffusion.AdaptiveDynamics

open MarkovChain MeasureTheory Polynomial Filter Topology Set Probability Finset
open scoped NNReal BoundedContinuousFunction

/-- Regular ecological trait-substitution data on `[0, 1]`, where `supply s` encodes the product
`μ(s) * σ(s)^2 * n̄(s)` (mutation probability times step-variance profile times resident
equilibrium density), `fit s' s` is invasion fitness `f(s', s)`, and `grad s` is `∂₁f(s, s)`. -/
structure CanonicalData where
  supply : ℝ → ℝ
  fit : ℝ → ℝ → ℝ
  grad : ℝ → ℝ
  C : ℝ
  K : ℝ≥0
  hC : 0 ≤ C
  hsupply_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ supply s
  hsupply_cont : Continuous supply
  hgrad_cont : Continuous grad
  hLip : LipschitzOnWith K (fun s => (1 / 2 : ℝ) * supply s * grad s) (Icc (0 : ℝ) 1)
  htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2
  hleft : 0 ≤ grad 0
  hright : grad 1 ≤ 0

/-- Canonical equation drift field `b(s) = (1/2) * supply(s) * grad(s)` clamped to `[0, 1]`. -/
noncomputable def canonicalDrift (D : CanonicalData) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * D.supply (clampUnit s) * D.grad (clampUnit s)

theorem canonicalDrift_continuous (D : CanonicalData) : Continuous (canonicalDrift D) :=
  (continuous_const.mul (D.hsupply_cont.comp continuous_clampUnit)).mul
    (D.hgrad_cont.comp continuous_clampUnit)

theorem canonicalDrift_eq_on (D : CanonicalData) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    canonicalDrift D s = (1 / 2 : ℝ) * D.supply s * D.grad s := by
  simp [canonicalDrift, clampUnit_of_mem hs]

theorem canonicalDrift_lipschitzOn (D : CanonicalData) :
    LipschitzOnWith D.K (canonicalDrift D) (Icc (0 : ℝ) 1) := by
  intro x hx y hy
  rw [canonicalDrift_eq_on D hx, canonicalDrift_eq_on D hy]
  exact D.hLip hx hy

/-- Trait lattice `k / (m + 1)` on `[0, 1]` with step size `h_m = 1 / (m + 1)`. -/
noncomputable def grid (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  (k.val : ℝ) / ((m + 1 : ℕ) : ℝ)

theorem grid_mem_Icc (m : ℕ) (k : Fin (m + 2)) : grid m k ∈ Icc (0 : ℝ) 1 := by
  unfold grid
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hle : (k.val : ℝ) ≤ (m + 1 : ℕ) := by
    exact_mod_cast (show k.val ≤ m + 1 by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hle⟩

def stepUp {m : ℕ} (k : Fin (m + 2)) : Fin (m + 2) :=
  if h : k.val < m + 1 then ⟨k.val + 1, by omega⟩ else k

def stepDown {m : ℕ} (k : Fin (m + 2)) : Fin (m + 2) :=
  if h : 0 < k.val then ⟨k.val - 1, by omega⟩ else k

theorem grid_stepUp_sub {m : ℕ} {k : Fin (m + 2)} (hk : k.val < m + 1) :
    grid m (stepUp k) - grid m k = 1 / ((m + 1 : ℕ) : ℝ) := by
  unfold grid stepUp
  rw [dite_eq_left hk]
  dsimp only
  push_cast
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem grid_stepDown_sub {m : ℕ} {k : Fin (m + 2)} (hk : 0 < k.val) :
    grid m (stepDown k) - grid m k = -(1 / ((m + 1 : ℕ) : ℝ)) := by
  unfold grid stepDown
  rw [dite_eq_left hk]
  dsimp only
  rw [Nat.cast_sub hk, Nat.cast_one]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Nearest-neighbor transition row on `Fin (m + 2)` with right/left jump probabilities `pR, pL`. -/
def nnRow {m : ℕ} (pR pL : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) : ℝ :=
  (if j = i then 1 - pR i - pL i else 0) +
  (if j = stepUp i then pR i else 0) +
  (if j = stepDown i then pL i else 0)

def nnChain {m : ℕ} (pR pL : Fin (m + 2) → ℝ)
    (hpR : ∀ i, 0 ≤ pR i) (hpL : ∀ i, 0 ≤ pL i) (hsum : ∀ i, pR i + pL i ≤ 1) :
    FinChain (Fin (m + 2)) where
  P := nnRow pR pL
  nonneg i j := by
    unfold nnRow
    have hstay : 0 ≤ 1 - pR i - pL i := by linarith [hsum i]
    exact add_nonneg (add_nonneg (ite_nonneg hstay le_rfl) (ite_nonneg (hpR i) le_rfl))
      (ite_nonneg (hpL i) le_rfl)
  row_sum i := by
    simp only [nnRow, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    ring

theorem nnChain_expect {m : ℕ} (pR pL : Fin (m + 2) → ℝ)
    (hpR : ∀ i, 0 ≤ pR i) (hpL : ∀ i, 0 ≤ pL i) (hsum : ∀ i, pR i + pL i ≤ 1)
    (f : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    (nnChain pR pL hpR hpL hsum).expect f i - f i =
      pR i * (f (stepUp i) - f i) + pL i * (f (stepDown i) - f i) := by
  simp only [FinChain.expect_apply, nnChain, nnRow, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem nnChain_expect_grid_sub {m : ℕ} (pR pL : Fin (m + 2) → ℝ)
    (hpR : ∀ i, 0 ≤ pR i) (hpL : ∀ i, 0 ≤ pL i) (hsum : ∀ i, pR i + pL i ≤ 1)
    (hR0 : pR (Fin.last (m + 1)) = 0) (hL0 : pL 0 = 0) (i : Fin (m + 2)) :
    (nnChain pR pL hpR hpL hsum).expect (grid m) i - grid m i =
      (1 / ((m + 1 : ℕ) : ℝ)) * (pR i - pL i) := by
  rw [nnChain_expect]
  have hR : pR i * (grid m (stepUp i) - grid m i) = pR i * (1 / ((m + 1 : ℕ) : ℝ)) := by
    by_cases hi : i.val < m + 1
    · rw [grid_stepUp_sub hi]
    · have hl : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
      rw [hl, hR0, zero_mul, zero_mul]
  have hL : pL i * (grid m (stepDown i) - grid m i) = pL i * (-(1 / ((m + 1 : ℕ) : ℝ))) := by
    by_cases hi : 0 < i.val
    · rw [grid_stepDown_sub hi]
    · have hl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hl, hL0, zero_mul, zero_mul]
  rw [hR, hL]
  ring

theorem nnChain_expect_pow_le {m : ℕ} (pR pL : Fin (m + 2) → ℝ)
    (hpR : ∀ i, 0 ≤ pR i) (hpL : ∀ i, 0 ≤ pL i) (hsum : ∀ i, pR i + pL i ≤ 1)
    (i : Fin (m + 2)) (d : ℕ) (hd : 1 ≤ d) :
    (nnChain pR pL hpR hpL hsum).expect (fun j => (grid m j - grid m i) ^ (2 * d)) i ≤
      (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by
  have h0 := nnChain_expect pR pL hpR hpL hsum
    (fun j => (grid m j - grid m i) ^ (2 * d)) i
  have hself : (grid m i - grid m i) ^ (2 * d) = 0 := by
    rw [sub_self, zero_pow (by omega)]
  rw [hself, sub_zero, sub_zero, sub_zero] at h0
  rw [h0]
  have hU : (grid m (stepUp i) - grid m i) ^ (2 * d) ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by
    by_cases hi : i.val < m + 1
    · rw [grid_stepUp_sub hi]
    · simp only [stepUp, dite_eq_right hi, sub_self, zero_pow (by omega : 2 * d ≠ 0)]
      positivity
  have hD : (grid m (stepDown i) - grid m i) ^ (2 * d) ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by
    by_cases hi : 0 < i.val
    · rw [grid_stepDown_sub hi, Even.neg_pow (even_two_mul d)]
    · simp only [stepDown, dite_eq_right hi, sub_self, zero_pow (by omega : 2 * d ≠ 0)]
      positivity
  calc
    _ ≤ pR i * (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) + pL i * (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hU (hpR i)) (mul_le_mul_of_nonneg_left hD (hpL i))
    _ = (pR i + pL i) * (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by ring
    _ ≤ 1 * (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 * d) :=
      mul_le_mul_of_nonneg_right (hsum i) (by positivity)
    _ = _ := one_mul _

/-- Generic polynomial generator limit for nearest-neighbor chains on `grid m` under uniform
drift convergence `L₀ * (pR - pL) → b₀`. -/
theorem nnChain_generatorLimit
    (pR pL : ∀ m, Fin (m + 2) → ℝ)
    (hpR : ∀ m i, 0 ≤ pR m i) (hpL : ∀ m i, 0 ≤ pL m i) (hsum : ∀ m i, pR m i + pL m i ≤ 1)
    (hR0 : ∀ m, pR m (Fin.last (m + 1)) = 0) (hL0 : ∀ m, pL m 0 = 0)
    (L₀ : ℝ) (hL₀ : 0 < L₀) (b₀ : ℝ → ℝ) (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hdrift : ∀ᶠ m in atTop, ∀ i : Fin (m + 2),
      |L₀ * (pR m i - pL m i) - b₀ (grid m i)| ≤ err m) :
    GeneratorLimit
      (fun m => nnChain (pR m) (pL m) (hpR m) (hpL m) (hsum m))
      (fun m => L₀ * ((m + 1 : ℕ) : ℝ)) grid
      (fun f z => b₀ z * deriv f z) polynomialFunctions := by
  classical
  refine GeneratorLimit.of_bound fun f hf => ?_
  obtain ⟨p, rfl⟩ := hf
  have hc : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Icc (0 : ℝ) 1, |(hasseDeriv k p).eval z| ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hasseDeriv k p).continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨M, fun z hz => by simpa only [Real.norm_eq_abs] using hM z hz⟩
  choose M hM using hc
  let K : ℝ := ∑ k ∈ Finset.range p.natDegree, |M (2 + k)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hrem (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      |p.eval y - p.eval x - p.derivative.eval x * (y - x)| ≤ K * (y - x) ^ 2 := by
    have hexp : p.eval y = ∑ k ∈ Finset.range (p.natDegree + 2),
        (hasseDeriv k p).eval x * (y - x) ^ k := by
      conv_lhs => rw [show y = (y - x) + x by ring]
      rw [← taylor_eval, eval_eq_sum_range' (n := p.natDegree + 2)
        (by rw [natDegree_taylor]; omega)]
      simp only [taylor_coeff]
    have hexp' : p.eval y - p.eval x - p.derivative.eval x * (y - x) =
        ∑ k ∈ Finset.range p.natDegree,
          (hasseDeriv (2 + k) p).eval x * (y - x) ^ (2 + k) := by
      rw [Nat.add_comm p.natDegree 2, Finset.sum_range_add] at hexp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        hasseDeriv_zero', hasseDeriv_one', pow_zero, pow_one, mul_one, zero_add] at hexp
      linarith
    rw [hexp']
    have hxy : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    calc
      _ ≤ ∑ k ∈ Finset.range p.natDegree, |(hasseDeriv (2 + k) p).eval x * (y - x) ^ (2 + k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, |M (2 + k)| * (y - x) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_pow, ← sq_abs]
        exact mul_le_mul ((hM (2 + k) x hx).trans (le_abs_self _))
          (pow_le_pow_of_le_one (abs_nonneg _) hxy (by omega)) (by positivity) (abs_nonneg _)
      _ = K * (y - x) ^ 2 := by rw [← Finset.sum_mul]
  have hder (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : |p.derivative.eval z| ≤ |M 1| := by
    simpa only [hasseDeriv_one'] using (hM 1 z hz).trans (le_abs_self _)
  refine ⟨fun m => L₀ * K / ((m + 1 : ℕ) : ℝ) + |M 1| * err m, ?_, ?_⟩
  · have h1 : Tendsto (fun m : ℕ => L₀ * K / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (L₀ * K)).comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero, add_zero] using h1.add (herr.const_mul |M 1|)
  · filter_upwards [hdrift] with m hm i
    let C := nnChain (pR m) (pL m) (hpR m) (hpL m) (hsum m)
    let z := grid m i
    let τ : ℝ := L₀ * ((m + 1 : ℕ) : ℝ)
    have hτpos : 0 < τ := mul_pos hL₀ (by positivity)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfirst : τ * (C.expect (grid m) i - z) = L₀ * (pR m i - pL m i) := by
      rw [nnChain_expect_grid_sub _ _ _ _ _ (hR0 m) (hL0 m) i]
      dsimp [τ]
      field_simp
    have hRbound :
        |C.expect (fun j => p.eval (grid m j)) i - p.eval z -
          p.derivative.eval z * (C.expect (grid m) i - z)| ≤ K / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      let R : Fin (m + 2) → ℝ := fun j =>
        p.eval (grid m j) - p.eval z - p.derivative.eval z * (grid m j - z)
      have he : C.expect (fun j => p.eval (grid m j)) i - p.eval z -
          p.derivative.eval z * (C.expect (grid m) i - z) = ∑ j, C.P i j * R j := by
        simp only [FinChain.expect_apply, R, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ j, C.P i j * p.eval z = p.eval z := by
          rw [← Finset.sum_mul, C.row_sum, one_mul]
        have h2 : ∑ j, C.P i j * (p.derivative.eval z * grid m j) =
            p.derivative.eval z * ∑ j, C.P i j * grid m j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ j, C.P i j * (p.derivative.eval z * z) = p.derivative.eval z * z := by
          rw [← Finset.sum_mul, C.row_sum, one_mul]
        rw [h1, h2, h3]
      rw [he]
      calc
        _ ≤ ∑ j, |C.P i j * R j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, C.P i j * (K * (grid m j - z) ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (C.nonneg i j)]
          exact mul_le_mul_of_nonneg_left
            (hrem z _ (grid_mem_Icc m i) (grid_mem_Icc m j)) (C.nonneg i j)
        _ = K * C.expect (fun j => (grid m j - z) ^ 2) i := by
          rw [FinChain.expect_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ K * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          have hsq := nnChain_expect_pow_le (pR m) (pL m) (hpR m) (hpL m) (hsum m) i 1 le_rfl
          simpa using mul_le_mul_of_nonneg_left hsq hK
        _ = K / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    change |τ * (C.expect (fun j => p.eval (grid m j)) i - p.eval z) -
      b₀ z * deriv (fun y => p.eval y) z| ≤ _
    rw [Polynomial.deriv]
    have hsplit :
        τ * (C.expect (fun j => p.eval (grid m j)) i - p.eval z) - b₀ z * p.derivative.eval z =
          τ * (C.expect (fun j => p.eval (grid m j)) i - p.eval z -
            p.derivative.eval z * (C.expect (grid m) i - z)) +
          p.derivative.eval z * (L₀ * (pR m i - pL m i) - b₀ z) := by
      rw [← hfirst]
      ring
    rw [hsplit]
    calc
      _ ≤ |τ * (C.expect (fun j => p.eval (grid m j)) i - p.eval z -
            p.derivative.eval z * (C.expect (grid m) i - z))| +
          |p.derivative.eval z * (L₀ * (pR m i - pL m i) - b₀ z)| := abs_add_le _ _
      _ = τ * |C.expect (fun j => p.eval (grid m j)) i - p.eval z -
            p.derivative.eval z * (C.expect (grid m) i - z)| +
          |p.derivative.eval z| * |L₀ * (pR m i - pL m i) - b₀ z| := by
        rw [abs_mul τ, abs_mul (p.derivative.eval z), abs_of_pos hτpos]
      _ ≤ τ * (K / ((m + 1 : ℕ) : ℝ) ^ 2) + |M 1| * err m :=
        add_le_add (mul_le_mul_of_nonneg_left hRbound hτpos.le)
          (mul_le_mul (hder z (grid_mem_Icc m i)) (hm i) (abs_nonneg _) (abs_nonneg _))
      _ = L₀ * K / ((m + 1 : ℕ) : ℝ) + |M 1| * err m := by
        dsimp [τ]
        field_simp

/-- Whole-path weak convergence of any nearest-neighbor trait chain on `grid m` whose rescaled
drift converges uniformly to a Lipschitz continuous field `b₀`. -/
theorem nnChain_pathLaw_tendsto_ode
    (pR pL : ∀ m, Fin (m + 2) → ℝ)
    (hpR : ∀ m i, 0 ≤ pR m i) (hpL : ∀ m i, 0 ≤ pL m i) (hsum : ∀ m i, pR m i + pL m i ≤ 1)
    (hR0 : ∀ m, pR m (Fin.last (m + 1)) = 0) (hL0 : ∀ m, pL m 0 = 0)
    (L₀ : ℝ) (hL₀ : 0 < L₀) {b₀ : ℝ → ℝ} (hb₀ : Continuous b₀)
    {K : ℝ≥0} (hLip : LipschitzOnWith K b₀ (Icc (0 : ℝ) 1))
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hdrift : ∀ᶠ m in atTop, ∀ i : Fin (m + 2),
      |L₀ * (pR m i - pL m i) - b₀ (grid m i)| ≤ err m)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal)) → η = γ) ∧
      Tendsto (fun m => chainPathLaw (nnChain (pR m) (pL m) (hpR m) (hpL m) (hsum m))
          (grid m) (L₀ * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  let C := fun m => nnChain (pR m) (pL m) (hpR m) (hpL m) (hsum m)
  let τ : ℕ → ℝ := fun m => L₀ * ((m + 1 : ℕ) : ℝ)
  have hτ : Tendsto τ atTop atTop :=
    Tendsto.const_mul_atTop hL₀ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let e : ℕ → ℝ := fun m => L₀ / ((m + 1 : ℕ) : ℝ) ^ 3
  have he : Tendsto e atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.div_atTop hpow
  have hβ : ∀ᶠ m in atTop, ∀ z, |(C m).expect (grid m) z - grid m z| ≤ L₀ / τ m := by
    filter_upwards with m z
    rw [nnChain_expect_grid_sub _ _ _ _ _ (hR0 m) (hL0 m) z, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ))]
    have hdiff : |pR m z - pL m z| ≤ 1 := abs_le.mpr
      ⟨by linarith [hpR m z, hsum m z], by linarith [hpL m z, hsum m z]⟩
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = L₀ / τ m := by dsimp [τ]; field_simp
  have hv : ∀ᶠ m in atTop, ∀ z,
      (C m).expect (fun j => (grid m j - grid m z) ^ 2) z ≤ L₀ / τ m := by
    filter_upwards with m z
    have hsq := nnChain_expect_pow_le (pR m) (pL m) (hpR m) (hpL m) (hsum m) z 1 le_rfl
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le hpos hle
    have h2 : 1 / ((m + 1 : ℕ) : ℝ) = L₀ / τ m := by
      dsimp [τ]
      field_simp [hpos.ne', hL₀.ne']
    exact (by simpa using hsq : _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2).trans (h1.trans_eq h2)
  have hq : ∀ᶠ m in atTop, ∀ z,
      (C m).expect (fun j => (grid m j - grid m z) ^ 4) z ≤ e m / τ m := by
    filter_upwards with m z
    have h4 := nnChain_expect_pow_le (pR m) (pL m) (hpR m) (hpL m) (hsum m) z 2 (by decide)
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : (1 / ((m + 1 : ℕ) : ℝ)) ^ 4 = e m / τ m := by
      dsimp [e, τ]
      field_simp [hpos, hL₀.ne']
    simpa only [show 2 * 2 = 4 by rfl, heq] using h4
  have hA := nnChain_generatorLimit pR pL hpR hpL hsum hR0 hL0 L₀ hL₀ b₀ err herr hdrift
  have hD : ∀ f ∈ polynomialFunctions, Continuous f ∧ Continuous (fun z => b₀ z * deriv f z) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    convert hb₀.mul p.derivative.continuous using 1
    funext z
    rw [Polynomial.deriv]
    rfl
  obtain ⟨P, hP⟩ := exists_isMartingaleSolution_of_chains_of_drift C grid τ i₀ grid_mem_Icc
    hτ L₀ e hβ hv hq he hA hD hi₀
  have := hP.isProbabilityMeasure
  obtain ⟨γ, hγ, hγmem⟩ := ((hP.ae_integral_eq_of_pure_drift hb₀).and hP.mem).exists
  have hder (η : C(ℝ≥0, ℝ))
      (hη : ∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal))
      (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => η v.toNNReal) (b₀ (η u.toNNReal)) (Ici u) u := by
    have hc : Continuous fun v : ℝ => b₀ (η v.toNNReal) :=
      hb₀.comp (η.continuous.comp continuous_real_toNNReal)
    have ht := (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0 : ℝ) u)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add s₀
    refine ht.hasDerivWithinAt.congr_of_mem (fun v hv => ?_) le_rfl
    have hv0 : 0 ≤ v := hu.trans hv
    simpa only [Real.coe_toNNReal _ hv0] using hη v.toNNReal
  have huniq (η : C(ℝ≥0, ℝ))
      (hηmem : ∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1)
      (hη : ∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal)) : η = γ := by
    ext t
    have hη0 : η 0 = s₀ := by simpa using hη 0
    have hγ0 : γ 0 = s₀ := by simpa using hγ 0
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
    filter_upwards [hP.ae_integral_eq_of_pure_drift hb₀, hP.mem] with η hη hm
    exact huniq η hm hη
  have hdirac : P = Measure.dirac γ := by
    calc
      P = P.map (fun η => η) := Measure.map_id'.symm
      _ = P.map (fun _ => γ) := Measure.map_congr hPae
      _ = Measure.dirac γ := by simp
  refine ⟨γ, hγmem, hγ, huniq, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  have ht := tendsto_integral_of_chains_of_drift C grid τ i₀ grid_mem_Icc hτ L₀ e
    hβ hv hq he hA hD hi₀ hP
    (fun Q hQ => IsMartingaleSolution.unique_of_pure_drift hb₀ K hLip hQ hP) F
  change Tendsto (fun m => ∫ η, F η ∂(chainPathLaw (C m) (grid m) (τ m) (i₀ m) :
    Measure C(ℝ≥0, ℝ))) atTop (𝓝 (∫ η, F η ∂Measure.dirac γ))
  simp_rw [integral_chainPathLaw _ _ _ _ F.continuous]
  simpa only [hdirac] using ht

/-- Uniform upper bound on `D.supply` over `[0, 1]`. -/
noncomputable def supplyBound (D : CanonicalData) : ℝ :=
  |(isCompact_Icc.exists_bound_of_continuousOn
    (D.hsupply_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose|

theorem supply_le_supplyBound (D : CanonicalData) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.supply s ≤ supplyBound D := by
  have h := (isCompact_Icc.exists_bound_of_continuousOn
    (D.hsupply_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose_spec s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (D.hsupply_nonneg s hs)] at h
  exact h.trans (le_abs_self _)

theorem supplyBound_nonneg (D : CanonicalData) : 0 ≤ supplyBound D := abs_nonneg _

/-- Uniform upper bound on `|D.grad|` over `[0, 1]`. -/
noncomputable def gradBound (D : CanonicalData) : ℝ :=
  |(isCompact_Icc.exists_bound_of_continuousOn
    (D.hgrad_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose|

theorem abs_grad_le_gradBound (D : CanonicalData) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |D.grad s| ≤ gradBound D := by
  have h := (isCompact_Icc.exists_bound_of_continuousOn
    (D.hgrad_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose_spec s hs
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_abs_self _)

theorem gradBound_nonneg (D : CanonicalData) : 0 ≤ gradBound D := abs_nonneg _

/-- Uniformization rate scale for the ecological trait-substitution chain. -/
noncomputable def ecoRateScale (D : CanonicalData) : ℝ :=
  (supplyBound D + 1) * (gradBound D + D.C + 1) + 1

theorem ecoRateScale_pos (D : CanonicalData) : 0 < ecoRateScale D := by
  unfold ecoRateScale
  have h1 := supplyBound_nonneg D
  have h2 := gradBound_nonneg D
  have h3 := D.hC
  positivity

/-- Rightward jump probability in the Section 3 ecological trait-substitution chain. -/
noncomputable def ecoRight (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if k.val < m + 1 then
    ((1 / 2 : ℝ) * D.supply (grid m k) *
      max (D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0) /
      ((1 / ((m + 1 : ℕ) : ℝ)) * ecoRateScale D)
  else 0

/-- Leftward jump probability in the Section 3 ecological trait-substitution chain. -/
noncomputable def ecoLeft (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if 0 < k.val then
    ((1 / 2 : ℝ) * D.supply (grid m k) *
      max (D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0) /
      ((1 / ((m + 1 : ℕ) : ℝ)) * ecoRateScale D)
  else 0

private theorem fit_abs_le_linear (D : CanonicalData) {s d : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : |d| ≤ 1) :
    |D.fit (s + d) s| ≤ (gradBound D + D.C) * |d| := by
  have ht := D.htaylor s hs d
  have hg := abs_grad_le_gradBound D hs
  have hsq : d ^ 2 ≤ |d| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg d]
  have htri : |D.fit (s + d) s| ≤ |D.grad s * d| + |D.fit (s + d) s - D.grad s * d| := by
    have := abs_add_le (D.grad s * d) (D.fit (s + d) s - D.grad s * d)
    simpa only [add_sub_cancel] using this
  calc
    |D.fit (s + d) s| ≤ |D.grad s| * |d| + D.C * d ^ 2 := by
      rw [abs_mul] at htri
      linarith
    _ ≤ gradBound D * |d| + D.C * |d| :=
      add_le_add (mul_le_mul_of_nonneg_right hg (abs_nonneg d))
        (mul_le_mul_of_nonneg_left hsq D.hC)
    _ = (gradBound D + D.C) * |d| := by ring

theorem ecoRight_nonneg (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) :
    0 ≤ ecoRight D m k := by
  unfold ecoRight
  split_ifs
  · have hs := D.hsupply_nonneg (grid m k) (grid_mem_Icc m k)
    have hL := ecoRateScale_pos D
    have hm : 0 ≤ max (D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0 := le_max_right _ _
    positivity
  · exact le_rfl

theorem ecoLeft_nonneg (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) :
    0 ≤ ecoLeft D m k := by
  unfold ecoLeft
  split_ifs
  · have hs := D.hsupply_nonneg (grid m k) (grid_mem_Icc m k)
    have hL := ecoRateScale_pos D
    have hm : 0 ≤ max (D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0 := le_max_right _ _
    positivity
  · exact le_rfl

theorem eco_sum_le_one (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) :
    ecoRight D m k + ecoLeft D m k ≤ 1 := by
  let h : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 := by
    dsimp [h]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  have hL := ecoRateScale_pos D
  have hbound (d : ℝ) (hd : |d| = h) :
      ((1 / 2 : ℝ) * D.supply (grid m k) * max (D.fit (grid m k + d) (grid m k)) 0) /
        (h * ecoRateScale D) ≤ 1 / 2 := by
    have hfit : max (D.fit (grid m k + d) (grid m k)) 0 ≤ (gradBound D + D.C) * h := by
      apply max_le
      · exact (le_abs_self _).trans ((fit_abs_le_linear D (grid_mem_Icc m k)
          (hd.trans_le hh_le)).trans_eq (by rw [hd]))
      · have h2 := gradBound_nonneg D
        have h3 := D.hC
        positivity
    have hsup := supply_le_supplyBound D (grid_mem_Icc m k)
    have hprod : D.supply (grid m k) * max (D.fit (grid m k + d) (grid m k)) 0 ≤
        h * ecoRateScale D := by
      have h1 : D.supply (grid m k) * max (D.fit (grid m k + d) (grid m k)) 0 ≤
          supplyBound D * ((gradBound D + D.C) * h) :=
        mul_le_mul hsup hfit (le_max_right _ _) (supplyBound_nonneg D)
      have h2 : supplyBound D * (gradBound D + D.C) ≤ ecoRateScale D := by
        unfold ecoRateScale
        nlinarith [supplyBound_nonneg D, gradBound_nonneg D, D.hC]
      nlinarith
    rw [div_le_iff₀ (mul_pos hh_pos hL)]
    nlinarith
  have hR : ecoRight D m k ≤ 1 / 2 := by
    unfold ecoRight
    split_ifs
    · exact hbound h (abs_of_pos hh_pos)
    · norm_num
  have hL' : ecoLeft D m k ≤ 1 / 2 := by
    unfold ecoLeft
    split_ifs
    · simpa only [sub_eq_add_neg] using hbound (-h) (by rw [abs_neg, abs_of_pos hh_pos])
    · norm_num
  linarith

/-- Uniformized Section 3 ecological trait-substitution chain on `[0, 1]`. -/
noncomputable def ecoChain (D : CanonicalData) (m : ℕ) : FinChain (Fin (m + 2)) :=
  nnChain (ecoRight D m) (ecoLeft D m) (ecoRight_nonneg D m) (ecoLeft_nonneg D m)
    (eco_sum_le_one D m)

private theorem eco_drift_error (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) :
    |ecoRateScale D * (ecoRight D m k - ecoLeft D m k) - canonicalDrift D (grid m k)| ≤
      supplyBound D * D.C / ((m + 1 : ℕ) : ℝ) := by
  let h : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  let s : ℝ := grid m k
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : s ∈ Icc (0 : ℝ) 1 := grid_mem_Icc m k
  have hL : ecoRateScale D ≠ 0 := (ecoRateScale_pos D).ne'
  have hsup0 : 0 ≤ D.supply s := D.hsupply_nonneg s hs
  have hsupB : D.supply s ≤ supplyBound D := supply_le_supplyBound D hs
  have hpos := D.htaylor s hs h
  have hneg : |D.fit (s - h) s - D.grad s * (-h)| ≤ D.C * h ^ 2 := by
    simpa only [sub_eq_add_neg, neg_sq] using D.htaylor s hs (-h)
  rw [canonicalDrift_eq_on D hs]
  have hcore (a b : ℝ) (hab : |(a - b) - D.grad s * h| ≤ 2 * D.C * h ^ 2) :
      |((1 / 2 : ℝ) * D.supply s * (a - b)) / h - (1 / 2 : ℝ) * D.supply s * D.grad s| ≤
        supplyBound D * D.C / ((m + 1 : ℕ) : ℝ) := by
    have heq : ((1 / 2 : ℝ) * D.supply s * (a - b)) / h - (1 / 2 : ℝ) * D.supply s * D.grad s =
        ((1 / 2 : ℝ) * D.supply s / h) * ((a - b) - D.grad s * h) := by
      field_simp [hh.ne']
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((1 / 2 : ℝ) * D.supply s / h) * (2 * D.C * h ^ 2) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
      _ = D.supply s * D.C * h := by field_simp [hh.ne']
      _ ≤ supplyBound D * D.C * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsupB D.hC) hh.le
      _ = supplyBound D * D.C / ((m + 1 : ℕ) : ℝ) := by dsimp [h]; ring
  by_cases hlt : k.val < m + 1
  · by_cases hgt : 0 < k.val
    · have hval : ecoRateScale D * (ecoRight D m k - ecoLeft D m k) =
          ((1 / 2 : ℝ) * D.supply s *
            (max (D.fit (s + h) s) 0 - max (D.fit (s - h) s) 0)) / h := by
        unfold ecoRight ecoLeft
        rw [ite_eq_left hlt, ite_eq_left hgt]
        dsimp [h, s]
        field_simp [hh.ne', hL]
      rw [hval]
      apply hcore
      have hp := (abs_max_sub_max_le_abs (D.fit (s + h) s) (D.grad s * h) 0).trans hpos
      have hn := (abs_max_sub_max_le_abs (D.fit (s - h) s) (D.grad s * (-h)) 0).trans hneg
      have hlin : max (D.grad s * h) 0 - max (D.grad s * (-h)) 0 = D.grad s * h := by
        rcases le_total 0 (D.grad s * h) with h0 | h0
        · rw [max_eq_left h0, mul_neg, max_eq_right (neg_nonpos.mpr h0), sub_zero]
        · rw [max_eq_right h0, mul_neg, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
      calc
        _ = |(max (D.fit (s + h) s) 0 - max (D.grad s * h) 0) -
            (max (D.fit (s - h) s) 0 - max (D.grad s * (-h)) 0)| :=
          congrArg abs (by linarith only [hlin])
        _ ≤ |max (D.fit (s + h) s) 0 - max (D.grad s * h) 0| +
            |max (D.fit (s - h) s) 0 - max (D.grad s * (-h)) 0| := abs_sub _ _
        _ ≤ 2 * D.C * h ^ 2 := by linarith only [hp, hn]
    · have hk0 : k.val = 0 := by omega
      have hs0 : s = 0 := by dsimp [s, grid]; simp [hk0]
      have hval : ecoRateScale D * (ecoRight D m k - ecoLeft D m k) =
          ((1 / 2 : ℝ) * D.supply s * (max (D.fit (s + h) s) 0 - 0)) / h := by
        unfold ecoRight ecoLeft
        rw [ite_eq_left hlt, ite_eq_right hgt]
        dsimp [h, s]
        field_simp [hh.ne', hL]
        ring
      rw [hval]
      apply hcore
      have hg0 : 0 ≤ D.grad s * h := by rw [hs0]; exact mul_nonneg D.hleft hh.le
      have hp := (abs_max_sub_max_le_abs (D.fit (s + h) s) (D.grad s * h) 0).trans hpos
      rw [max_eq_left hg0] at hp
      rw [sub_zero]
      have hC0 : 0 ≤ D.C * h ^ 2 := mul_nonneg D.hC (sq_nonneg h)
      linarith
  · have hkm : k.val = m + 1 := by omega
    have hgt : 0 < k.val := by omega
    have hs1 : s = 1 := by
      dsimp [s, grid]
      rw [hkm]
      exact div_self (by positivity)
    have hval : ecoRateScale D * (ecoRight D m k - ecoLeft D m k) =
        ((1 / 2 : ℝ) * D.supply s * (0 - max (D.fit (s - h) s) 0)) / h := by
      unfold ecoRight ecoLeft
      rw [ite_eq_right hlt, ite_eq_left hgt]
      dsimp [h, s]
      field_simp [hh.ne', hL]
      ring
    rw [hval]
    apply hcore
    have hg1 : 0 ≤ D.grad s * (-h) := by
      rw [hs1, mul_neg]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg D.hright hh.le)
    have hn := (abs_max_sub_max_le_abs (D.fit (s - h) s) (D.grad s * (-h)) 0).trans hneg
    rw [max_eq_left hg1] at hn
    have hrew : 0 - max (D.fit (s - h) s) 0 - D.grad s * h =
        -(max (D.fit (s - h) s) 0 - D.grad s * (-h)) := by ring
    rw [hrew, abs_neg]
    have hC0 : 0 ≤ D.C * h ^ 2 := mul_nonneg D.hC (sq_nonneg h)
    linarith

/-- Whole-path weak convergence of the Section 3 ecological trait-substitution chain to the unique
deterministic solution of Dieckmann & Law's (1996) canonical equation of adaptive dynamics.
Source: dieckmann_law1996, secs. 3.1–3.2, eq. (3.6); sec. 4.2, eq. (4.12). -/
theorem ecoChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (ecoChain D m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  refine nnChain_pathLaw_tendsto_ode (ecoRight D) (ecoLeft D)
    (ecoRight_nonneg D) (ecoLeft_nonneg D) (eco_sum_le_one D)
    (fun m => by unfold ecoRight; simp) (fun m => by unfold ecoLeft; simp)
    (ecoRateScale D) (ecoRateScale_pos D) (canonicalDrift_continuous D)
    (canonicalDrift_lipschitzOn D)
    (fun m => supplyBound D * D.C / ((m + 1 : ℕ) : ℝ))
    ((tendsto_const_div_atTop_nhds_zero_nat (supplyBound D * D.C)).comp
      (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun m k => eco_drift_error D m k) i₀ hi₀

/-! ## Moran trait-substitution fixation probability and canonical-equation limit -/

/-- Exact Moran single-mutant fixation probability in a population of size `N` with mutant
relative fitness `r > 0`. -/
noncomputable def moranFixProb (N : ℕ) (r : ℝ) : ℝ :=
  if r = 1 then 1 / (N : ℝ) else (1 - r⁻¹) / (1 - r⁻¹ ^ N)

theorem moranFixProb_nonneg {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    0 ≤ moranFixProb N r := by
  unfold moranFixProb
  split_ifs with h
  · positivity
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hr1 : 1 < r⁻¹ := one_lt_inv₀ hr |>.mpr hlt
      have hpow : 1 < r⁻¹ ^ N := one_lt_pow₀ hr1 (by omega)
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · have hr1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow : r⁻¹ ^ N < 1 := pow_lt_one₀ (inv_nonneg.mpr hr.le) hr1 (by omega)
      exact div_nonneg (by linarith) (by linarith)

/-- Sharp uniform Bernoulli bound comparing the exact Moran single-mutant fixation probability
`ρ_N(1 + Δ)` to the ecological invasion survival `max(Δ, 0)` uniformly for all `Δ > -1` and
`N ≥ 1`. -/
theorem abs_moranFixProb_sub_posPart_le {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd : -1 < d) :
    |moranFixProb N (1 + d) - max d 0| ≤ 1 / (N : ℝ) + d ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < 1 + d := by linarith
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · have hne : 1 + d ≠ 1 := by linarith
    rw [max_eq_right hneg.le, sub_zero, abs_of_nonneg (moranFixProb_nonneg hN hr)]
    unfold moranFixProb
    rw [ite_eq_right hne]
    let u : ℝ := (1 + d)⁻¹ - 1
    have hu : 0 < u := by
      dsimp [u]
      linarith [one_lt_inv₀ hr |>.mpr (show 1 + d < 1 by linarith)]
    have hbern : 1 + (N : ℝ) * u ≤ (1 + u) ^ N := one_add_mul_le_pow (by linarith) N
    have h1u : 1 + u = (1 + d)⁻¹ := by dsimp [u]; ring
    rw [h1u] at hbern
    have hden : (N : ℝ) * u ≤ (1 + d)⁻¹ ^ N - 1 := by linarith
    have heq : (1 - (1 + d)⁻¹) / (1 - (1 + d)⁻¹ ^ N) = u / ((1 + d)⁻¹ ^ N - 1) := by
      dsimp [u]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [heq]
    have hle : u / ((1 + d)⁻¹ ^ N - 1) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hNpos hu) hden) hNpos]
      nlinarith
    linarith [sq_nonneg d]
  · simp only [add_zero, moranFixProb, ite_true, max_self, sub_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    rw [abs_of_nonneg (by positivity)]
  · have hne : 1 + d ≠ 1 := by linarith
    rw [max_eq_left hpos.le]
    unfold moranFixProb
    rw [ite_eq_right hne]
    have hbern : 1 + (N : ℝ) * d ≤ (1 + d) ^ N := one_add_mul_le_pow (by linarith) N
    have hpow_gt : 1 < (1 + d) ^ N := by nlinarith
    have hinv_lt : (1 + d)⁻¹ ^ N < 1 := by
      rw [inv_pow]
      exact (inv_lt_one_of_one_lt₀ hpow_gt)
    have hden_pos : 0 < 1 - (1 + d)⁻¹ ^ N := sub_pos.mpr hinv_lt
    have h1r : 1 - (1 + d)⁻¹ = d / (1 + d) := by field_simp [hr.ne']; ring
    have hsplit : (1 - (1 + d)⁻¹) / (1 - (1 + d)⁻¹ ^ N) - d / (1 + d) =
        (d / (1 + d)) / ((1 + d) ^ N - 1) := by
      rw [h1r, inv_pow]
      have hne1 : (1 + d) ^ N ≠ 0 := (pow_pos hr N).ne'
      have hne2 : (1 + d) ^ N - 1 ≠ 0 := by linarith
      have hne3 : 1 - ((1 + d) ^ N)⁻¹ ≠ 0 := by simpa [inv_pow] using hden_pos.ne'
      field_simp [hr.ne', hne1, hne2, hne3]
      ring
    have hgap1_nn : 0 ≤ (d / (1 + d)) / ((1 + d) ^ N - 1) :=
      div_nonneg (div_nonneg hpos.le hr.le) (by linarith)
    have hgap1_le : (d / (1 + d)) / ((1 + d) ^ N - 1) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      have hd1 : d / (1 + d) ≤ d := (div_le_iff₀ hr).mpr (by nlinarith)
      nlinarith
    have hgap2_nn : 0 ≤ d - d / (1 + d) := by
      have : d - d / (1 + d) = d ^ 2 / (1 + d) := by field_simp [hr.ne']; ring
      rw [this]
      positivity
    have hgap2_le : d - d / (1 + d) ≤ d ^ 2 := by
      have : d - d / (1 + d) = d ^ 2 / (1 + d) := by field_simp [hr.ne']; ring
      rw [this]
      exact (div_le_iff₀ hr).mpr (by nlinarith [sq_nonneg d])
    have hrew : (1 - (1 + d)⁻¹) / (1 - (1 + d)⁻¹ ^ N) - d =
        ((1 - (1 + d)⁻¹) / (1 - (1 + d)⁻¹ ^ N) - d / (1 + d)) - (d - d / (1 + d)) := by ring
    rw [hrew, hsplit]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniformization rate scale for the Moran trait-substitution chain. -/
noncomputable def moranRateScale (D : CanonicalData) : ℝ :=
  (supplyBound D + 1) * (gradBound D + D.C + (gradBound D + D.C) ^ 2 + 2) + 1

theorem moranRateScale_pos (D : CanonicalData) : 0 < moranRateScale D := by
  unfold moranRateScale
  have h1 := supplyBound_nonneg D
  have h2 := gradBound_nonneg D
  have h3 := D.hC
  positivity

noncomputable def moranRight (D : CanonicalData) (N : ℕ → ℕ) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if k.val < m + 1 then
    min (1 / 2 : ℝ)
      (((1 / 2 : ℝ) * D.supply (grid m k) *
        moranFixProb (N m) (max (1 / 2 : ℝ) (1 + D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ))
          (grid m k)))) /
        ((1 / ((m + 1 : ℕ) : ℝ)) * moranRateScale D))
  else 0

noncomputable def moranLeft (D : CanonicalData) (N : ℕ → ℕ) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if 0 < k.val then
    min (1 / 2 : ℝ)
      (((1 / 2 : ℝ) * D.supply (grid m k) *
        moranFixProb (N m) (max (1 / 2 : ℝ) (1 + D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ))
          (grid m k)))) /
        ((1 / ((m + 1 : ℕ) : ℝ)) * moranRateScale D))
  else 0

theorem moranRight_nonneg (D : CanonicalData) (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (m : ℕ) (k : Fin (m + 2)) : 0 ≤ moranRight D N m k := by
  unfold moranRight
  split_ifs
  · refine le_min (by norm_num) ?_
    have hs := D.hsupply_nonneg (grid m k) (grid_mem_Icc m k)
    have hL := moranRateScale_pos D
    have hfix := moranFixProb_nonneg (hN m)
      (r := max (1 / 2 : ℝ) (1 + D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)))
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    positivity
  · exact le_rfl

theorem moranLeft_nonneg (D : CanonicalData) (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (m : ℕ) (k : Fin (m + 2)) : 0 ≤ moranLeft D N m k := by
  unfold moranLeft
  split_ifs
  · refine le_min (by norm_num) ?_
    have hs := D.hsupply_nonneg (grid m k) (grid_mem_Icc m k)
    have hL := moranRateScale_pos D
    have hfix := moranFixProb_nonneg (hN m)
      (r := max (1 / 2 : ℝ) (1 + D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)))
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    positivity
  · exact le_rfl

theorem moran_sum_le_one (D : CanonicalData) (N : ℕ → ℕ) (m : ℕ) (k : Fin (m + 2)) :
    moranRight D N m k + moranLeft D N m k ≤ 1 := by
  have hR : moranRight D N m k ≤ 1 / 2 := by
    unfold moranRight
    split_ifs
    · exact min_le_left _ _
    · norm_num
  have hL : moranLeft D N m k ≤ 1 / 2 := by
    unfold moranLeft
    split_ifs
    · exact min_le_left _ _
    · norm_num
  linarith

/-- Uniformized Section 3 Moran trait-substitution chain on `[0, 1]`. -/
noncomputable def moranTraitChain (D : CanonicalData) (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (m : ℕ) : FinChain (Fin (m + 2)) :=
  nnChain (moranRight D N m) (moranLeft D N m) (moranRight_nonneg D N hN m)
    (moranLeft_nonneg D N hN m) (moran_sum_le_one D N m)

/-- Whole-path weak convergence of the Moran trait-substitution chain (with population size `N m`
growing faster than the inverse step size, `(m + 1) / N m → 0`) to the unique deterministic
solution of Dieckmann & Law's (1996) canonical equation.
Source: dieckmann_law1996, sec. 4.2, eq. (4.12). -/
theorem moranTraitChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (moranTraitChain D N hN m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  let A := gradBound D + D.C
  have hA0 : 0 ≤ A := add_nonneg (gradBound_nonneg D) D.hC
  let err : ℕ → ℝ := fun m =>
    supplyBound D * (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + (A ^ 2 + D.C) / ((m + 1 : ℕ) : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (A ^ 2 + D.C) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (A ^ 2 + D.C)).comp (tendsto_add_atTop_nat 1)
    simpa [err] using (hscale.add h1).const_mul (supplyBound D)
  have hsmall_h : ∀ᶠ m : ℕ in atTop, (A + 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
    ((tendsto_const_div_atTop_nhds_zero_nat (A + 1)).comp (tendsto_add_atTop_nat 1)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall_N : ∀ᶠ m : ℕ in atTop, ((m + 1 : ℕ) : ℝ) / (N m : ℝ) ≤ 1 :=
    hscale.eventually (ge_mem_nhds one_pos)
  have hdrift : ∀ᶠ m in atTop, ∀ k : Fin (m + 2),
      |moranRateScale D * (moranRight D N m k - moranLeft D N m k) -
        canonicalDrift D (grid m k)| ≤ err m := by
    filter_upwards [hsmall_h, hsmall_N] with m hm hNm k
    let h : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    let s : ℝ := grid m k
    have hh : 0 < h := by dsimp [h]; positivity
    have hh1 : h ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hAh : A * h ≤ 1 / 2 := by
      have : A / ((m + 1 : ℕ) : ℝ) ≤ (A + 1) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      simpa [h, div_eq_mul_inv] using this.trans hm
    have hNinv : 1 / (N m : ℝ) ≤ h := by
      dsimp [h]
      have hNp : (0 : ℝ) < N m := by exact_mod_cast hN m
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [div_le_div_iff₀ hNp hm1, one_mul, one_mul]
      exact (div_le_one hNp).mp hNm
    have hs : s ∈ Icc (0 : ℝ) 1 := grid_mem_Icc m k
    have hstep_clean (d : ℝ) (hd : |d| = h) :
        1 / 2 ≤ 1 + D.fit (s + d) s ∧
        |moranFixProb (N m) (1 + D.fit (s + d) s) - max (D.fit (s + d) s) 0| ≤
          1 / (N m : ℝ) + A ^ 2 * h ^ 2 ∧
        ((1 / 2 : ℝ) * D.supply s * moranFixProb (N m) (1 + D.fit (s + d) s)) /
          (h * moranRateScale D) ≤ 1 / 2 := by
      have hfitA : |D.fit (s + d) s| ≤ A * h := by
        simpa [A, hd] using fit_abs_le_linear D hs (hd.trans_le hh1)
      have hlo : 1 / 2 ≤ 1 + D.fit (s + d) s := by linarith [(abs_le.mp hfitA).1, hAh]
      have hbd := abs_moranFixProb_sub_posPart_le (hN m) (by linarith : -1 < D.fit (s + d) s)
      have hsq : D.fit (s + d) s ^ 2 ≤ A ^ 2 * h ^ 2 := by
        rw [← sq_abs (D.fit (s + d) s), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hfitA 2
      have hbd' : |moranFixProb (N m) (1 + D.fit (s + d) s) - max (D.fit (s + d) s) 0| ≤
          1 / (N m : ℝ) + A ^ 2 * h ^ 2 := by linarith
      have hmax : max (D.fit (s + d) s) 0 ≤ A * h :=
        max_le ((le_abs_self _).trans hfitA) (mul_nonneg hA0 hh.le)
      have hfix_le : moranFixProb (N m) (1 + D.fit (s + d) s) ≤ (A + A ^ 2 + 1) * h := by
        have h1 : moranFixProb (N m) (1 + D.fit (s + d) s) ≤
            max (D.fit (s + d) s) 0 + 1 / (N m : ℝ) + A ^ 2 * h ^ 2 := by
          linarith [(abs_le.mp hbd').2]
        have hh2 : h ^ 2 ≤ h := by nlinarith
        nlinarith [sq_nonneg A]
      have hLM := moranRateScale_pos D
      have hdiv : ((1 / 2 : ℝ) * D.supply s * moranFixProb (N m) (1 + D.fit (s + d) s)) /
          (h * moranRateScale D) ≤ 1 / 2 := by
        rw [div_le_iff₀ (mul_pos hh hLM)]
        have hsup := supply_le_supplyBound D hs
        have hfix0 := moranFixProb_nonneg (hN m) (r := 1 + D.fit (s + d) s) (by linarith)
        have h1 : D.supply s * moranFixProb (N m) (1 + D.fit (s + d) s) ≤
            supplyBound D * ((A + A ^ 2 + 1) * h) :=
          mul_le_mul hsup hfix_le hfix0 (supplyBound_nonneg D)
        have h2 : supplyBound D * (A + A ^ 2 + 1) ≤ moranRateScale D := by
          unfold moranRateScale
          dsimp [A]
          nlinarith [supplyBound_nonneg D, gradBound_nonneg D, D.hC, sq_nonneg (gradBound D + D.C)]
        nlinarith
      exact ⟨hlo, hbd', hdiv⟩
    have hRclean := hstep_clean h (abs_of_pos hh)
    have hLclean := hstep_clean (-h) (by rw [abs_neg, abs_of_pos hh])
    have hLM : moranRateScale D ≠ 0 := (moranRateScale_pos D).ne'
    have hLE : ecoRateScale D ≠ 0 := (ecoRateScale_pos D).ne'
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul_sq : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        1 / ((m + 1 : ℕ) : ℝ) := by
      rw [one_div_pow, mul_one_div, sq, div_mul_eq_div_div, div_self hm1_ne]
    have hRdiff :
        |moranRateScale D * moranRight D N m k - ecoRateScale D * ecoRight D m k| ≤
          (1 / 2 : ℝ) * supplyBound D *
            (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      unfold moranRight ecoRight
      split_ifs with hlt
      · rw [max_eq_right hRclean.1, min_eq_right hRclean.2.2]
        have heq : moranRateScale D *
            (((1 / 2 : ℝ) * D.supply s * moranFixProb (N m) (1 + D.fit (s + h) s)) /
              (h * moranRateScale D)) -
          ecoRateScale D *
            (((1 / 2 : ℝ) * D.supply s * max (D.fit (s + h) s) 0) / (h * ecoRateScale D)) =
          ((1 / 2 : ℝ) * D.supply s / h) *
            (moranFixProb (N m) (1 + D.fit (s + h) s) - max (D.fit (s + h) s) 0) := by
          dsimp [h, s]
          field_simp [hh.ne', hLM, hLE]
        change |moranRateScale D * _ - ecoRateScale D * _| ≤ _
        rw [heq, abs_mul, abs_of_nonneg (by have := D.hsupply_nonneg s hs; positivity)]
        calc
          _ ≤ ((1 / 2 : ℝ) * D.supply s / h) * (1 / (N m : ℝ) + A ^ 2 * h ^ 2) :=
            mul_le_mul_of_nonneg_left hRclean.2.1 (by have := D.hsupply_nonneg s hs; positivity)
          _ ≤ ((1 / 2 : ℝ) * supplyBound D / h) * (1 / (N m : ℝ) + A ^ 2 * h ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (supply_le_supplyBound D hs) (by norm_num)) hh.le
          _ = (1 / 2 : ℝ) * supplyBound D *
              (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
            dsimp [h]
            rw [div_div_eq_mul_div, div_one]
            linear_combination (1 / 2 : ℝ) * supplyBound D * A ^ 2 * hmul_sq
      · simp only [mul_zero, sub_self, abs_zero]
        have := supplyBound_nonneg D
        positivity
    have hLdiff :
        |moranRateScale D * moranLeft D N m k - ecoRateScale D * ecoLeft D m k| ≤
          (1 / 2 : ℝ) * supplyBound D *
            (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      unfold moranLeft ecoLeft
      split_ifs with hgt
      · have hLclean' :
            1 / 2 ≤ 1 + D.fit (s - h) s ∧
            |moranFixProb (N m) (1 + D.fit (s - h) s) - max (D.fit (s - h) s) 0| ≤
              1 / (N m : ℝ) + A ^ 2 * h ^ 2 ∧
            ((1 / 2 : ℝ) * D.supply s * moranFixProb (N m) (1 + D.fit (s - h) s)) /
              (h * moranRateScale D) ≤ 1 / 2 := by
          simpa only [← sub_eq_add_neg] using hLclean
        rw [max_eq_right hLclean'.1, min_eq_right hLclean'.2.2]
        have heq : moranRateScale D *
            (((1 / 2 : ℝ) * D.supply s * moranFixProb (N m) (1 + D.fit (s - h) s)) /
              (h * moranRateScale D)) -
          ecoRateScale D *
            (((1 / 2 : ℝ) * D.supply s * max (D.fit (s - h) s) 0) / (h * ecoRateScale D)) =
          ((1 / 2 : ℝ) * D.supply s / h) *
            (moranFixProb (N m) (1 + D.fit (s - h) s) - max (D.fit (s - h) s) 0) := by
          dsimp [h, s]
          field_simp [hh.ne', hLM, hLE]
        change |moranRateScale D * _ - ecoRateScale D * _| ≤ _
        rw [heq, abs_mul, abs_of_nonneg (by have := D.hsupply_nonneg s hs; positivity)]
        calc
          _ ≤ ((1 / 2 : ℝ) * D.supply s / h) * (1 / (N m : ℝ) + A ^ 2 * h ^ 2) :=
            mul_le_mul_of_nonneg_left hLclean'.2.1 (by have := D.hsupply_nonneg s hs; positivity)
          _ ≤ ((1 / 2 : ℝ) * supplyBound D / h) * (1 / (N m : ℝ) + A ^ 2 * h ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (supply_le_supplyBound D hs) (by norm_num)) hh.le
          _ = (1 / 2 : ℝ) * supplyBound D *
              (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
            dsimp [h]
            rw [div_div_eq_mul_div, div_one]
            linear_combination (1 / 2 : ℝ) * supplyBound D * A ^ 2 * hmul_sq
      · simp only [mul_zero, sub_self, abs_zero]
        have := supplyBound_nonneg D
        positivity
    have heco :
        |ecoRateScale D * (ecoRight D m k - ecoLeft D m k) - canonicalDrift D s| ≤
          supplyBound D * D.C / ((m + 1 : ℕ) : ℝ) :=
      eco_drift_error D m k
    have htri :
        moranRateScale D * (moranRight D N m k - moranLeft D N m k) - canonicalDrift D s =
          (moranRateScale D * moranRight D N m k - ecoRateScale D * ecoRight D m k) -
          (moranRateScale D * moranLeft D N m k - ecoRateScale D * ecoLeft D m k) +
          (ecoRateScale D * (ecoRight D m k - ecoLeft D m k) - canonicalDrift D s) := by ring
    change |moranRateScale D * (moranRight D N m k - moranLeft D N m k) - canonicalDrift D s| ≤ _
    rw [htri]
    have h1 := abs_add_le
      ((moranRateScale D * moranRight D N m k - ecoRateScale D * ecoRight D m k) -
        (moranRateScale D * moranLeft D N m k - ecoRateScale D * ecoLeft D m k))
      (ecoRateScale D * (ecoRight D m k - ecoLeft D m k) - canonicalDrift D s)
    have h2 := abs_sub
      (moranRateScale D * moranRight D N m k - ecoRateScale D * ecoRight D m k)
      (moranRateScale D * moranLeft D N m k - ecoRateScale D * ecoLeft D m k)
    have halg :
        (1 / 2 : ℝ) * supplyBound D *
            (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * supplyBound D *
            (((m + 1 : ℕ) : ℝ) / (N m : ℝ) + A ^ 2 / ((m + 1 : ℕ) : ℝ)) +
          supplyBound D * D.C / ((m + 1 : ℕ) : ℝ) = err m := by
      dsimp [err]
      ring
    linarith [h1, h2, hRdiff, hLdiff, heco, halg]
  exact nnChain_pathLaw_tendsto_ode (moranRight D N) (moranLeft D N)
    (moranRight_nonneg D N hN) (moranLeft_nonneg D N hN) (moran_sum_le_one D N)
    (fun m => by unfold moranRight; simp) (fun m => by unfold moranLeft; simp)
    (moranRateScale D) (moranRateScale_pos D) (canonicalDrift_continuous D)
    (canonicalDrift_lipschitzOn D) err herr hdrift i₀ hi₀

/-! ## Explicit mutation-profile `(μ, σ², n̄)` canonical-equation parameterizations -/

/-- Construct `CanonicalData` directly from trait-dependent mutation probability `μ(s)`,
mutational step-variance profile `σ2(s)`, resident equilibrium density `nbar(s)`, and invasion
fitness `fit(s', s)` with gradient `grad(s) = ∂₁f(s, s)`. -/
def canonicalDataOfMutationProfile (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0) : CanonicalData where
  supply s := μ s * σ2 s * nbar s
  fit := fit
  grad := grad
  C := C
  K := K
  hC := hC
  hsupply_nonneg s hs := mul_nonneg (mul_nonneg (hμ s hs) (hσ s hs)) (hn s hs)
  hsupply_cont := (hμc.mul hσc).mul hnc
  hgrad_cont := hgc
  hLip := hLip
  htaylor := htaylor
  hleft := hleft
  hright := hright

/-- Ecological (deterministic infinite-population, mutation regime) canonical-equation path limit written
explicitly in terms of `(μ(s), σ²(s), n̄(s))`: `s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`. -/
theorem ecoChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (ecoChain D m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  intro D
  obtain ⟨γ, hmem, hode, _, hlim⟩ := ecoChain_pathLaw_tendsto_canonicalODE D i₀ hi₀
  refine ⟨γ, hmem, fun t => ?_, hlim⟩
  rw [hode t]
  congr 1
  exact intervalIntegral.integral_congr fun u _ => canonicalDrift_eq_on D (hmem u.toNNReal)

/-- Moran (`moran`, mutation regime) canonical-equation path limit written explicitly in terms of
`(μ(s), σ²(s), n̄(s))` with `(m + 1) / N_m → 0`: `s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`. -/
theorem moranTraitChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ γ : C(ℝ≥0, ℝ),
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (moranTraitChain D N hN m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  intro D
  obtain ⟨γ, hmem, hode, _, hlim⟩ :=
    moranTraitChain_pathLaw_tendsto_canonicalODE D N hN hscale i₀ hi₀
  refine ⟨γ, hmem, fun t => ?_, hlim⟩
  rw [hode t]
  congr 1
  exact intervalIntegral.integral_congr fun u _ => canonicalDrift_eq_on D (hmem u.toNNReal)

/-! ## Exact finite-step values and non-exactness of the canonical ODE for the mean path -/

/-- At fixed positive step `h` and gradient `κ` with `κ h < 1`,
the large-`N` ratio of the exact Moran trait-substitution drift to the canonical drift equals
`1 / (1 + κ h)` (strictly less than `1`, approaching `1` only to first order in `h`). -/
theorem moran_finite_step_drift_ratio_tendsto {h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hkh : κ * h < 1) :
    Tendsto
      (fun N : ℕ =>
        ((N : ℝ) / 2 * h * (moranFixProb N (1 + κ * h) - moranFixProb N (1 - κ * h))) /
          ((1 / 2 : ℝ) * h ^ 2 * (N : ℝ) * κ))
      atTop (𝓝 (1 / (1 + κ * h))) := by
  have hkh_pos : 0 < κ * h := mul_pos hκ hh
  have hrp : 1 < 1 + κ * h := by linarith
  have hrm0 : 0 < 1 - κ * h := by linarith
  have hrm1 : 1 - κ * h < 1 := by linarith
  have hinv_p_lt : (1 + κ * h)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrp
  have hinv_p_nn : 0 ≤ (1 + κ * h)⁻¹ := by positivity
  have ht_p : Tendsto (fun N : ℕ => (1 + κ * h)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_p_nn hinv_p_lt
  have hlim_p : Tendsto (fun N : ℕ => moranFixProb N (1 + κ * h)) atTop
      (𝓝 ((1 - (1 + κ * h)⁻¹) / 1)) := by
    have hne : 1 + κ * h ≠ 1 := by linarith
    simp_rw [moranFixProb, ite_eq_right hne]
    exact tendsto_const_nhds.div (by simpa using ht_p.const_sub (1 : ℝ)) one_ne_zero
  have hinv_m_gt : 1 < (1 - κ * h)⁻¹ := (one_lt_inv₀ hrm0).mpr hrm1
  have ht_m_top : Tendsto (fun N : ℕ => (1 - κ * h)⁻¹ ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hinv_m_gt
  have hlim_m : Tendsto (fun N : ℕ => moranFixProb N (1 - κ * h)) atTop (𝓝 0) := by
    have hne : 1 - κ * h ≠ 1 := by linarith
    have hden : Tendsto (fun N : ℕ => (1 - κ * h)⁻¹ ^ N - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using ht_m_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hq : Tendsto (fun N : ℕ => ((1 - κ * h)⁻¹ - 1) / ((1 - κ * h)⁻¹ ^ N - 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine hq.congr fun N => ?_
    rw [moranFixProb, ite_eq_right hne]
    have hneg : -(1 - (1 - κ * h)⁻¹) / -(1 - (1 - κ * h)⁻¹ ^ N) =
        (1 - (1 - κ * h)⁻¹) / (1 - (1 - κ * h)⁻¹ ^ N) := neg_div_neg_eq _ _
    simpa only [neg_sub] using hneg
  have hdiff : Tendsto (fun N : ℕ => (moranFixProb N (1 + κ * h) - moranFixProb N (1 - κ * h)) /
      (κ * h)) atTop (𝓝 (1 / (1 + κ * h))) := by
    have hsub := (hlim_p.sub hlim_m).div_const (κ * h)
    have hval : ((1 - (1 + κ * h)⁻¹) / 1 - 0) / (κ * h) = 1 / (1 + κ * h) := by
      have hp0 : 1 + κ * h ≠ 0 := by linarith
      field_simp [hkh_pos.ne', hp0]
      ring
    rwa [hval] at hsub
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- For quadratic invasion fitness `f(s + Δ, s) = κ Δ + c Δ² / 2`
with `|c| h < 2 κ`, the exact small-step drift over the canonical drift equals `1 + c h / (2 κ)`. -/
theorem eco_quadratic_drift_ratio {κ c h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hsmall : |c| * h < 2 * κ) :
    (h * (max (κ * h + c * h ^ 2 / 2) 0 - max (-(κ * h) + c * h ^ 2 / 2) 0) / 2) /
      (h ^ 2 * κ / 2) = 1 + c * h / (2 * κ) := by
  have hc1 : -(2 * κ) < c * h := by
    have := (abs_lt.mp (by simpa [abs_mul, abs_of_pos hh] using hsmall : |c * h| < 2 * κ)).1
    exact this
  have hc2 : c * h < 2 * κ :=
    (abs_lt.mp (by simpa [abs_mul, abs_of_pos hh] using hsmall : |c * h| < 2 * κ)).2
  have hpos : 0 ≤ κ * h + c * h ^ 2 / 2 := by nlinarith
  have hneg : -(κ * h) + c * h ^ 2 / 2 ≤ 0 := by nlinarith
  rw [max_eq_left hpos, max_eq_right hneg, sub_zero]
  field_simp [hh.ne', hκ.ne']

/-- Dieckmann & Law Sec. 5.1 & Sec. 7 pt. 3:
for the pure-jump process `s ↦ s + h` at rate `λ s²`, the second time derivative at `0` of the
mean stochastic path (`L²(id)(s₀)`) exceeds the second time derivative of the canonical ODE
`s' = h λ s²` by `h³ λ² s₀² > 0`. Hence finite mutation steps do NOT make the canonical ODE exact
for the mean stochastic path. -/
theorem pureJump_mean_path_second_deriv_ne_ode {s₀ h lam : ℝ}
    (hs₀ : 0 < s₀) (hh : 0 < h) (hlam : 0 < lam) :
    let d2_mean := h * lam * (lam * s₀ ^ 2 * ((s₀ + h) ^ 2 - s₀ ^ 2))
    let d2_ode := 2 * (h * lam * s₀ ^ 2) * (h * lam * s₀)
    d2_mean - d2_ode = h ^ 3 * lam ^ 2 * s₀ ^ 2 ∧ d2_mean ≠ d2_ode := by
  dsimp only
  have hdiff : h * lam * (lam * s₀ ^ 2 * ((s₀ + h) ^ 2 - s₀ ^ 2)) -
      2 * (h * lam * s₀ ^ 2) * (h * lam * s₀) = h ^ 3 * lam ^ 2 * s₀ ^ 2 := by ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have hpos : 0 < h ^ 3 * lam ^ 2 * s₀ ^ 2 := by positivity
  linarith

end Rhone.Diffusion.AdaptiveDynamics
