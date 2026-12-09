/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.NeutralFixationWeights
public import Rhone.Diffusion.TwoLocus.FixationSelectionGenerator

/-! # Uniform small-selection fixation perturbations -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

local notation "Poly" => MvPolynomial (Fin KA × Fin KB) ℝ
local notation "G" => twoLocusGenerator θA θB ρ πA πB i₀ σ

private theorem IsTwoLocusProcessLaw.integrable_eval_path
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (f : Poly) (t : ℝ) :
    Integrable (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) => eval (w t.toNNReal) f) P := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex f
  refine Integrable.of_bound
    ((MvPolynomial.continuous_eval f).comp (continuous_eval_const t.toNNReal)).aestronglyMeasurable
    B (hP.mem.mono fun w hw => hB _ (hw _))

private theorem IsTwoLocusProcessLaw.intervalMean_le_scaled
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f g : Poly) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ x : gameteSimplex KA KB, eval x.val f ≤ a * eval x.val g) :
    (∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P f t) ≤
      a * ∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P g t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT
    ((hP.continuous_polynomialMean f).intervalIntegrable 0 T)
    (((hP.continuous_polynomialMean g).const_mul _).intervalIntegrable 0 T)
  intro t _
  change (∫ w, eval (w t.toNNReal) f ∂P) ≤ a * ∫ w, eval (w t.toNNReal) g ∂P
  rw [← integral_const_mul]
  exact integral_mono_ae (hP.integrable_eval_path f t) ((hP.integrable_eval_path g t).const_mul a)
    (hP.mem.mono fun w hw => h ⟨_, hw _⟩)

private theorem IsTwoLocusProcessLaw.intervalMean_eq_linear
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (h f g : Poly) (a b T : ℝ)
    (he : ∀ x : gameteSimplex KA KB, eval x.val h = a * eval x.val f + b * eval x.val g) :
    (∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P h t) =
      a * (∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P f t) +
        b * ∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P g t := by
  have hmean (t : ℝ) : twoLocusPolynomialMean P h t =
      a * twoLocusPolynomialMean P f t + b * twoLocusPolynomialMean P g t := by
    change (∫ w, eval (w t.toNNReal) h ∂P) =
      a * (∫ w, eval (w t.toNNReal) f ∂P) + b * ∫ w, eval (w t.toNNReal) g ∂P
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hP.integrable_eval_path f t).const_mul a)
        ((hP.integrable_eval_path g t).const_mul b)]
    exact integral_congr_ae (hP.mem.mono fun w hw => he ⟨_, hw _⟩)
  simp_rw [hmean]
  rw [intervalIntegral.integral_add
    (((hP.continuous_polynomialMean f).const_mul a).intervalIntegrable 0 T)
    (((hP.continuous_polynomialMean g).const_mul b).intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem IsTwoLocusProcessLaw.intervalMean_eq_scaled
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (h f : Poly) (a T : ℝ) (he : ∀ x : gameteSimplex KA KB, eval x.val h = a * eval x.val f) :
    (∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P h t) =
      a * ∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P f t := by
  simpa only [zero_mul, add_zero] using hP.intervalMean_eq_linear h f f a 0 T
    (fun x => by simp only [zero_mul, add_zero]; exact he x)

private theorem IsTwoLocusProcessLaw.intervalMean_abs_le
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (r q : Poly) {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ x : gameteSimplex KA KB, |eval x.val r| ≤ eval x.val q) :
    |∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P r t| ≤
        ∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P q t := by
  have hUp := hP.intervalMean_le_scaled r q 1 hT
    (fun x => by simpa only [one_mul] using (le_abs_self _).trans (hr x))
  apply abs_le.mpr
  refine ⟨?_, by simpa only [one_mul] using hUp⟩
  have hneg := hP.intervalMean_le_scaled (-r) q 1 hT
    (fun x => by simpa only [map_neg, one_mul] using (neg_le_abs _).trans (hr x))
  have he := hP.intervalMean_eq_scaled (-r) r (-1) T
    (fun x => by simp)
  rw [he, one_mul, neg_one_mul] at hneg
  linarith only [hneg]

private theorem IsTwoLocusProcessLaw.intervalMean_q_le
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (q : Poly) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    (hq0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val q)
    (hq : ∀ x : gameteSimplex KA KB, eval x.val (G q) ≤ -γ * eval x.val q) :
    (∫ t in (0 : ℝ)..T, twoLocusPolynomialMean P q t) ≤
      twoLocusPolynomialMean P q 0 / γ := by
  have hG := hP.intervalMean_le_scaled (G q) q (-γ) hT hq
  have hEq := hP.polynomialMean_eq_initial_add_integral q hT
  have hEnd : 0 ≤ twoLocusPolynomialMean P q T :=
    integral_nonneg_of_ae (hP.mem.mono fun w hw => hq0 ⟨_, hw _⟩)
  apply (le_div_iff₀ hγ).2
  linarith only [hEnd, hEq, hG]

private theorem IsTwoLocusProcessLaw.polynomialMean_small_selection
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d q : Poly) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    (hy : ∀ x : gameteSimplex KA KB, eval x.val (G y) = σ * eval x.val d)
    (hq0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val q)
    (hq : ∀ x : gameteSimplex KA KB, eval x.val (G q) ≤ -γ * eval x.val q)
    (hd : ∀ x : gameteSimplex KA KB, |eval x.val d| ≤ eval x.val q) :
    |twoLocusPolynomialMean P y T - twoLocusPolynomialMean P y 0| ≤
      |σ| * twoLocusPolynomialMean P q 0 / γ := by
  have hEq := hP.polynomialMean_eq_initial_add_integral y hT
  rw [hP.intervalMean_eq_scaled (G y) d σ T hy] at hEq
  rw [hEq, add_sub_cancel_left, abs_mul]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hP.intervalMean_abs_le d q hT hd).trans (hP.intervalMean_q_le q hγ hT hq0 hq)) (abs_nonneg _)

private theorem IsTwoLocusProcessLaw.polynomialMean_small_selection_remainder
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d q r : Poly) {γ ell T : ℝ} (hγ : 0 < γ) (hell : 0 < ell) (hT : 0 ≤ T)
    (hy : ∀ x : gameteSimplex KA KB, eval x.val (G y) = σ * eval x.val d)
    (hd : ∀ x : gameteSimplex KA KB, eval x.val (G d) = -ell * eval x.val d + σ * eval x.val r)
    (hq0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val q)
    (hq : ∀ x : gameteSimplex KA KB, eval x.val (G q) ≤ -γ * eval x.val q)
    (hr : ∀ x : gameteSimplex KA KB, |eval x.val r| ≤ eval x.val q) :
    |twoLocusPolynomialMean P y T - twoLocusPolynomialMean P y 0 -
      σ / ell * (twoLocusPolynomialMean P d 0 - twoLocusPolynomialMean P d T)| ≤
        σ ^ 2 / (ell * γ) * twoLocusPolynomialMean P q 0 := by
  let M := twoLocusPolynomialMean P
  let I (f : Poly) := ∫ t in (0 : ℝ)..T, M f t
  have hY := hP.polynomialMean_eq_initial_add_integral y hT
  rw [hP.intervalMean_eq_scaled (G y) d σ T hy] at hY
  have hY' : M y T = M y 0 + σ * I d := hY
  have hD := hP.polynomialMean_eq_initial_add_integral d hT
  rw [hP.intervalMean_eq_linear (G d) d r (-ell) σ T hd] at hD
  have hD' : M d T = M d 0 + (-ell * I d + σ * I r) := hD
  have hSolve : I d = (M d 0 - M d T + σ * I r) / ell := by
    apply (eq_div_iff hell.ne').2
    linarith only [hD']
  have hEq : M y T - M y 0 - σ / ell * (M d 0 - M d T) =
      (σ ^ 2 / ell) * I r := by
    rw [hY', hSolve]
    ring
  change |M y T - M y 0 - σ / ell * (M d 0 - M d T)| ≤ _
  rw [hEq, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hell.le)]
  have hIR : |I r| ≤ M q 0 / γ :=
    (hP.intervalMean_abs_le r q hT hr).trans (hP.intervalMean_q_le q hγ hT hq0 hq)
  exact (mul_le_mul_of_nonneg_left hIR (div_nonneg (sq_nonneg _) hell.le)).trans_eq (by ring)

private theorem abs_one_sub_twice_le_one {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    |1 - 2 * z| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hz.1, hz.2]

private theorem eval_heterozygosity_nonneg
    (y : Poly) (x : gameteSimplex KA KB) (hy : eval x.val y ∈ Icc (0 : ℝ) 1) :
    0 ≤ eval x.val (twoLocusHeterozygosityPolynomial y) := by
  rw [eval_twoLocusHeterozygosityPolynomial]
  exact mul_nonneg hy.1 (sub_nonneg.mpr hy.2)

private theorem eval_heterozygosity_generator_le
    (y d : Poly) (x : gameteSimplex KA KB)
    (hy : eval x.val y ∈ Icc (0 : ℝ) 1)
    (hgen : eval x.val (G y) = σ * eval x.val d)
    (hD : |eval x.val d| ≤ eval x.val (twoLocusHeterozygosityPolynomial y))
    (hQ : eval x.val (G (twoLocusHeterozygosityPolynomial y)) =
      (1 - 2 * eval x.val y) * eval x.val (G y) -
        2 * eval x.val (twoLocusHeterozygosityPolynomial y)) :
    eval x.val (G (twoLocusHeterozygosityPolynomial y)) ≤
      -(2 - |σ|) * eval x.val (twoLocusHeterozygosityPolynomial y) := by
  rw [hQ, hgen]
  have hσD : |σ * eval x.val d| ≤ |σ| * eval x.val (twoLocusHeterozygosityPolynomial y) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have h : (1 - 2 * eval x.val y) * (σ * eval x.val d) ≤
      |σ| * eval x.val (twoLocusHeterozygosityPolynomial y) := by
    calc
      _ ≤ |(1 - 2 * eval x.val y) * (σ * eval x.val d)| := le_abs_self _
      _ = |1 - 2 * eval x.val y| * |σ * eval x.val d| := abs_mul _ _
      _ ≤ 1 * |σ * eval x.val d| :=
        mul_le_mul_of_nonneg_right (abs_one_sub_twice_le_one hy) (abs_nonneg _)
      _ ≤ _ := by rwa [one_mul]
  linarith only [h]

private theorem IsTwoLocusProcessLaw.tendsto_polynomialMean_of_eventually_eval
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (f : Poly)
    (F : C(ℝ≥0, Fin KA × Fin KB → ℝ) → ℝ)
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, eval (w (n : ℝ≥0)) f = F w) :
    Tendsto (fun n : ℕ => twoLocusPolynomialMean P f (n : ℝ))
      atTop (𝓝 (∫ w, F w ∂P)) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex f
  simpa only [twoLocusPolynomialMean, Real.toNNReal_natCast] using
    tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun (n : ℕ) (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) => eval (w (n : ℝ≥0)) f)
      (fun _ => B)
      (fun n => ((MvPolynomial.continuous_eval f).comp
        (continuous_eval_const (n : ℝ≥0))).aestronglyMeasurable)
      (integrable_const _) (fun n => hP.mem.mono fun w hw => hB _ (hw _))
      (h.mono fun _ hw => (tendsto_congr' hw).2 tendsto_const_nhds)

private theorem IsTwoLocusProcessLaw.tendsto_polynomialMean_fixation_weight
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y : Poly) (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hE : MeasurableSet E)
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) y = E.indicator (fun _ => (1 : ℝ)) w) :
    Tendsto (fun n : ℕ => twoLocusPolynomialMean P y (n : ℝ)) atTop (𝓝 (P.real E)) := by
  have hl := hP.tendsto_polynomialMean_of_eventually_eval y _ h
  rwa [integral_indicator_const _ hE, smul_eq_mul, mul_one] at hl

private theorem IsTwoLocusProcessLaw.tendsto_polynomialMean_zero_of_heterozygosity_bound
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d : Poly) (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hd : ∀ x : gameteSimplex KA KB,
      |eval x.val d| ≤ eval x.val (twoLocusHeterozygosityPolynomial y))
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) y = E.indicator (fun _ => (1 : ℝ)) w) :
    Tendsto (fun n : ℕ => twoLocusPolynomialMean P d (n : ℝ)) atTop (𝓝 0) := by
  suffices hzero : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, eval (w (n : ℝ≥0)) d = 0 by
    simpa only [integral_zero] using
      hP.tendsto_polynomialMean_of_eventually_eval d (fun _ => 0) hzero
  filter_upwards [hP.mem, h] with w hw hw'
  filter_upwards [hw'] with n hn
  have hh := hd ⟨_, hw (n : ℝ≥0)⟩
  change |eval (w (n : ℝ≥0)) d| ≤ eval (w (n : ℝ≥0)) (twoLocusHeterozygosityPolynomial y) at hh
  rw [eval_twoLocusHeterozygosityPolynomial, hn] at hh
  have he : E.indicator (fun _ => (1 : ℝ)) w * (1 - E.indicator (fun _ => (1 : ℝ)) w) = 0 := by
    by_cases hE : w ∈ E <;> simp [hE]
  rw [he] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

private theorem IsTwoLocusProcessLaw.fixation_weight_small_selection_bound
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d q : Poly) {γ : ℝ} (hγ : 0 < γ)
    (hy : ∀ x : gameteSimplex KA KB, eval x.val (G y) = σ * eval x.val d)
    (hq0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val q)
    (hq : ∀ x : gameteSimplex KA KB, eval x.val (G q) ≤ -γ * eval x.val q)
    (hd : ∀ x : gameteSimplex KA KB, |eval x.val d| ≤ eval x.val q)
    (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hE : MeasurableSet E)
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) y = E.indicator (fun _ => (1 : ℝ)) w) :
    |P.real E - twoLocusPolynomialMean P y 0| ≤
      |σ| * twoLocusPolynomialMean P q 0 / γ := by
  have hl := (hP.tendsto_polynomialMean_fixation_weight y E hE h).sub
    (tendsto_const_nhds (x := twoLocusPolynomialMean P y 0))
  exact le_of_tendsto hl.abs (Eventually.of_forall fun n =>
    hP.polynomialMean_small_selection y d q hγ (Nat.cast_nonneg n) hy hq0 hq hd)

private theorem IsTwoLocusProcessLaw.fixation_weight_small_selection_remainder
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d r : Poly) {γ ell : ℝ} (hγ : 0 < γ) (hell : 0 < ell)
    (hy : ∀ x : gameteSimplex KA KB, eval x.val (G y) = σ * eval x.val d)
    (hd : ∀ x : gameteSimplex KA KB, eval x.val (G d) = -ell * eval x.val d + σ * eval x.val r)
    (hq0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val (twoLocusHeterozygosityPolynomial y))
    (hq : ∀ x : gameteSimplex KA KB, eval x.val (G (twoLocusHeterozygosityPolynomial y)) ≤
      -γ * eval x.val (twoLocusHeterozygosityPolynomial y))
    (hdAbs : ∀ x : gameteSimplex KA KB, |eval x.val d| ≤
      eval x.val (twoLocusHeterozygosityPolynomial y))
    (hr : ∀ x : gameteSimplex KA KB, |eval x.val r| ≤
      eval x.val (twoLocusHeterozygosityPolynomial y))
    (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hE : MeasurableSet E)
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) y = E.indicator (fun _ => (1 : ℝ)) w) :
    |P.real E - twoLocusPolynomialMean P y 0 - σ / ell * twoLocusPolynomialMean P d 0| ≤
      σ ^ 2 / (ell * γ) * twoLocusPolynomialMean P (twoLocusHeterozygosityPolynomial y) 0 := by
  have hY := hP.tendsto_polynomialMean_fixation_weight y E hE h
  have hD := hP.tendsto_polynomialMean_zero_of_heterozygosity_bound y d E hdAbs h
  have hL := ((hY.sub (tendsto_const_nhds (x := twoLocusPolynomialMean P y 0))).sub
    ((tendsto_const_nhds (x := σ / ell)).mul
      ((tendsto_const_nhds (x := twoLocusPolynomialMean P d 0)).sub hD))).abs
  simp only [sub_zero] at hL
  exact le_of_tendsto hL (Eventually.of_forall fun n =>
    hP.polynomialMean_small_selection_remainder y d (twoLocusHeterozygosityPolynomial y) r
      hγ hell (Nat.cast_nonneg n) hy hd hq0 hq hr)

private theorem eval_margA_fixedFace
    {x : gameteSimplex KA KB} {a : Fin KA} (hx : x ∈ twoLocusFixedAFace a)
    (i : Fin KA) : eval x.val (margA (KB := KB) i) = if i = a then 1 else 0 := by
  have hzero (j : Fin KA) (hj : j ≠ a) : eval x.val (margA (KB := KB) j) = 0 := by
    simp [margA, show ∀ k, x.val (j, k) = 0 from hx j hj]
  by_cases hi : i = a
  · subst i
    have hsum := sum_eval_margA x.property.2
    rw [sum_eq_single a (fun j _ hj => hzero j hj)
      (fun ha => (ha (mem_univ a)).elim)] at hsum
    simp [hsum]
  · simp [hi, hzero i hi]

private theorem eval_margB_fixedFace
    {x : gameteSimplex KA KB} {a : Fin KB} (hx : x ∈ twoLocusFixedBFace a)
    (i : Fin KB) : eval x.val (margB (KA := KA) i) = if i = a then 1 else 0 := by
  have hzero (j : Fin KB) (hj : j ≠ a) : eval x.val (margB (KA := KA) j) = 0 := by
    simp [margB, show ∀ k, x.val (k, j) = 0 from hx j hj]
  by_cases hi : i = a
  · subst i
    have hsum := sum_eval_margB x.property.2
    rw [sum_eq_single a (fun j _ hj => hzero j hj)
      (fun ha => (ha (mem_univ a)).elim)] at hsum
    simp [hsum]
  · simp [hi, hzero i hi]

private theorem eventual_face_polynomial_indicator
    {ι : Type*} [DecidableEq ι]
    (F : ι → Set (gameteSimplex KA KB)) (i : ι)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hvalue : ∀ j (x : gameteSimplex KA KB), x ∈ F j → eval x.val f = if i = j then 1 else 0)
    (hcover : ∀ᵐ w ∂P, ∃ j, w ∈ twoLocusEventuallyInAlleleFace (F j)) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, eval (w (n : ℝ≥0)) f =
      (twoLocusEventuallyInAlleleFace (F i)).indicator (fun _ => (1 : ℝ)) w := by
  filter_upwards [hcover] with w hw
  obtain ⟨j, s, hs⟩ := hw
  have hGet (j : ι) {s : ℕ}
      (h : ∀ t : ℝ≥0, w ((s : ℝ≥0) + t) ∈ Subtype.val '' F j) {n : ℕ} (hn : s ≤ n) :
      eval (w (n : ℝ≥0)) f = if i = j then 1 else 0 := by
    have hh : (s : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    obtain ⟨x, hx, he⟩ := h ((n : ℝ≥0) - s)
    rw [add_tsub_cancel_of_le hh] at he
    rw [← he]
    exact hvalue j x hx
  filter_upwards [eventually_ge_atTop s] with n hn
  have h := hGet j hs hn
  by_cases hij : i = j
  · subst j
    rw [indicator_of_mem (show w ∈ twoLocusEventuallyInAlleleFace (F i) from ⟨s, hs⟩)]
    simpa only [eq_self, ite_true] using h
  · have hno : w ∉ twoLocusEventuallyInAlleleFace (F i) := by
      rintro ⟨k, hk⟩
      have hs' := hGet j hs (Nat.le_add_right s k)
      have hk' := hGet i hk (Nat.le_add_left k s)
      rw [ite_eq_right hij] at hs'
      simp only [eq_self, ite_true] at hk'
      exact zero_ne_one (hs'.symm.trans hk')
    rw [indicator_of_notMem hno]
    rwa [ite_eq_right hij] at h

private theorem IsTwoLocusProcessLaw.fixation_weight_signed
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (y d : Poly) (a : ℝ)
    (hy : ∀ x : gameteSimplex KA KB, eval x.val (G y) = σ * eval x.val d)
    (hSign : ∀ x : gameteSimplex KA KB, 0 ≤ a * eval x.val d)
    (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hE : MeasurableSet E)
    (h : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) y = E.indicator (fun _ => (1 : ℝ)) w) :
    0 ≤ a * σ * (P.real E - twoLocusPolynomialMean P y 0) := by
  have hl := (tendsto_const_nhds (x := a * σ)).mul
    ((hP.tendsto_polynomialMean_fixation_weight y E hE h).sub
      (tendsto_const_nhds (x := twoLocusPolynomialMean P y 0)))
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  have hT : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he := hP.polynomialMean_eq_initial_add_integral y hT
  rw [hP.intervalMean_eq_scaled (G y) d σ (n : ℝ) hy] at he
  have hp : 0 ≤ a * ∫ t in (0 : ℝ)..n, twoLocusPolynomialMean P d t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_nonneg_of_forall hT
    intro t
    change 0 ≤ a * ∫ w, eval (w t.toNNReal) d ∂P
    rw [← integral_const_mul]
    exact integral_nonneg_of_ae (hP.mem.mono fun w hw => hSign ⟨_, hw _⟩)
  rw [he, add_sub_cancel_left]
  calc
    0 ≤ σ ^ 2 * (a * ∫ t in (0 : ℝ)..n, twoLocusPolynomialMean P d t) :=
      mul_nonneg (sq_nonneg _) hp
    _ = _ := by ring

private theorem IsTwoLocusProcessLaw.eventually_eval_fixedA_indicator
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : Fin KA) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) (margA a) =
        (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)).indicator (fun _ => (1 : ℝ)) w := by
  apply eventual_face_polynomial_indicator twoLocusFixedAFace a
  · intro j x hx
    exact eval_margA_fixedFace hx a
  · exact (hP.eventually_forever_fixedA_of_zero_mutation hθB hρ hπA0 hπB0 hπA hπB).mono
      fun _ ⟨n, j, hj⟩ => ⟨j, n, hj⟩

private theorem IsTwoLocusProcessLaw.eventually_eval_fixedB_indicator
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 ≤ θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (b : Fin KB) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) (margB b) =
        (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)).indicator (fun _ => (1 : ℝ)) w := by
  apply eventual_face_polynomial_indicator twoLocusFixedBFace b
  · intro j x hx
    exact eval_margB_fixedFace hx b
  · exact (hP.eventually_forever_fixedB_of_zero_mutation hθA hρ hπA0 hπB0 hπA hπB).mono
      fun _ ⟨n, j, hj⟩ => ⟨j, n, hj⟩

theorem IsTwoLocusProcessLaw.fixedAFace_weight_signed_small_selection
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hσ : |σ| < 2)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : Fin KA) :
    let y := margA (KB := KB) a
    let Δ := P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)) -
      ∫ x : gameteSimplex KA KB, eval x.val y ∂ν
    (0 ≤ (if a = i₀ then (1 : ℝ) else -1) * σ * Δ) ∧
    |Δ| ≤ |σ| * (∫ x : gameteSimplex KA KB, eval x.val (twoLocusHeterozygosityPolynomial y) ∂ν) /
      (2 - |σ|) := by
  let y := margA (KB := KB) a
  let d := twoLocusAlleleSelectionPolynomial (KB := KB) i₀ a
  let q := twoLocusHeterozygosityPolynomial y
  have hgen (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ y) = σ * eval x.val d := by
    rw [eval_twoLocusAlleleSelectionPolynomial]
    exact eval_twoLocusGenerator_margA_zero_mutation hπB a x
  have hd := abs_eval_twoLocusAlleleSelectionPolynomial_le_heterozygosity (KB := KB) i₀ a
  have hq0 (x : gameteSimplex KA KB) : 0 ≤ eval x.val q :=
    eval_heterozygosity_nonneg y x (eval_margA_mem_unitInterval x a)
  have hq (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ q) ≤ -(2 - |σ|) * eval x.val q :=
    eval_heterozygosity_generator_le y d x (eval_margA_mem_unitInterval x a)
      (hgen x) (hd x) (eval_twoLocusGenerator_margA_heterozygosity a x.val)
  have hSign (x : gameteSimplex KA KB) : 0 ≤ (if a = i₀ then (1 : ℝ) else -1) * eval x.val d := by
    by_cases he : a = i₀
    · subst a
      rw [ite_eq_left rfl, one_mul]
      exact eval_twoLocusAlleleSelectionPolynomial_nonneg_of_favored i₀ x
    · rw [ite_eq_right he, neg_one_mul, neg_nonneg]
      exact eval_twoLocusAlleleSelectionPolynomial_nonpos_of_other he x
  have hE := measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedAFace (KB := KB) a)
  have hEnd := hP.eventually_eval_fixedA_indicator hθB hρ hπA0 hπB0 hπA hπB a
  have hDir := hP.fixation_weight_signed y d _ hgen hSign _ hE hEnd
  have hGap := hP.fixation_weight_small_selection_bound y d q (sub_pos.mpr hσ)
    hgen hq0 hq hd _ hE hEnd
  rw [hP.polynomialMean_eq_initial] at hDir hGap
  rw [hP.polynomialMean_eq_initial] at hGap
  exact ⟨hDir, hGap⟩

private noncomputable def selectionRemainder (i : Fin KA) (d : Poly) : Poly :=
  (1 - C 2 * margA i) * d

private theorem eval_selectionRemainder (i : Fin KA) (d : Poly)
    (x : Fin KA × Fin KB → ℝ) :
    eval x (selectionRemainder i d) = (1 - 2 * eval x (margA i)) * eval x d := by
  simp [selectionRemainder]

private theorem abs_eval_selectionRemainder_le
    (i : Fin KA) (d q : Poly) (x : gameteSimplex KA KB)
    (hd : |eval x.val d| ≤ eval x.val q) :
    |eval x.val (selectionRemainder i d)| ≤ eval x.val q := by
  rw [eval_selectionRemainder, abs_mul]
  exact ((mul_le_mul_of_nonneg_right (abs_one_sub_twice_le_one
    (eval_margA_mem_unitInterval x i)) (abs_nonneg _)).trans_eq (one_mul _)).trans hd

theorem IsTwoLocusProcessLaw.fixedBFace_weight_first_order
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 ≤ θA) (hρ : 0 ≤ ρ) (hσ : |σ| < 2)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (b : Fin KB) :
    let y := margB (KA := KA) b
    let d := twoLocusMarkerLDPolynomial i₀ b
    let ell := 2 + θA + ρ
    let Δ := P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) -
      ∫ x : gameteSimplex KA KB, eval x.val y ∂ν
    |Δ - σ / ell * (∫ x : gameteSimplex KA KB, eval x.val d ∂ν)| ≤
      σ ^ 2 / (ell * (2 - |σ|)) *
        (∫ x : gameteSimplex KA KB, eval x.val (twoLocusHeterozygosityPolynomial y) ∂ν) := by
  let y := margB (KA := KA) b
  let d := twoLocusMarkerLDPolynomial i₀ b
  let q := twoLocusHeterozygosityPolynomial y
  let r := selectionRemainder i₀ d
  let ell := 2 + θA + ρ
  have hell : 0 < ell := by dsimp only [ell]; positivity
  have hgen := eval_twoLocusGenerator_margB_zero_mutation
    (θA := θA) (ρ := ρ) (πB := πB) (i₀ := i₀) (σ := σ) hπA b
  have hd := abs_eval_twoLocusMarkerLDPolynomial_le_margB_heterozygosity i₀ b
  have hdgen (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ d) =
        -ell * eval x.val d + σ * eval x.val r := by
    rw [eval_selectionRemainder]
    exact eval_twoLocusGenerator_markerLD_zero_B_mutation hπA hπB b x
  have hq0 (x : gameteSimplex KA KB) : 0 ≤ eval x.val q :=
    eval_heterozygosity_nonneg y x (eval_margB_mem_unitInterval x b)
  have hq (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ q) ≤ -(2 - |σ|) * eval x.val q :=
    eval_heterozygosity_generator_le y d x (eval_margB_mem_unitInterval x b)
      (hgen x) (hd x) (eval_twoLocusGenerator_margB_heterozygosity b x.val)
  have hE := measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedBFace (KA := KA) b)
  have hEnd := hP.eventually_eval_fixedB_indicator hθA hρ hπA0 hπB0 hπA hπB b
  have h := hP.fixation_weight_small_selection_remainder y d r (sub_pos.mpr hσ) hell
    hgen hdgen hq0 hq hd (fun x => abs_eval_selectionRemainder_le i₀ d q x (hd x)) _ hE hEnd
  simpa only [hP.polynomialMean_eq_initial] using h

theorem IsTwoLocusProcessLaw.favored_fixedAFace_weight_first_order
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hσ : |σ| < 2)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    let y := margA (KB := KB) i₀
    let q := twoLocusHeterozygosityPolynomial y
    let Δ := P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)) -
      ∫ x : gameteSimplex KA KB, eval x.val y ∂ν
    |Δ - σ / 2 * (∫ x : gameteSimplex KA KB, eval x.val q ∂ν)| ≤
      σ ^ 2 / (2 * (2 - |σ|)) * (∫ x : gameteSimplex KA KB, eval x.val q ∂ν) := by
  let y := margA (KB := KB) i₀
  let q := twoLocusHeterozygosityPolynomial y
  let r := selectionRemainder i₀ q
  have hgen (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ y) = σ * eval x.val q := by
    simpa only [y, q, eval_twoLocusHeterozygosityPolynomial, eq_self, ite_true] using
      eval_twoLocusGenerator_margA_zero_mutation (πA := πA) (ρ := ρ) (θB := θB)
        (i₀ := i₀) (σ := σ) hπB i₀ x
  have hq0 (x : gameteSimplex KA KB) : 0 ≤ eval x.val q :=
    eval_heterozygosity_nonneg y x (eval_margA_mem_unitInterval x i₀)
  have habs (x : gameteSimplex KA KB) : |eval x.val q| ≤ eval x.val q :=
    (abs_of_nonneg (hq0 x)).le
  have hQ := eval_twoLocusGenerator_margA_heterozygosity
    (θA := 0) (θB := θB) (ρ := ρ) (πA := πA) (πB := πB) (i₀ := i₀) (σ := σ) i₀
  have hdgen (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ q) =
        -(2 : ℝ) * eval x.val q + σ * eval x.val r := by
    rw [hQ, hgen x, eval_selectionRemainder]
    ring
  have hq (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ q) ≤ -(2 - |σ|) * eval x.val q :=
    eval_heterozygosity_generator_le y q x (eval_margA_mem_unitInterval x i₀)
      (hgen x) (habs x) (hQ x.val)
  have hE := measurableSet_twoLocusEventuallyInAlleleFace
    (isClosed_twoLocusFixedAFace (KB := KB) i₀)
  have hEnd := hP.eventually_eval_fixedA_indicator hθB hρ hπA0 hπB0 hπA hπB i₀
  have h := hP.fixation_weight_small_selection_remainder y q r (sub_pos.mpr hσ)
    (by norm_num : (0 : ℝ) < 2) hgen hdgen hq0 hq habs
    (fun x => abs_eval_selectionRemainder_le i₀ q q x (habs x)) _ hE hEnd
  simpa only [hP.polynomialMean_eq_initial] using h

private theorem hasDerivAt_zero_of_quadratic_bound (f : ℝ → ℝ) (d C : ℝ)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), |f s - f 0 - s * d| ≤ C * s ^ 2) : HasDerivAt f d 0 := by
  apply hasDerivAt_iff_isLittleO_nhds_zero.2
  apply Asymptotics.isLittleO_iff.2
  intro c hc
  let A := |C| + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hCA : C ≤ A := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < c / A := by
    have hmem : Iio (c / A) ∈ 𝓝 (|0| : ℝ) := Iio_mem_nhds (by
      rw [abs_zero]
      exact div_pos hc hA)
    exact continuous_abs.continuousAt hmem
  filter_upwards [h, hNear] with s hs hsNear
  have hmul : A * |s| ≤ c := by
    have hh := (lt_div_iff₀ hA).1 hsNear
    linarith only [hh, show A * |s| = |s| * A from mul_comm _ _]
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ C * s ^ 2 := hs
    _ ≤ A * s ^ 2 := mul_le_mul_of_nonneg_right hCA (sq_nonneg _)
    _ = (A * |s|) * |s| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ c * |s| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)

private theorem hasDerivAt_from_fixation_bound
    (f : ℝ → ℝ) (m d q ell : ℝ) (hq : 0 ≤ q) (hell : 0 < ell)
    (h0 : f 0 = m)
    (h : ∀ s : ℝ, |s| < 2 →
      |f s - m - s / ell * d| ≤ s ^ 2 / (ell * (2 - |s|)) * q) :
    HasDerivAt f (d / ell) 0 := by
  apply hasDerivAt_zero_of_quadratic_bound _ _ (q / ell)
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 1 := by
    have hmem : Iio (1 : ℝ) ∈ 𝓝 (|0| : ℝ) := Iio_mem_nhds (by norm_num)
    exact continuous_abs.continuousAt hmem
  filter_upwards [hNear] with s hs
  have hr := h s (hs.trans (by norm_num))
  have hden : ell ≤ ell * (2 - |s|) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 2 - |s| by linarith) hell.le
  rw [h0, show s * (d / ell) = s / ell * d by ring]
  calc
    _ ≤ _ := hr
    _ ≤ s ^ 2 / ell * q :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hell hden) hq
    _ = _ := by ring

theorem hasDerivAt_favored_fixedAFace_weight_zero
    (law : ℝ → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hLaw : ∀ s : ℝ, |s| < 2 → IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ s ν (law s))
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    HasDerivAt
      (fun s => (law s).real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)))
      ((∫ x : gameteSimplex KA KB,
        eval x.val (twoLocusHeterozygosityPolynomial (margA (KB := KB) i₀)) ∂ν) / 2) 0 := by
  let y := margA (KB := KB) i₀
  let q := ∫ x : gameteSimplex KA KB, eval x.val (twoLocusHeterozygosityPolynomial y) ∂ν
  have hq : 0 ≤ q :=
    integral_nonneg fun x => eval_heterozygosity_nonneg y x (eval_margA_mem_unitInterval x i₀)
  exact hasDerivAt_from_fixation_bound _ (∫ x : gameteSimplex KA KB, eval x.val y ∂ν)
    q q 2 hq (by norm_num)
    ((hLaw 0 (by norm_num)).neutral_fixedAFace_weight hθB hρ hπA0 hπB0 hπA hπB i₀)
    (fun s hs => (hLaw s hs).favored_fixedAFace_weight_first_order hθB hρ hs hπA0 hπB0 hπA hπB)

theorem hasDerivAt_fixedBFace_weight_zero
    (law : ℝ → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hLaw : ∀ s : ℝ, |s| < 2 → IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ s ν (law s))
    (hθA : 0 ≤ θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (b : Fin KB) :
    HasDerivAt
      (fun s => (law s).real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)))
      ((∫ x : gameteSimplex KA KB, eval x.val (twoLocusMarkerLDPolynomial i₀ b) ∂ν) /
        (2 + θA + ρ)) 0 := by
  let y := margB (KA := KA) b
  let q := ∫ x : gameteSimplex KA KB, eval x.val (twoLocusHeterozygosityPolynomial y) ∂ν
  have hq : 0 ≤ q :=
    integral_nonneg fun x => eval_heterozygosity_nonneg y x (eval_margB_mem_unitInterval x b)
  exact hasDerivAt_from_fixation_bound _ (∫ x : gameteSimplex KA KB, eval x.val y ∂ν)
    _ q _ hq (by positivity)
    ((hLaw 0 (by norm_num)).neutral_fixedBFace_weight hθA hρ hπA0 hπB0 hπA hπB b)
    (fun s hs => (hLaw s hs).fixedBFace_weight_first_order hθA hρ hs hπA0 hπB0 hπA hπB b)

end Rhone.Coalescent
