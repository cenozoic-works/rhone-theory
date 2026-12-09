/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Host-pathogen Red Queen cycling, evolutionary branching, and hologenome selection

Source: vanvalen1973_red_queen; geritz1998_branching; nowak2004_one_third. -/

@[expose] public section

open Filter
open scoped Topology

namespace Rhone.Dynamics.AdaptiveDynamics

section RedQueen

def matchingHostFit1 (sH y : ℝ) : ℝ := 1 - sH * y

def matchingHostFit2 (sH y : ℝ) : ℝ := 1 - sH * (1 - y)

def matchingPathogenFit1 (sP x : ℝ) : ℝ := sP * x

def matchingPathogenFit2 (sP x : ℝ) : ℝ := sP * (1 - x)

def redQueenHostRHS (sH x y : ℝ) : ℝ := x * (1 - x) * sH * (1 - 2 * y)

def redQueenPathogenRHS (sP x y : ℝ) : ℝ := y * (1 - y) * sP * (2 * x - 1)

theorem redQueenHostRHS_eq_replicator (sH x y : ℝ) :
    redQueenHostRHS sH x y =
      x * (1 - x) * (matchingHostFit1 sH y - matchingHostFit2 sH y) := by
  unfold redQueenHostRHS matchingHostFit1 matchingHostFit2
  ring

theorem redQueenPathogenRHS_eq_replicator (sP x y : ℝ) :
    redQueenPathogenRHS sP x y =
      y * (1 - y) * (matchingPathogenFit1 sP x - matchingPathogenFit2 sP x) := by
  unfold redQueenPathogenRHS matchingPathogenFit1 matchingPathogenFit2
  ring

theorem redQueen_unique_interior_eq {sH sP x y : ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (redQueenHostRHS sH x y = 0 ∧ redQueenPathogenRHS sP x y = 0) ↔
      x = 1 / 2 ∧ y = 1 / 2 := by
  unfold redQueenHostRHS redQueenPathogenRHS
  constructor
  · rintro ⟨h1, h2⟩
    have hxpos : 0 < x * (1 - x) * sH := by
      have : 0 < 1 - x := by linarith
      positivity
    have hypos : 0 < y * (1 - y) * sP := by
      have : 0 < 1 - y := by linarith
      positivity
    have h1' : 1 - 2 * y = 0 := (mul_eq_zero.mp h1).resolve_left hxpos.ne'
    have h2' : 2 * x - 1 = 0 := (mul_eq_zero.mp h2).resolve_left hypos.ne'
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

noncomputable def redQueenHamiltonian (sH sP x y : ℝ) : ℝ :=
  -sP * (Real.log x + Real.log (1 - x)) - sH * (Real.log y + Real.log (1 - y))

noncomputable def redQueenHamiltonianMin (sH sP : ℝ) : ℝ :=
  2 * (sP + sH) * Real.log 2

private lemma log_half_eq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

theorem redQueenHamiltonian_half (sH sP : ℝ) :
    redQueenHamiltonian sH sP (1 / 2) (1 / 2) = redQueenHamiltonianMin sH sP := by
  unfold redQueenHamiltonian redQueenHamiltonianMin
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [hhalf, log_half_eq]
  ring

private lemma neg_log_prod_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * Real.log 2 ≤ -(Real.log u + Real.log (1 - u)) := by
  have h1u : 0 < 1 - u := by linarith
  have hprod_pos : 0 < u * (1 - u) := mul_pos hu0 h1u
  have hprod_le : u * (1 - u) ≤ (1 / 2 : ℝ) * (1 / 2) := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hlog : Real.log (u * (1 - u)) ≤ Real.log ((1 / 2 : ℝ) * (1 / 2)) :=
    Real.log_le_log hprod_pos hprod_le
  rw [Real.log_mul hu0.ne' h1u.ne', Real.log_mul (by norm_num) (by norm_num), log_half_eq] at hlog
  linarith

private lemma neg_log_prod_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hne : u ≠ 1 / 2) :
    2 * Real.log 2 < -(Real.log u + Real.log (1 - u)) := by
  have h1u : 0 < 1 - u := by linarith
  have hprod_pos : 0 < u * (1 - u) := mul_pos hu0 h1u
  have hsq : 0 < (u - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod_lt : u * (1 - u) < (1 / 2 : ℝ) * (1 / 2) := by nlinarith
  have hlog : Real.log (u * (1 - u)) < Real.log ((1 / 2 : ℝ) * (1 / 2)) :=
    Real.log_lt_log hprod_pos hprod_lt
  rw [Real.log_mul hu0.ne' h1u.ne', Real.log_mul (by norm_num) (by norm_num), log_half_eq] at hlog
  linarith

theorem redQueenHamiltonian_ge_min {sH sP x y : ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    redQueenHamiltonianMin sH sP ≤ redQueenHamiltonian sH sP x y := by
  unfold redQueenHamiltonian redQueenHamiltonianMin
  have hx := neg_log_prod_ge hx0 hx1
  have hy := neg_log_prod_ge hy0 hy1
  nlinarith

theorem redQueenHamiltonian_gt_min_of_ne {sH sP x y : ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hne : ¬(x = 1 / 2 ∧ y = 1 / 2)) :
    redQueenHamiltonianMin sH sP < redQueenHamiltonian sH sP x y := by
  unfold redQueenHamiltonian redQueenHamiltonianMin
  rcases not_and_or.mp hne with hxne | hyne
  · have hx := neg_log_prod_gt hx0 hx1 hxne
    have hy := neg_log_prod_ge hy0 hy1
    nlinarith
  · have hx := neg_log_prod_ge hx0 hx1
    have hy := neg_log_prod_gt hy0 hy1 hyne
    nlinarith

theorem redQueenHamiltonian_eq_min_iff {sH sP x y : ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    redQueenHamiltonian sH sP x y = redQueenHamiltonianMin sH sP ↔
      x = 1 / 2 ∧ y = 1 / 2 := by
  constructor
  · intro heq
    by_contra hne
    have hgt := redQueenHamiltonian_gt_min_of_ne hsH hsP hx0 hx1 hy0 hy1 hne
    linarith
  · rintro ⟨rfl, rfl⟩
    exact redQueenHamiltonian_half sH sP

noncomputable def logit (x : ℝ) : ℝ := Real.log (x / (1 - x))

noncomputable def redQueenLogitHamiltonian (sH sP u v : ℝ) : ℝ :=
  sP * (2 * Real.log (1 + Real.exp u) - u) + sH * (2 * Real.log (1 + Real.exp v) - v)

private lemma hasDerivAt_logitPotential (w : ℝ) :
    HasDerivAt (fun w' => 2 * Real.log (1 + Real.exp w') - w')
      (2 * (Real.exp w / (1 + Real.exp w)) - 1) w := by
  have h1 : HasDerivAt (fun w' => 1 + Real.exp w') (Real.exp w) w :=
    (Real.hasDerivAt_exp w).const_add 1
  have hpos : 1 + Real.exp w ≠ 0 := by positivity
  exact ((h1.log hpos).const_mul 2).sub (hasDerivAt_id w)

theorem hasDerivAt_redQueenLogitHamiltonian_u (sH sP u v : ℝ) :
    HasDerivAt (fun u' => redQueenLogitHamiltonian sH sP u' v)
      (sP * (2 * (Real.exp u / (1 + Real.exp u)) - 1)) u := by
  unfold redQueenLogitHamiltonian
  exact ((hasDerivAt_logitPotential u).const_mul sP).add_const
    (sH * (2 * Real.log (1 + Real.exp v) - v))

theorem hasDerivAt_redQueenLogitHamiltonian_v (sH sP u v : ℝ) :
    HasDerivAt (fun v' => redQueenLogitHamiltonian sH sP u v')
      (sH * (2 * (Real.exp v / (1 + Real.exp v)) - 1)) v := by
  unfold redQueenLogitHamiltonian
  exact ((hasDerivAt_logitPotential v).const_mul sH).const_add
    (sP * (2 * Real.log (1 + Real.exp u) - u))

def IsRedQueenSolution (sH sP : ℝ) (x y : ℝ → ℝ) : Prop :=
  (∀ t, 0 < x t ∧ x t < 1) ∧
    (∀ t, 0 < y t ∧ y t < 1) ∧
    (∀ t, HasDerivAt x (redQueenHostRHS sH (x t) (y t)) t) ∧
    (∀ t, HasDerivAt y (redQueenPathogenRHS sP (x t) (y t)) t)

theorem hasDerivAt_redQueenHamiltonian_eq_zero {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsol : IsRedQueenSolution sH sP x y) (t : ℝ) :
    HasDerivAt (fun τ => redQueenHamiltonian sH sP (x τ) (y τ)) 0 t := by
  have hx0 : x t ≠ 0 := (hsol.1 t).1.ne'
  have hx1 : 1 - x t ≠ 0 := (sub_pos.mpr (hsol.1 t).2).ne'
  have hy0 : y t ≠ 0 := (hsol.2.1 t).1.ne'
  have hy1 : 1 - y t ≠ 0 := (sub_pos.mpr (hsol.2.1 t).2).ne'
  have hdx := hsol.2.2.1 t
  have hdy := hsol.2.2.2 t
  have h1 : HasDerivAt (fun τ => Real.log (x τ) + Real.log (1 - x τ))
      (redQueenHostRHS sH (x t) (y t) / x t +
        -(redQueenHostRHS sH (x t) (y t)) / (1 - x t)) t :=
    (hdx.log hx0).add ((hdx.const_sub 1).log hx1)
  have h2 : HasDerivAt (fun τ => Real.log (y τ) + Real.log (1 - y τ))
      (redQueenPathogenRHS sP (x t) (y t) / y t +
        -(redQueenPathogenRHS sP (x t) (y t)) / (1 - y t)) t :=
    (hdy.log hy0).add ((hdy.const_sub 1).log hy1)
  have h3 := (h1.const_mul (-sP)).sub (h2.const_mul sH)
  unfold redQueenHamiltonian
  convert h3 using 1
  unfold redQueenHostRHS redQueenPathogenRHS
  field_simp
  ring

theorem redQueenHamiltonian_conserved {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsol : IsRedQueenSolution sH sP x y) (t : ℝ) :
    redQueenHamiltonian sH sP (x t) (y t) = redQueenHamiltonian sH sP (x 0) (y 0) := by
  have hdiff : Differentiable ℝ (fun τ => redQueenHamiltonian sH sP (x τ) (y τ)) :=
    fun τ => (hasDerivAt_redQueenHamiltonian_eq_zero hsol τ).differentiableAt
  have hderiv : ∀ τ, deriv (fun τ' => redQueenHamiltonian sH sP (x τ') (y τ')) τ = 0 :=
    fun τ => (hasDerivAt_redQueenHamiltonian_eq_zero hsol τ).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

theorem hasDerivAt_logit_host {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsol : IsRedQueenSolution sH sP x y) (t : ℝ) :
    HasDerivAt (fun τ => logit (x τ)) (sH * (1 - 2 * y t)) t := by
  have hx0 : x t ≠ 0 := (hsol.1 t).1.ne'
  have hx1 : 1 - x t ≠ 0 := (sub_pos.mpr (hsol.1 t).2).ne'
  have hdx := hsol.2.2.1 t
  have hdiv := hdx.div (hdx.const_sub 1) hx1
  have hlog := hdiv.log (div_ne_zero hx0 hx1)
  unfold logit
  convert hlog using 1
  unfold redQueenHostRHS
  simp only [Pi.div_apply]
  field_simp
  ring

theorem hasDerivAt_logit_pathogen {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsol : IsRedQueenSolution sH sP x y) (t : ℝ) :
    HasDerivAt (fun τ => logit (y τ)) (sP * (2 * x t - 1)) t := by
  have hy0 : y t ≠ 0 := (hsol.2.1 t).1.ne'
  have hy1 : 1 - y t ≠ 0 := (sub_pos.mpr (hsol.2.1 t).2).ne'
  have hdy := hsol.2.2.2 t
  have hdiv := hdy.div (hdy.const_sub 1) hy1
  have hlog := hdiv.log (div_ne_zero hy0 hy1)
  unfold logit
  convert hlog using 1
  unfold redQueenPathogenRHS
  simp only [Pi.div_apply]
  field_simp
  ring

theorem redQueen_bounded_away_from_boundary {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP) (hsol : IsRedQueenSolution sH sP x y) :
    ∃ ε > 0, ∀ t, ε ≤ x t ∧ x t ≤ 1 - ε ∧ ε ≤ y t ∧ y t ≤ 1 - ε := by
  set H0 := redQueenHamiltonian sH sP (x 0) (y 0)
  refine ⟨min (Real.exp (-(H0 / sP))) (Real.exp (-(H0 / sH))), by positivity, fun t => ?_⟩
  have hcons : redQueenHamiltonian sH sP (x t) (y t) = H0 :=
    redQueenHamiltonian_conserved hsol t
  have hx0 : 0 < x t := (hsol.1 t).1
  have hx1 : x t < 1 := (hsol.1 t).2
  have hy0 : 0 < y t := (hsol.2.1 t).1
  have hy1 : y t < 1 := (hsol.2.1 t).2
  have h1x : 0 < 1 - x t := sub_pos.mpr hx1
  have h1y : 0 < 1 - y t := sub_pos.mpr hy1
  have hlx : Real.log (x t) < 0 := Real.log_neg hx0 hx1
  have hl1x : Real.log (1 - x t) < 0 := Real.log_neg h1x (by linarith)
  have hly : Real.log (y t) < 0 := Real.log_neg hy0 hy1
  have hl1y : Real.log (1 - y t) < 0 := Real.log_neg h1y (by linarith)
  have hH_def :
      -sP * (Real.log (x t) + Real.log (1 - x t)) -
        sH * (Real.log (y t) + Real.log (1 - y t)) = H0 := hcons
  have hx_sum : -(Real.log (x t) + Real.log (1 - x t)) ≤ H0 / sP := by
    rw [le_div_iff₀ hsP]
    nlinarith
  have hy_sum : -(Real.log (y t) + Real.log (1 - y t)) ≤ H0 / sH := by
    rw [le_div_iff₀ hsH]
    nlinarith
  have hx_lb : Real.exp (-(H0 / sP)) ≤ x t := by
    rw [← Real.exp_log hx0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hx_ub : Real.exp (-(H0 / sP)) ≤ 1 - x t := by
    rw [← Real.exp_log h1x]
    exact Real.exp_le_exp.mpr (by linarith)
  have hy_lb : Real.exp (-(H0 / sH)) ≤ y t := by
    rw [← Real.exp_log hy0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hy_ub : Real.exp (-(H0 / sH)) ≤ 1 - y t := by
    rw [← Real.exp_log h1y]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨le_trans (min_le_left _ _) hx_lb, ?_, le_trans (min_le_right _ _) hy_lb, ?_⟩
  · have := min_le_left (Real.exp (-(H0 / sP))) (Real.exp (-(H0 / sH)))
    linarith
  · have := min_le_right (Real.exp (-(H0 / sP))) (Real.exp (-(H0 / sH)))
    linarith

theorem redQueen_perpetual_cycling_no_convergence {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP) (hsol : IsRedQueenSolution sH sP x y)
    (hne : ¬(x 0 = 1 / 2 ∧ y 0 = 1 / 2)) :
    ¬(Filter.Tendsto x Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto y Filter.atTop (nhds (1 / 2))) := by
  rintro ⟨hx, hy⟩
  have h1x : Filter.Tendsto (fun t => 1 - x t) Filter.atTop (nhds (1 - 1 / 2)) :=
    tendsto_const_nhds.sub hx
  have h1y : Filter.Tendsto (fun t => 1 - y t) Filter.atTop (nhds (1 - 1 / 2)) :=
    tendsto_const_nhds.sub hy
  have hlx : Filter.Tendsto (fun t => Real.log (x t)) Filter.atTop (nhds (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hx
  have hl1x : Filter.Tendsto (fun t => Real.log (1 - x t)) Filter.atTop
      (nhds (Real.log (1 - 1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp h1x
  have hly : Filter.Tendsto (fun t => Real.log (y t)) Filter.atTop (nhds (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hy
  have hl1y : Filter.Tendsto (fun t => Real.log (1 - y t)) Filter.atTop
      (nhds (Real.log (1 - 1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp h1y
  have hH_lim : Filter.Tendsto (fun t => redQueenHamiltonian sH sP (x t) (y t))
      Filter.atTop (nhds (redQueenHamiltonian sH sP (1 / 2) (1 / 2))) := by
    unfold redQueenHamiltonian
    exact ((hlx.add hl1x).const_mul (-sP)).sub ((hly.add hl1y).const_mul sH)
  have hH_const : Filter.Tendsto (fun t => redQueenHamiltonian sH sP (x t) (y t))
      Filter.atTop (nhds (redQueenHamiltonian sH sP (x 0) (y 0))) := by
    have heq : (fun t => redQueenHamiltonian sH sP (x t) (y t)) =
        fun _ => redQueenHamiltonian sH sP (x 0) (y 0) :=
      funext (redQueenHamiltonian_conserved hsol)
    rw [heq]
    exact tendsto_const_nhds
  have heq_min :
      redQueenHamiltonian sH sP (x 0) (y 0) = redQueenHamiltonianMin sH sP := by
    rw [← redQueenHamiltonian_half sH sP]
    exact tendsto_nhds_unique hH_const hH_lim
  have hgt := redQueenHamiltonian_gt_min_of_ne hsH hsP
    (hsol.1 0).1 (hsol.1 0).2 (hsol.2.1 0).1 (hsol.2.1 0).2 hne
  linarith

private lemma limit_deriv_eq_zero {f f' : ℝ → ℝ} {L D : ℝ}
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t)
    (hf : Filter.Tendsto f Filter.atTop (nhds L))
    (hf' : Filter.Tendsto f' Filter.atTop (nhds D)) : D = 0 := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt
  have hmvt : ∀ t : ℝ, ∃ ξ ∈ Set.Ioo t (t + 1), f' ξ = f (t + 1) - f t := by
    intro t
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + 1)
      hcont.continuousOn (fun u _ => hf_deriv u)
    refine ⟨ξ, hξ, ?_⟩
    have h1 : (t + 1) - t = 1 := by ring
    rw [h1, div_one] at heq
    exact heq
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_top : Filter.Tendsto ξ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => le_of_lt (hξ_mem t).1) Filter.tendsto_id
  have hlim1 : Filter.Tendsto (fun t => f' (ξ t)) Filter.atTop (nhds D) :=
    hf'.comp hξ_top
  have hshift : Filter.Tendsto (fun t : ℝ => t + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id
  have hlim2 : Filter.Tendsto (fun t : ℝ => f (t + 1) - f t) Filter.atTop (nhds 0) := by
    have hsub := (hf.comp hshift).sub hf
    rw [sub_self] at hsub
    exact hsub
  have hfun : (fun t => f' (ξ t)) = fun t => f (t + 1) - f t := funext hξ_eq
  rw [hfun] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

theorem redQueen_no_convergence_to_any_point {sH sP : ℝ} {x y : ℝ → ℝ}
    (hsH : 0 < sH) (hsP : 0 < sP) (hsol : IsRedQueenSolution sH sP x y)
    (hne : ¬(x 0 = 1 / 2 ∧ y 0 = 1 / 2)) (xInf yInf : ℝ) :
    ¬(Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      Filter.Tendsto y Filter.atTop (nhds yInf)) := by
  rintro ⟨hx, hy⟩
  obtain ⟨ε, hε, hbdd⟩ := redQueen_bounded_away_from_boundary hsH hsP hsol
  have hx_ge : ε ≤ xInf := ge_of_tendsto hx (Filter.Eventually.of_forall fun t => (hbdd t).1)
  have hx_le : xInf ≤ 1 - ε :=
    le_of_tendsto hx (Filter.Eventually.of_forall fun t => (hbdd t).2.1)
  have hy_ge : ε ≤ yInf :=
    ge_of_tendsto hy (Filter.Eventually.of_forall fun t => (hbdd t).2.2.1)
  have hy_le : yInf ≤ 1 - ε :=
    le_of_tendsto hy (Filter.Eventually.of_forall fun t => (hbdd t).2.2.2)
  have hx0 : 0 < xInf := by linarith
  have hx1 : xInf < 1 := by linarith
  have hy0 : 0 < yInf := by linarith
  have hy1 : yInf < 1 := by linarith
  have hdx_lim : Filter.Tendsto (fun t => redQueenHostRHS sH (x t) (y t))
      Filter.atTop (nhds (redQueenHostRHS sH xInf yInf)) := by
    unfold redQueenHostRHS
    exact (((hx.mul (tendsto_const_nhds.sub hx)).mul tendsto_const_nhds).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hy)))
  have hdy_lim : Filter.Tendsto (fun t => redQueenPathogenRHS sP (x t) (y t))
      Filter.atTop (nhds (redQueenPathogenRHS sP xInf yInf)) := by
    unfold redQueenPathogenRHS
    exact (((hy.mul (tendsto_const_nhds.sub hy)).mul tendsto_const_nhds).mul
      ((tendsto_const_nhds.mul hx).sub tendsto_const_nhds))
  have hH_zero : redQueenHostRHS sH xInf yInf = 0 :=
    limit_deriv_eq_zero hsol.2.2.1 hx hdx_lim
  have hP_zero : redQueenPathogenRHS sP xInf yInf = 0 :=
    limit_deriv_eq_zero hsol.2.2.2 hy hdy_lim
  obtain ⟨rfl, rfl⟩ :=
    (redQueen_unique_interior_eq hsH hsP hx0 hx1 hy0 hy1).mp ⟨hH_zero, hP_zero⟩
  exact redQueen_perpetual_cycling_no_convergence hsH hsP hsol hne ⟨hx, hy⟩

end RedQueen

section AdaptiveDynamics

def IsInvasionFitness (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, s x x = 0

noncomputable def selGrad (s : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => s x y) x

def IsSingularStrategy (s : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  selGrad s xStar = 0

def IsConvergenceStable (s : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsSingularStrategy s xStar ∧
    ∃ δ > 0, ∀ x, 0 < |x - xStar| → |x - xStar| < δ → 0 < (xStar - x) * selGrad s x

def IsLocalESS (s : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  ∃ δ > 0, ∀ y, 0 < |y - xStar| → |y - xStar| < δ → s xStar y < 0

def IsBidirectionallyInvadable (s : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  ∃ δ > 0, ∀ y, 0 < |y - xStar| → |y - xStar| < δ → 0 < s xStar y

def IsBranchingPoint (s : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsConvergenceStable s xStar ∧ IsBidirectionallyInvadable s xStar

def MutuallyInvasible (s : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : Prop :=
  0 < s x₁ x₂ ∧ 0 < s x₂ x₁

private theorem eventually_mul_pos_of_hasDerivAt_pos (g : ℝ → ℝ) {x₀ d : ℝ}
    (hg0 : g x₀ = 0) (hd : HasDerivAt g d x₀) (hpos : 0 < d) :
    ∃ δ > 0, ∀ x, 0 < |x - x₀| → |x - x₀| < δ → 0 < (x - x₀) * g x := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have hne : x ≠ x₀ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hx0
    exact lt_irrefl 0 hx0
  have hdist : dist x x₀ < δ := by
    rwa [Real.dist_eq]
  have hsl : 0 < slope g x₀ x := h hdist hne
  rw [slope_def_field, hg0, sub_zero] at hsl
  have hsq : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hmul : 0 < g x / (x - x₀) * (x - x₀) ^ 2 := mul_pos hsl hsq
  have heq : g x / (x - x₀) * (x - x₀) ^ 2 = (x - x₀) * g x := by
    field_simp [sub_ne_zero.mpr hne]
  linarith

private theorem eventually_pos_of_second_deriv_pos (f f' : ℝ → ℝ) {x₀ c r : ℝ}
    (hf0 : f x₀ = 0) (hr : 0 < r)
    (hf' : ∀ y, |y - x₀| < r → HasDerivAt f (f' y) y)
    (hf'0 : f' x₀ = 0) (hf'' : HasDerivAt f' c x₀) (hc : 0 < c) :
    ∃ δ > 0, ∀ y, 0 < |y - x₀| → |y - x₀| < δ → 0 < f y := by
  rcases eventually_mul_pos_of_hasDerivAt_pos f' hf'0 hf'' hc with ⟨δ₁, hδ₁, hsign⟩
  refine ⟨min r δ₁, lt_min hr hδ₁, fun y hy0 hyδ => ?_⟩
  have hyr : |y - x₀| < r := lt_of_lt_of_le hyδ (min_le_left r δ₁)
  have hyδ₁ : |y - x₀| < δ₁ := lt_of_lt_of_le hyδ (min_le_right r δ₁)
  have hne : y ≠ x₀ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hy0
    exact lt_irrefl 0 hy0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn f (Set.Icc y x₀) := by
      intro z hz
      have hzr : |z - x₀| < r := by
        rw [abs_lt] at hyr ⊢
        constructor <;> linarith [hz.1, hz.2]
      exact (hf' z hzr).continuousAt.continuousWithinAt
    have hder : ∀ z ∈ Set.Ioo y x₀, HasDerivAt f (f' z) z := by
      intro z hz
      have hzr : |z - x₀| < r := by
        rw [abs_lt] at hyr ⊢
        constructor <;> linarith [hz.1, hz.2]
      exact hf' z hzr
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont hder with ⟨z, hz, heq⟩
    have hz0 : 0 < |z - x₀| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hz.2))
    have hzδ₁ : |z - x₀| < δ₁ := by
      rw [abs_lt] at hyδ₁ ⊢
      constructor <;> linarith [hz.1, hz.2]
    have hzs : 0 < (z - x₀) * f' z := hsign z hz0 hzδ₁
    have hf'neg : f' z < 0 := by nlinarith [hz.2]
    rw [heq, hf0, zero_sub] at hf'neg
    have hpos : 0 < x₀ - y := sub_pos.mpr hlt
    have hneg : -f y < 0 := (div_neg_iff.mp hf'neg).resolve_left (fun h => by linarith [h.2]) |>.1
    linarith
  · have hcont : ContinuousOn f (Set.Icc x₀ y) := by
      intro z hz
      have hzr : |z - x₀| < r := by
        rw [abs_lt] at hyr ⊢
        constructor <;> linarith [hz.1, hz.2]
      exact (hf' z hzr).continuousAt.continuousWithinAt
    have hder : ∀ z ∈ Set.Ioo x₀ y, HasDerivAt f (f' z) z := by
      intro z hz
      have hzr : |z - x₀| < r := by
        rw [abs_lt] at hyr ⊢
        constructor <;> linarith [hz.1, hz.2]
      exact hf' z hzr
    rcases exists_hasDerivAt_eq_slope f f' hgt hcont hder with ⟨z, hz, heq⟩
    have hz0 : 0 < |z - x₀| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hz.1))
    have hzδ₁ : |z - x₀| < δ₁ := by
      rw [abs_lt] at hyδ₁ ⊢
      constructor <;> linarith [hz.1, hz.2]
    have hzs : 0 < (z - x₀) * f' z := hsign z hz0 hzδ₁
    have hf'pos : 0 < f' z := by nlinarith [hz.1]
    rw [heq, hf0, sub_zero] at hf'pos
    have hpos : 0 < y - x₀ := sub_pos.mpr hgt
    exact (div_pos_iff.mp hf'pos).resolve_right (fun h => by linarith [h.2]) |>.1

theorem isConvergenceStable_of_hasDerivAt_selGrad_neg {s : ℝ → ℝ → ℝ} {xStar D' : ℝ}
    (hsing : IsSingularStrategy s xStar)
    (hD : HasDerivAt (selGrad s) D' xStar)
    (hneg : D' < 0) :
    IsConvergenceStable s xStar := by
  refine ⟨hsing, ?_⟩
  have hneg_g : (fun x => -selGrad s x) xStar = 0 := neg_eq_zero.mpr hsing
  have hD' : HasDerivAt (fun x => -selGrad s x) (-D') xStar := hD.neg
  rcases eventually_mul_pos_of_hasDerivAt_pos (fun x => -selGrad s x) hneg_g hD'
    (neg_pos.mpr hneg) with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have h1 := h x hx0 hxδ
  linarith

theorem geritzMetz_invadable_of_syy_pos {s : ℝ → ℝ → ℝ} {xStar syy r : ℝ} {f' : ℝ → ℝ}
    (h0 : s xStar xStar = 0) (hr : 0 < r)
    (hf' : ∀ y, |y - xStar| < r → HasDerivAt (fun z => s xStar z) (f' y) y)
    (hf'0 : f' xStar = 0) (hf'' : HasDerivAt f' syy xStar)
    (hsyy : 0 < syy) :
    IsBidirectionallyInvadable s xStar :=
  eventually_pos_of_second_deriv_pos (fun z => s xStar z) f' h0 hr hf' hf'0 hf'' hsyy

theorem geritzMetz_ess_of_syy_neg {s : ℝ → ℝ → ℝ} {xStar syy r : ℝ} {f' : ℝ → ℝ}
    (h0 : s xStar xStar = 0) (hr : 0 < r)
    (hf' : ∀ y, |y - xStar| < r → HasDerivAt (fun z => s xStar z) (f' y) y)
    (hf'0 : f' xStar = 0) (hf'' : HasDerivAt f' syy xStar)
    (hsyy : syy < 0) :
    IsLocalESS s xStar := by
  have hneg0 : (fun z => -s xStar z) xStar = 0 := by simp [h0]
  have hneg' : ∀ y, |y - xStar| < r → HasDerivAt (fun z => -s xStar z) (-f' y) y :=
    fun y hy => (hf' y hy).neg
  have hneg'0 : (fun y => -f' y) xStar = 0 := by simp [hf'0]
  have hneg'' : HasDerivAt (fun y => -f' y) (-syy) xStar := hf''.neg
  rcases eventually_pos_of_second_deriv_pos (fun z => -s xStar z) (fun y => -f' y)
    hneg0 hr hneg' hneg'0 hneg'' (neg_pos.mpr hsyy) with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun y hy0 hyδ => neg_pos.mp (h y hy0 hyδ)⟩

theorem geritzMetz_ess_vs_branching {s : ℝ → ℝ → ℝ} {xStar syy r : ℝ} {f' : ℝ → ℝ}
    (h0 : s xStar xStar = 0) (hr : 0 < r)
    (hf' : ∀ y, |y - xStar| < r → HasDerivAt (fun z => s xStar z) (f' y) y)
    (hf'0 : f' xStar = 0) (hf'' : HasDerivAt f' syy xStar) :
    (syy < 0 → IsLocalESS s xStar) ∧
      (0 < syy → IsBidirectionallyInvadable s xStar ∧
        (IsConvergenceStable s xStar → IsBranchingPoint s xStar)) := by
  refine ⟨fun hneg => geritzMetz_ess_of_syy_neg h0 hr hf' hf'0 hf'' hneg, fun hpos => ?_⟩
  have hinv := geritzMetz_invadable_of_syy_pos h0 hr hf' hf'0 hf'' hpos
  exact ⟨hinv, fun hcs => ⟨hcs, hinv⟩⟩

theorem localESS_not_branching {s : ℝ → ℝ → ℝ} {xStar : ℝ}
    (hess : IsLocalESS s xStar) :
    ¬IsBranchingPoint s xStar := by
  intro ⟨_, δ₂, hδ₂, hinv⟩
  rcases hess with ⟨δ₁, hδ₁, hless⟩
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set y := xStar + δ / 2
  have hy0 : 0 < |y - xStar| := by
    have : y - xStar = δ / 2 := by ring
    rw [this, abs_of_pos (half_pos hδ)]
    exact half_pos hδ
  have hy1 : |y - xStar| < δ₁ := by
    have : y - xStar = δ / 2 := by ring
    rw [this, abs_of_pos (half_pos hδ)]
    linarith [min_le_left δ₁ δ₂]
  have hy2 : |y - xStar| < δ₂ := by
    have : y - xStar = δ / 2 := by ring
    rw [this, abs_of_pos (half_pos hδ)]
    linarith [min_le_right δ₁ δ₂]
  linarith [hless y hy0 hy1, hinv y hy0 hy2]

structure SingularSecondOrder (s : ℝ → ℝ → ℝ) (xStar sxx sxy syy : ℝ) where
  diag_zero : ∀ x, s x x = 0
  selGrad_zero : selGrad s xStar = 0
  selGrad_deriv : HasDerivAt (selGrad s) (sxy + syy) xStar
  dir_hasDeriv : ∀ a b : ℝ, ∃ r > 0, ∃ g' : ℝ → ℝ,
    (∀ t, |t| < r → HasDerivAt (fun u => s (xStar + a * u) (xStar + b * u)) (g' t) t) ∧
    g' 0 = 0 ∧
    HasDerivAt g' (sxx * a ^ 2 + 2 * sxy * a * b + syy * b ^ 2) 0

theorem geritzMetz_diagonal_identity {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) :
    sxx + 2 * sxy + syy = 0 := by
  rcases h.dir_hasDeriv 1 1 with ⟨r, hr, g', hg', _, hg''⟩
  have hconst : (fun u => s (xStar + 1 * u) (xStar + 1 * u)) = fun _ => (0 : ℝ) := by
    funext u
    exact h.diag_zero (xStar + 1 * u)
  have hg'_zero : ∀ t, |t| < r → g' t = 0 := by
    intro t ht
    have h1 := hg' t ht
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const t (0 : ℝ))
  have hev : g' =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    exact hg'_zero t ht
  have h0 : HasDerivAt g' 0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := hg''.unique h0
  linarith

theorem geritzMetz_selGrad_deriv_eq {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) :
    HasDerivAt (selGrad s) ((syy - sxx) / 2) xStar := by
  have hd := geritzMetz_diagonal_identity h
  have heq : sxy + syy = (syy - sxx) / 2 := by linarith
  rw [← heq]
  exact h.selGrad_deriv

theorem geritzMetz_convergenceStable_of_syy_lt_sxx {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) (hlt : syy < sxx) :
    IsConvergenceStable s xStar :=
  isConvergenceStable_of_hasDerivAt_selGrad_neg h.selGrad_zero
    (geritzMetz_selGrad_deriv_eq h) (by linarith)

theorem geritzMetz_pip_quadratic_factor {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) (a b : ℝ) :
    sxx * a ^ 2 + 2 * sxy * a * b + syy * b ^ 2 = (b - a) * (syy * b - sxx * a) := by
  have hd := geritzMetz_diagonal_identity h
  linear_combination a * b * hd

private theorem directional_pos_of_quad_pos {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy a b : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy)
    (hpos : 0 < (b - a) * (syy * b - sxx * a)) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → 0 < s (xStar + a * ε) (xStar + b * ε) := by
  rcases h.dir_hasDeriv a b with ⟨r, hr, g', hg', hg'0, hg''⟩
  have hfac := geritzMetz_pip_quadratic_factor h a b
  rw [hfac] at hg''
  have hf0 : (fun u => s (xStar + a * u) (xStar + b * u)) 0 = 0 := by
    simpa using h.diag_zero xStar
  have hg'_sub : ∀ t, |t - 0| < r →
      HasDerivAt (fun u => s (xStar + a * u) (xStar + b * u)) (g' t) t := by
    intro t ht
    rw [sub_zero] at ht
    exact hg' t ht
  rcases eventually_pos_of_second_deriv_pos (fun u => s (xStar + a * u) (xStar + b * u)) g'
    hf0 hr hg'_sub hg'0 hg'' hpos with ⟨δ, hδ, hgt⟩
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  have h1 : 0 < |ε - 0| := by rwa [sub_zero, abs_of_pos hε0]
  have h2 : |ε - 0| < δ := by rwa [sub_zero, abs_of_pos hε0]
  exact hgt ε h1 h2

theorem geritzMetz_mutual_invasibility_of_sum_pos {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) (hsum : 0 < sxx + syy) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → MutuallyInvasible s (xStar - ε) (xStar + ε) := by
  have h1 : 0 < (1 - (-1 : ℝ)) * (syy * 1 - sxx * (-1)) := by linarith
  have h2 : 0 < (-1 - (1 : ℝ)) * (syy * (-1) - sxx * 1) := by linarith
  rcases directional_pos_of_quad_pos h h1 with ⟨δ₁, hδ₁, hp₁⟩
  rcases directional_pos_of_quad_pos h h2 with ⟨δ₂, hδ₂, hp₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεδ => ⟨?_, ?_⟩⟩
  · have hlt := hp₁ ε hε0 (lt_of_lt_of_le hεδ (min_le_left δ₁ δ₂))
    simpa [sub_eq_add_neg] using hlt
  · have hlt := hp₂ ε hε0 (lt_of_lt_of_le hεδ (min_le_right δ₁ δ₂))
    simpa [sub_eq_add_neg] using hlt

theorem geritzMetz_mutual_invasibility_near_branching {s : ℝ → ℝ → ℝ} {xStar sxx sxy syy : ℝ}
    (h : SingularSecondOrder s xStar sxx sxy syy) (hsyy : 0 < syy) (hcs : syy < sxx) :
    IsBranchingPoint s xStar ∧
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ → MutuallyInvasible s (xStar - ε) (xStar + ε)) ∧
      (∀ a b : ℝ, a < 0 → 0 < b →
        ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → MutuallyInvasible s (xStar + a * ε) (xStar + b * ε)) := by
  have hconv : IsConvergenceStable s xStar := geritzMetz_convergenceStable_of_syy_lt_sxx h hcs
  have hinv : IsBidirectionallyInvadable s xStar := by
    rcases h.dir_hasDeriv 0 1 with ⟨r, hr, g', hg', hg'0, hg''⟩
    have hq : sxx * (0 : ℝ) ^ 2 + 2 * sxy * 0 * 1 + syy * 1 ^ 2 = syy := by ring
    rw [hq] at hg''
    have hf0 : (fun u => s (xStar + 0 * u) (xStar + 1 * u)) 0 = 0 := by
      simpa using h.diag_zero xStar
    have hg'_sub : ∀ t, |t - 0| < r →
        HasDerivAt (fun u => s (xStar + 0 * u) (xStar + 1 * u)) (g' t) t := by
      intro t ht
      rw [sub_zero] at ht
      exact hg' t ht
    rcases eventually_pos_of_second_deriv_pos (fun u => s (xStar + 0 * u) (xStar + 1 * u)) g'
      hf0 hr hg'_sub hg'0 hg'' hsyy with ⟨δ, hδ, hgt⟩
    refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
    have hpos := hgt (y - xStar) (by simpa using hy0) (by simpa using hyδ)
    simpa using hpos
  have hsym := geritzMetz_mutual_invasibility_of_sum_pos h (by linarith)
  refine ⟨⟨hconv, hinv⟩, hsym, fun a b ha hb => ?_⟩
  have hsxx : 0 < sxx := lt_trans hsyy hcs
  have hq1 : 0 < (b - a) * (syy * b - sxx * a) :=
    mul_pos (by linarith) (by nlinarith)
  have hq2 : 0 < (a - b) * (syy * a - sxx * b) :=
    mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  rcases directional_pos_of_quad_pos h hq1 with ⟨δ₁, hδ₁, hp₁⟩
  rcases directional_pos_of_quad_pos h hq2 with ⟨δ₂, hδ₂, hp₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεδ => ⟨?_, ?_⟩⟩
  · exact hp₁ ε hε0 (lt_of_lt_of_le hεδ (min_le_left δ₁ δ₂))
  · exact hp₂ ε hε0 (lt_of_lt_of_le hεδ (min_le_right δ₁ δ₂))

noncomputable def resourceCompetitionFitness (σc σK x y : ℝ) : ℝ :=
  1 - Real.exp (-(y - x) ^ 2 / (2 * σc ^ 2)) * Real.exp ((y ^ 2 - x ^ 2) / (2 * σK ^ 2))

theorem resourceCompetitionFitness_diag (σc σK x : ℝ) :
    resourceCompetitionFitness σc σK x x = 0 := by
  simp [resourceCompetitionFitness]

theorem resourceCompetitionFitness_isInvasionFitness (σc σK : ℝ) :
    IsInvasionFitness (resourceCompetitionFitness σc σK) :=
  resourceCompetitionFitness_diag σc σK

theorem hasDerivAt_resourceCompetitionFitness_y {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK)
    (x y : ℝ) :
    HasDerivAt (fun z => resourceCompetitionFitness σc σK x z)
      (Real.exp (-(y - x) ^ 2 / (2 * σc ^ 2)) * Real.exp ((y ^ 2 - x ^ 2) / (2 * σK ^ 2)) *
        ((y - x) / σc ^ 2 - y / σK ^ 2)) y := by
  have h1 : HasDerivAt (fun z => -(z - x) ^ 2 / (2 * σc ^ 2))
      (-(2 * (y - x)) / (2 * σc ^ 2)) y := by
    have hsub : HasDerivAt (fun z => z - x) 1 y := (hasDerivAt_id y).sub_const x
    have hpow : HasDerivAt (fun z => (z - x) ^ 2) (2 * (y - x) ^ 1 * 1) y := hsub.pow 2
    have hneg : HasDerivAt (fun z => -(z - x) ^ 2) (-(2 * (y - x) ^ 1 * 1)) y := hpow.neg
    convert hneg.div_const (2 * σc ^ 2) using 1
    ring
  have h2 : HasDerivAt (fun z => (z ^ 2 - x ^ 2) / (2 * σK ^ 2))
      ((2 * y) / (2 * σK ^ 2)) y := by
    have hpow : HasDerivAt (fun z => z ^ 2) (2 * y ^ 1) y := hasDerivAt_pow 2 y
    have hsub : HasDerivAt (fun z => z ^ 2 - x ^ 2) (2 * y ^ 1) y := hpow.sub_const (x ^ 2)
    convert hsub.div_const (2 * σK ^ 2) using 1
    ring
  have he1 := h1.exp
  have he2 := h2.exp
  have hprod := he1.mul he2
  have htot := (hasDerivAt_const y (1 : ℝ)).sub hprod
  refine htot.congr_deriv ?_
  have hσc_ne : σc ≠ 0 := ne_of_gt hσc
  have hσK_ne : σK ≠ 0 := ne_of_gt hσK
  field_simp
  ring

theorem resourceCompetition_selGrad {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK) (x : ℝ) :
    selGrad (resourceCompetitionFitness σc σK) x = -(x / σK ^ 2) := by
  rw [selGrad, (hasDerivAt_resourceCompetitionFitness_y hσc hσK x x).deriv]
  simp

theorem resourceCompetition_singular_iff {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK) (x : ℝ) :
    IsSingularStrategy (resourceCompetitionFitness σc σK) x ↔ x = 0 := by
  rw [IsSingularStrategy, resourceCompetition_selGrad hσc hσK]
  have hσK2 : σK ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσK)
  simp [hσK2]

theorem resourceCompetition_always_convergenceStable {σc σK : ℝ}
    (hσc : 0 < σc) (hσK : 0 < σK) :
    IsConvergenceStable (resourceCompetitionFitness σc σK) 0 := by
  refine ⟨(resourceCompetition_singular_iff hσc hσK 0).mpr rfl, 1, one_pos, fun x hx0 _ => ?_⟩
  rw [resourceCompetition_selGrad hσc hσK]
  have hxne : x ≠ 0 := by
    intro heq
    rw [heq, sub_self, abs_zero] at hx0
    exact lt_irrefl 0 hx0
  have hpos : 0 < x ^ 2 / σK ^ 2 := div_pos (sq_pos_of_ne_zero hxne) (pow_pos hσK 2)
  have heq : (0 - x) * -(x / σK ^ 2) = x ^ 2 / σK ^ 2 := by ring
  linarith

theorem resourceCompetition_secondOrder {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK) :
    SingularSecondOrder (resourceCompetitionFitness σc σK) 0
      (1 / σc ^ 2 + 1 / σK ^ 2) (-(1 / σc ^ 2)) (1 / σc ^ 2 - 1 / σK ^ 2) where
  diag_zero := resourceCompetitionFitness_diag σc σK
  selGrad_zero := (resourceCompetition_singular_iff hσc hσK 0).mpr rfl
  selGrad_deriv := by
    have hfun : selGrad (resourceCompetitionFitness σc σK) = fun x => -(x / σK ^ 2) := by
      funext x
      exact resourceCompetition_selGrad hσc hσK x
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => -(x / σK ^ 2)) (-(1 / σK ^ 2)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const (σK ^ 2)).neg
    refine hd.congr_deriv ?_
    ring
  dir_hasDeriv := by
    intro a b
    set C := (1 / σc ^ 2 + 1 / σK ^ 2) * a ^ 2 + 2 * -(1 / σc ^ 2) * a * b +
      (1 / σc ^ 2 - 1 / σK ^ 2) * b ^ 2
    have hfun : (fun u => resourceCompetitionFitness σc σK (0 + a * u) (0 + b * u)) =
        fun u => 1 - Real.exp (-(C / 2) * u ^ 2) := by
      funext u
      simp only [resourceCompetitionFitness, zero_add, ← Real.exp_add]
      congr 2
      have hσc_ne : σc ≠ 0 := ne_of_gt hσc
      have hσK_ne : σK ≠ 0 := ne_of_gt hσK
      dsimp [C]
      field_simp
      ring
    refine ⟨1, one_pos, fun t => C * t * Real.exp (-(C / 2) * t ^ 2), ?_, by simp, ?_⟩
    · intro t _
      rw [hfun]
      have hpow : HasDerivAt (fun u : ℝ => -(C / 2) * u ^ 2) (-(C / 2) * (2 * t ^ 1)) t :=
        (hasDerivAt_pow 2 t).const_mul (-(C / 2))
      have htot := (hasDerivAt_const t (1 : ℝ)).sub hpow.exp
      refine htot.congr_deriv ?_
      ring
    · have h1 : HasDerivAt (fun t : ℝ => C * t) (C * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul C
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(C / 2) * t ^ 2))
          (Real.exp (-(C / 2) * (0 : ℝ) ^ 2) * (-(C / 2) * (2 * (0 : ℝ) ^ 1))) 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(C / 2))).exp
      have hprod := h1.mul h2
      refine hprod.congr_deriv ?_
      simp

private theorem resourceCompetitionFitness_zero_eq (σc σK y : ℝ) :
    resourceCompetitionFitness σc σK 0 y =
      1 - Real.exp (y ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2))) := by
  simp only [resourceCompetitionFitness, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ← Real.exp_add]
  congr 2
  ring

theorem resourceCompetition_branching_iff {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK) :
    IsBranchingPoint (resourceCompetitionFitness σc σK) 0 ↔ σc < σK := by
  constructor
  · intro ⟨_, δ, hδ, hinv⟩
    have hy0 : 0 < |δ / 2 - 0| := by
      rw [sub_zero, abs_of_pos (half_pos hδ)]
      exact half_pos hδ
    have hyδ : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hpos := hinv (δ / 2) hy0 hyδ
    rw [resourceCompetitionFitness_zero_eq] at hpos
    have hexp : Real.exp ((δ / 2) ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2))) < 1 := by
      linarith
    have harg : (δ / 2) ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2)) < 0 :=
      Real.exp_lt_one_iff.mp hexp
    have hdiff : 1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2) < 0 := by
      have hsq : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
      nlinarith
    have hinv_lt : 1 / (2 * σK ^ 2) < 1 / (2 * σc ^ 2) := by linarith
    have hsq_lt : 2 * σc ^ 2 < 2 * σK ^ 2 := by
      have hc2 : 0 < 2 * σc ^ 2 := by positivity
      have hK2 : 0 < 2 * σK ^ 2 := by positivity
      rwa [one_div_lt_one_div hK2 hc2] at hinv_lt
    nlinarith
  · intro hlt
    refine ⟨resourceCompetition_always_convergenceStable hσc hσK, 1, one_pos, fun y hy0 _ => ?_⟩
    rw [resourceCompetitionFitness_zero_eq]
    have hyne : y ≠ 0 := by
      intro heq
      rw [heq, sub_self, abs_zero] at hy0
      exact lt_irrefl 0 hy0
    have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hyne
    have hsq_lt : 2 * σc ^ 2 < 2 * σK ^ 2 := by nlinarith
    have hc2 : 0 < 2 * σc ^ 2 := by positivity
    have hK2 : 0 < 2 * σK ^ 2 := by positivity
    have hinv_lt : 1 / (2 * σK ^ 2) < 1 / (2 * σc ^ 2) :=
      (one_div_lt_one_div hK2 hc2).mpr hsq_lt
    have harg : y ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2)) < 0 := by nlinarith
    have hexp : Real.exp (y ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2))) < 1 :=
      Real.exp_lt_one_iff.mpr harg
    linarith

theorem resourceCompetition_ess_iff {σc σK : ℝ} (hσc : 0 < σc) (hσK : 0 < σK) :
    IsLocalESS (resourceCompetitionFitness σc σK) 0 ↔ σK < σc := by
  constructor
  · intro ⟨δ, hδ, hess⟩
    have hy0 : 0 < |δ / 2 - 0| := by
      rw [sub_zero, abs_of_pos (half_pos hδ)]
      exact half_pos hδ
    have hyδ : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hneg := hess (δ / 2) hy0 hyδ
    rw [resourceCompetitionFitness_zero_eq] at hneg
    have hexp : 1 < Real.exp ((δ / 2) ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2))) := by
      linarith
    have harg : 0 < (δ / 2) ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2)) :=
      Real.one_lt_exp_iff.mp hexp
    have hdiff : 0 < 1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2) := by
      have hsq : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
      nlinarith
    have hinv_lt : 1 / (2 * σc ^ 2) < 1 / (2 * σK ^ 2) := by linarith
    have hsq_lt : 2 * σK ^ 2 < 2 * σc ^ 2 := by
      have hc2 : 0 < 2 * σc ^ 2 := by positivity
      have hK2 : 0 < 2 * σK ^ 2 := by positivity
      rwa [one_div_lt_one_div hc2 hK2] at hinv_lt
    nlinarith
  · intro hlt
    refine ⟨1, one_pos, fun y hy0 _ => ?_⟩
    rw [resourceCompetitionFitness_zero_eq]
    have hyne : y ≠ 0 := by
      intro heq
      rw [heq, sub_self, abs_zero] at hy0
      exact lt_irrefl 0 hy0
    have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hyne
    have hsq_lt : 2 * σK ^ 2 < 2 * σc ^ 2 := by nlinarith
    have hc2 : 0 < 2 * σc ^ 2 := by positivity
    have hK2 : 0 < 2 * σK ^ 2 := by positivity
    have hinv_lt : 1 / (2 * σc ^ 2) < 1 / (2 * σK ^ 2) :=
      (one_div_lt_one_div hc2 hK2).mpr hsq_lt
    have harg : 0 < y ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2)) := by nlinarith
    have hexp : 1 < Real.exp (y ^ 2 * (1 / (2 * σK ^ 2) - 1 / (2 * σc ^ 2))) :=
      Real.one_lt_exp_iff.mpr harg
    linarith

theorem resourceCompetition_global_symmetric_coexistence {σc σK ε : ℝ}
    (hσc : 0 < σc) (hε : ε ≠ 0) :
    MutuallyInvasible (resourceCompetitionFitness σc σK) (-ε) ε := by
  have hneg : -(2 * ε) ^ 2 / (2 * σc ^ 2) < 0 := by
    have hnum : 0 < (2 * ε) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hε)
    have hden : 0 < 2 * σc ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hexp : Real.exp (-(2 * ε) ^ 2 / (2 * σc ^ 2)) < 1 := Real.exp_lt_one_iff.mpr hneg
  constructor
  · simp only [resourceCompetitionFitness, sub_neg_eq_add, neg_sq, sub_self, zero_div,
      Real.exp_zero, mul_one]
    have heq : -(ε + ε) ^ 2 / (2 * σc ^ 2) = -(2 * ε) ^ 2 / (2 * σc ^ 2) := by ring
    rw [heq]
    linarith
  · simp only [resourceCompetitionFitness, neg_sq, sub_self, zero_div, Real.exp_zero, mul_one]
    have heq : -(-ε - ε) ^ 2 / (2 * σc ^ 2) = -(2 * ε) ^ 2 / (2 * σc ^ 2) := by ring
    rw [heq]
    linarith

end AdaptiveDynamics

section Hologenome

def hologenomeCoopFit (τ b : ℝ) : ℝ := 1 + τ * b

def hologenomeSelfishFit (c : ℝ) : ℝ := 1 + c

def hologenomeMeanFit (τ b c p : ℝ) : ℝ :=
  p * hologenomeCoopFit τ b + (1 - p) * hologenomeSelfishFit c

def hologenomeNetSelection (τ b c : ℝ) : ℝ := τ * b - c

noncomputable def hologenomeCritFidelity (c b : ℝ) : ℝ := c / b

noncomputable def hologenomeStep (τ b c p : ℝ) : ℝ :=
  p * hologenomeCoopFit τ b / hologenomeMeanFit τ b c p

noncomputable def hologenomeIter (τ b c : ℝ) : ℕ → ℝ → ℝ
  | 0, p => p
  | n + 1, p => hologenomeStep τ b c (hologenomeIter τ b c n p)

def hologenomeRHS (τ b c p : ℝ) : ℝ := p * (1 - p) * hologenomeNetSelection τ b c

noncomputable def hologenomeFlow (τ b c p0 t : ℝ) : ℝ :=
  p0 * Real.exp (hologenomeNetSelection τ b c * t) /
    ((1 - p0) + p0 * Real.exp (hologenomeNetSelection τ b c * t))

def hostMeanFitness (b p : ℝ) : ℝ := 1 + b * p

theorem hologenomeMeanFit_pos {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < hologenomeMeanFit τ b c p := by
  unfold hologenomeMeanFit hologenomeCoopFit hologenomeSelfishFit
  have h1 : 0 ≤ τ * b := mul_nonneg hτ hb.le
  have h2 : 0 ≤ p * (τ * b) := mul_nonneg hp0 h1
  have h3 : 0 ≤ (1 - p) * c := mul_nonneg (sub_nonneg.mpr hp1) hc.le
  linarith

theorem hologenomeStep_mem_Ioo {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < hologenomeStep τ b c p ∧ hologenomeStep τ b c p < 1 := by
  have hm : 0 < hologenomeMeanFit τ b c p := hologenomeMeanFit_pos hτ hb hc hp0.le hp1.le
  have hwC : 0 < hologenomeCoopFit τ b := by
    unfold hologenomeCoopFit
    have : 0 ≤ τ * b := mul_nonneg hτ hb.le
    linarith
  have hwS : 0 < hologenomeSelfishFit c := by
    unfold hologenomeSelfishFit
    linarith
  refine ⟨div_pos (mul_pos hp0 hwC) hm, (div_lt_one hm).mpr ?_⟩
  unfold hologenomeMeanFit
  have hterm : 0 < (1 - p) * hologenomeSelfishFit c := mul_pos (sub_pos.mpr hp1) hwS
  linarith

theorem hologenomeStep_sub_self {τ b c p : ℝ} (hm : hologenomeMeanFit τ b c p ≠ 0) :
    hologenomeStep τ b c p - p =
      p * (1 - p) * (τ * b - c) / hologenomeMeanFit τ b c p := by
  unfold hologenomeStep
  field_simp [hm]
  unfold hologenomeMeanFit hologenomeCoopFit hologenomeSelfishFit
  ring

theorem hasDerivAt_hologenomeStep_zero {τ b c : ℝ} (hc : 0 < c) :
    HasDerivAt (hologenomeStep τ b c) ((1 + τ * b) / (1 + c)) 0 := by
  have hnum : HasDerivAt (fun p : ℝ => p * hologenomeCoopFit τ b) (hologenomeCoopFit τ b) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (hologenomeCoopFit τ b)
  have hden : HasDerivAt (fun p : ℝ => hologenomeMeanFit τ b c p)
      (hologenomeCoopFit τ b - hologenomeSelfishFit c) 0 := by
    have h2 : HasDerivAt (fun p : ℝ => (1 - p) * hologenomeSelfishFit c)
        (-hologenomeSelfishFit c) 0 := by
      have hsub : HasDerivAt (fun p : ℝ => (1 : ℝ) - p) (-1) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)) using 1
        · rfl
        · ring
      simpa using hsub.mul_const (hologenomeSelfishFit c)
    convert hnum.add h2 using 1
    rfl
  have hden0 : hologenomeMeanFit τ b c 0 ≠ 0 := by
    unfold hologenomeMeanFit hologenomeSelfishFit
    linarith
  have hq := hnum.div hden hden0
  convert hq using 1
  · rfl
  · have hc1 : (1 + c : ℝ) ≠ 0 := by linarith
    unfold hologenomeMeanFit hologenomeCoopFit hologenomeSelfishFit
    field_simp [hc1]
    ring

theorem hologenome_cooperation_threshold_iff {τ b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    1 < (1 + τ * b) / (1 + c) ↔ hologenomeCritFidelity c b < τ := by
  unfold hologenomeCritFidelity
  rw [one_lt_div (by linarith : (0 : ℝ) < 1 + c), div_lt_iff₀ hb]
  constructor <;> intro h <;> linarith

theorem hologenome_step_gt_iff {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    p < hologenomeStep τ b c p ↔ hologenomeCritFidelity c b < τ := by
  have hm : 0 < hologenomeMeanFit τ b c p := hologenomeMeanFit_pos hτ hb hc hp0.le hp1.le
  rw [← sub_pos, hologenomeStep_sub_self hm.ne', div_pos_iff_of_pos_right hm]
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [mul_pos_iff_of_pos_left hp1p, sub_pos]
  unfold hologenomeCritFidelity
  exact (div_lt_iff₀ hb).symm

private lemma hologenomeIter_mem_Ioo {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    0 < hologenomeIter τ b c n p ∧ hologenomeIter τ b c n p < 1 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    simpa [hologenomeIter] using hologenomeStep_mem_Ioo hτ hb hc ih.1 ih.2

private lemma hologenome_odds_step {τ b c q : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1) :
    hologenomeStep τ b c q / (1 - hologenomeStep τ b c q) =
      ((1 + τ * b) / (1 + c)) * (q / (1 - q)) := by
  have hm : 0 < hologenomeMeanFit τ b c q := hologenomeMeanFit_pos hτ hb hc hq0.le hq1.le
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hc1 : 1 + c ≠ 0 := by linarith
  have hsub : 1 - hologenomeStep τ b c q =
      (1 - q) * (1 + c) / hologenomeMeanFit τ b c q := by
    unfold hologenomeStep
    rw [eq_div_iff hm.ne']
    have hmul : (1 - q * hologenomeCoopFit τ b / hologenomeMeanFit τ b c q) *
        hologenomeMeanFit τ b c q =
        hologenomeMeanFit τ b c q - q * hologenomeCoopFit τ b := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hm.ne']
    rw [hmul]
    unfold hologenomeMeanFit hologenomeCoopFit hologenomeSelfishFit
    ring
  rw [hsub]
  unfold hologenomeStep hologenomeCoopFit
  field_simp [hm.ne', h1q, hc1]

theorem hologenome_odds_iter {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    hologenomeIter τ b c n p / (1 - hologenomeIter τ b c n p) =
      ((1 + τ * b) / (1 + c)) ^ n * (p / (1 - p)) := by
  induction n with
  | zero => simp [hologenomeIter]
  | succ k ih =>
    have hmem := hologenomeIter_mem_Ioo hτ hb hc hp0 hp1 k
    rw [hologenomeIter, hologenome_odds_step hτ hb hc hmem.1 hmem.2, ih]
    ring

private lemma eq_div_one_add_odds {q : ℝ} (hq1 : q < 1) :
    q = (q / (1 - q)) / (1 + q / (1 - q)) := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [h1q]
  ring

theorem hologenome_iter_tendsto_one_of_gt {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hgt : hologenomeCritFidelity c b < τ) :
    Filter.Tendsto (fun n => hologenomeIter τ b c n p) Filter.atTop (nhds 1) := by
  set r : ℝ := (1 + τ * b) / (1 + c)
  set R0 : ℝ := p / (1 - p)
  have hr : 1 < r := (hologenome_cooperation_threshold_iff hb hc).mpr hgt
  have hR0 : 0 < R0 := div_pos hp0 (sub_pos.mpr hp1)
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have hR : Tendsto (fun n : ℕ => r ^ n * R0) atTop atTop :=
    hpow.atTop_mul_const hR0
  have h1R : Tendsto (fun n : ℕ => 1 + r ^ n * R0) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hR
  have hinv : Tendsto (fun n : ℕ => (1 + r ^ n * R0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1R
  have hlim : Tendsto (fun n : ℕ => 1 - (1 + r ^ n * R0)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine hlim.congr (fun n => ?_)
  have hmem := hologenomeIter_mem_Ioo hτ hb hc hp0 hp1 n
  have hodds := hologenome_odds_iter hτ hb hc hp0 hp1 n
  have hden : 1 + r ^ n * R0 ≠ 0 := by
    have hpos : 0 < r ^ n * R0 := mul_pos (pow_pos (by linarith) n) hR0
    linarith
  have hq : hologenomeIter τ b c n p = (r ^ n * R0) / (1 + r ^ n * R0) := by
    rw [eq_div_one_add_odds hmem.2, hodds]
  rw [hq]
  field_simp [hden]
  ring

theorem hologenome_iter_tendsto_zero_of_lt {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hlt : τ < hologenomeCritFidelity c b) :
    Filter.Tendsto (fun n => hologenomeIter τ b c n p) Filter.atTop (nhds 0) := by
  set r : ℝ := (1 + τ * b) / (1 + c)
  set R0 : ℝ := p / (1 - p)
  have hr0 : 0 ≤ r := div_nonneg (by nlinarith [mul_nonneg hτ hb.le]) (by linarith)
  have hr1 : r < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < 1 + c)]
    have hlt' : τ * b < c := (lt_div_iff₀ hb).mp hlt
    linarith
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hR : Tendsto (fun n : ℕ => r ^ n * R0) atTop (𝓝 0) := by
    simpa using hpow.mul_const R0
  have hden : Tendsto (fun n : ℕ => 1 + r ^ n * R0) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hR
  have hlim : Tendsto (fun n : ℕ => (r ^ n * R0) / (1 + r ^ n * R0)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => (r ^ n * R0) / (1 + r ^ n * R0)) atTop (𝓝 (0 / 1)) :=
      hR.div hden one_ne_zero
    simpa using hdiv
  refine hlim.congr (fun n => ?_)
  have hmem := hologenomeIter_mem_Ioo hτ hb hc hp0 hp1 n
  have hodds := hologenome_odds_iter hτ hb hc hp0 hp1 n
  rw [eq_div_one_add_odds hmem.2, hodds]

theorem hologenome_iter_fixed_of_eq {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (heq : τ = hologenomeCritFidelity c b) (n : ℕ) :
    hologenomeIter τ b c n p = p := by
  have hstep : hologenomeStep τ b c p = p := by
    have hm : hologenomeMeanFit τ b c p ≠ 0 :=
      (hologenomeMeanFit_pos hτ hb hc hp0.le hp1.le).ne'
    have hsub := hologenomeStep_sub_self hm
    have htb : τ * b = c := by
      rw [heq, hologenomeCritFidelity, div_mul_cancel₀ _ hb.ne']
    rw [htb, sub_self, mul_zero, zero_div] at hsub
    linarith
  induction n with
  | zero => rfl
  | succ k ih => rw [hologenomeIter, ih, hstep]

theorem hasDerivAt_hologenomeFlow {τ b c p0 : ℝ}
    (hp0 : 0 < p0) (hp1 : p0 < 1) (t : ℝ) :
    HasDerivAt (hologenomeFlow τ b c p0)
      (hologenomeRHS τ b c (hologenomeFlow τ b c p0 t)) t := by
  set s : ℝ := hologenomeNetSelection τ b c
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * t) * s) t := by
    have hlin : HasDerivAt (fun u : ℝ => s * u) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    exact hlin.exp
  have hnum : HasDerivAt (fun u : ℝ => p0 * Real.exp (s * u))
      (p0 * (Real.exp (s * t) * s)) t :=
    hexp.const_mul p0
  have hden : HasDerivAt (fun u : ℝ => (1 - p0) + p0 * Real.exp (s * u))
      (p0 * (Real.exp (s * t) * s)) t :=
    hnum.const_add (1 - p0)
  have hden0 : (1 - p0) + p0 * Real.exp (s * t) ≠ 0 := by
    have h1 : 0 < 1 - p0 := sub_pos.mpr hp1
    have h2 : 0 < p0 * Real.exp (s * t) := mul_pos hp0 (Real.exp_pos _)
    linarith
  have hq := hnum.div hden hden0
  convert hq using 1
  · rfl
  · set E : ℝ := Real.exp (s * t)
    have hden0' : (1 - p0) + p0 * E ≠ 0 := hden0
    change (p0 * E / ((1 - p0) + p0 * E)) * (1 - p0 * E / ((1 - p0) + p0 * E)) * s =
      (p0 * (E * s) * ((1 - p0) + p0 * E) - p0 * E * (p0 * (E * s))) /
        ((1 - p0) + p0 * E) ^ 2
    field_simp [hden0']

private lemma hologenomeFlow_tendsto_one_of_pos {τ b c p0 : ℝ}
    (hp0 : 0 < p0) (hp1 : p0 < 1) (hs : 0 < hologenomeNetSelection τ b c) :
    Tendsto (hologenomeFlow τ b c p0) atTop (𝓝 1) := by
  set s : ℝ := hologenomeNetSelection τ b c
  have hmul : Tendsto (fun t : ℝ => s * t) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have hexp : Tendsto (fun t : ℝ => Real.exp (s * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  have hpexp : Tendsto (fun t : ℝ => p0 * Real.exp (s * t)) atTop atTop :=
    hexp.const_mul_atTop hp0
  have hden : Tendsto (fun t : ℝ => (1 - p0) + p0 * Real.exp (s * t)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 - p0) hpexp
  have hfrac : Tendsto (fun t : ℝ => (1 - p0) / ((1 - p0) + p0 * Real.exp (s * t)))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => ((1 - p0) + p0 * Real.exp (s * t))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa [div_eq_mul_inv] using hinv.const_mul (1 - p0)
  have hlim : Tendsto (fun t : ℝ => 1 - (1 - p0) / ((1 - p0) + p0 * Real.exp (s * t)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfrac
  refine hlim.congr (fun t => ?_)
  have hd : (1 - p0) + p0 * Real.exp (s * t) ≠ 0 := by
    have h1 : 0 < 1 - p0 := sub_pos.mpr hp1
    have h2 : 0 < p0 * Real.exp (s * t) := mul_pos hp0 (Real.exp_pos _)
    linarith
  unfold hologenomeFlow
  change 1 - (1 - p0) / ((1 - p0) + p0 * Real.exp (s * t)) =
    p0 * Real.exp (s * t) / ((1 - p0) + p0 * Real.exp (s * t))
  field_simp [hd]
  ring

private lemma hologenomeFlow_tendsto_zero_of_neg {τ b c p0 : ℝ}
    (hp1 : p0 < 1) (hs : hologenomeNetSelection τ b c < 0) :
    Tendsto (hologenomeFlow τ b c p0) atTop (𝓝 0) := by
  set s : ℝ := hologenomeNetSelection τ b c
  have hmul : Tendsto (fun t : ℝ => s * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hs
  have hexp : Tendsto (fun t : ℝ => Real.exp (s * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hnum : Tendsto (fun t : ℝ => p0 * Real.exp (s * t)) atTop (𝓝 0) := by
    simpa using hexp.const_mul p0
  have hden : Tendsto (fun t : ℝ => (1 - p0) + p0 * Real.exp (s * t)) atTop (𝓝 (1 - p0)) := by
    simpa using (tendsto_const_nhds (x := 1 - p0)).add hnum
  have h1p : 1 - p0 ≠ 0 := (sub_pos.mpr hp1).ne'
  have hdiv : Tendsto (fun t : ℝ => p0 * Real.exp (s * t) /
      ((1 - p0) + p0 * Real.exp (s * t))) atTop (𝓝 (0 / (1 - p0))) :=
    hnum.div hden h1p
  rw [zero_div] at hdiv
  exact hdiv

private lemma hologenomeFlow_eq_const_of_zero {τ b c p0 : ℝ}
    (hs : hologenomeNetSelection τ b c = 0) (t : ℝ) :
    hologenomeFlow τ b c p0 t = p0 := by
  unfold hologenomeFlow
  rw [hs, zero_mul, Real.exp_zero, mul_one]
  ring

theorem hologenomeFlow_tendsto_one_iff {τ b c p0 : ℝ}
    (hb : 0 < b) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    Filter.Tendsto (hologenomeFlow τ b c p0) Filter.atTop (nhds 1) ↔
      hologenomeCritFidelity c b < τ := by
  have hiff : hologenomeCritFidelity c b < τ ↔ 0 < hologenomeNetSelection τ b c := by
    unfold hologenomeCritFidelity hologenomeNetSelection
    rw [div_lt_iff₀ hb, sub_pos]
  rw [hiff]
  constructor
  · intro hlim
    rcases lt_trichotomy (hologenomeNetSelection τ b c) 0 with hs | hs | hs
    · have h0 := hologenomeFlow_tendsto_zero_of_neg hp1 hs
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim h0
      norm_num at h10
    · have hconst : Tendsto (hologenomeFlow τ b c p0) atTop (𝓝 p0) :=
        tendsto_const_nhds.congr (fun t => (hologenomeFlow_eq_const_of_zero hs t).symm)
      have h1p : (1 : ℝ) = p0 := tendsto_nhds_unique hlim hconst
      linarith
    · exact hs
  · exact hologenomeFlow_tendsto_one_of_pos hp0 hp1

theorem hologenomeFlow_tendsto_zero_iff {τ b c p0 : ℝ}
    (hb : 0 < b) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    Filter.Tendsto (hologenomeFlow τ b c p0) Filter.atTop (nhds 0) ↔
      τ < hologenomeCritFidelity c b := by
  have hiff : τ < hologenomeCritFidelity c b ↔ hologenomeNetSelection τ b c < 0 := by
    unfold hologenomeCritFidelity hologenomeNetSelection
    rw [lt_div_iff₀ hb, sub_neg]
  rw [hiff]
  constructor
  · intro hlim
    rcases lt_trichotomy (hologenomeNetSelection τ b c) 0 with hs | hs | hs
    · exact hs
    · have hconst : Tendsto (hologenomeFlow τ b c p0) atTop (𝓝 p0) :=
        tendsto_const_nhds.congr (fun t => (hologenomeFlow_eq_const_of_zero hs t).symm)
      have h0p : (0 : ℝ) = p0 := tendsto_nhds_unique hlim hconst
      linarith
    · have h1 := hologenomeFlow_tendsto_one_of_pos hp0 hp1 hs
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim h1
      norm_num at h01
  · exact hologenomeFlow_tendsto_zero_of_neg hp1

theorem hologenome_pure_horizontal_extinction {b c p : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n => hologenomeIter 0 b c n p) Filter.atTop (nhds 0) :=
  hologenome_iter_tendsto_zero_of_lt le_rfl hb hc hp0 hp1 (div_pos hc hb)

theorem hologenome_feasible_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ hologenomeCritFidelity c b < τ) ↔ c < b := by
  have _ : 0 < c := hc
  unfold hologenomeCritFidelity
  constructor
  · rintro ⟨τ, _, hτ1, hlt⟩
    have h1 : c / b < 1 := lt_of_lt_of_le hlt hτ1
    exact (div_lt_one hb).mp h1
  · intro hcb
    exact ⟨1, zero_le_one, le_rfl, (div_lt_one hb).mpr hcb⟩

theorem hologenome_host_fitness_increases_iff {τ b c p : ℝ}
    (hτ : 0 ≤ τ) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    hostMeanFitness b p < hostMeanFitness b (hologenomeStep τ b c p) ↔
      hologenomeCritFidelity c b < τ := by
  unfold hostMeanFitness
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hb]
  exact hologenome_step_gt_iff hτ hb hc hp0 hp1

end Hologenome

section RationalWitnesses

def redQueenHostRHSRat (sH x y : ℚ) : ℚ := x * (1 - x) * sH * (1 - 2 * y)

def redQueenPathogenRHSRat (sP x y : ℚ) : ℚ := y * (1 - y) * sP * (2 * x - 1)

def redQueenHamDotRat (sH sP x y : ℚ) : ℚ :=
  (-sP * (1 - 2 * x) / (x * (1 - x))) * redQueenHostRHSRat sH x y +
    (-sH * (1 - 2 * y) / (y * (1 - y))) * redQueenPathogenRHSRat sP x y

def resourceCompSxxRat (σc σK : ℚ) : ℚ := 1 / σc ^ 2 + 1 / σK ^ 2

def resourceCompSxyRat (σc : ℚ) : ℚ := -(1 / σc ^ 2)

def resourceCompSyyRat (σc σK : ℚ) : ℚ := 1 / σc ^ 2 - 1 / σK ^ 2

def hologenomeCritFidelityRat (c b : ℚ) : ℚ := c / b

def hologenomeStepRat (τ b c p : ℚ) : ℚ :=
  p * (1 + τ * b) / (p * (1 + τ * b) + (1 - p) * (1 + c))

theorem witness_coevolution_branching_rat :
    redQueenHostRHSRat (3 / 5) (1 / 2) (1 / 2) = 0 ∧
    redQueenPathogenRHSRat (2 / 5) (1 / 2) (1 / 2) = 0 ∧
    0 < redQueenHostRHSRat (3 / 5) (3 / 4) (1 / 4) ∧
    0 < redQueenPathogenRHSRat (2 / 5) (3 / 4) (1 / 4) ∧
    redQueenHostRHSRat (3 / 5) (3 / 4) (3 / 4) < 0 ∧
    0 < redQueenPathogenRHSRat (2 / 5) (3 / 4) (3 / 4) ∧
    redQueenHostRHSRat (3 / 5) (1 / 4) (3 / 4) < 0 ∧
    redQueenPathogenRHSRat (2 / 5) (1 / 4) (3 / 4) < 0 ∧
    0 < redQueenHostRHSRat (3 / 5) (1 / 4) (1 / 4) ∧
    redQueenPathogenRHSRat (2 / 5) (1 / 4) (1 / 4) < 0 ∧
    redQueenHamDotRat (3 / 5) (2 / 5) (3 / 4) (1 / 3) = 0 ∧
    resourceCompSyyRat 1 2 = 3 / 4 ∧
    0 < resourceCompSyyRat 1 2 ∧
    resourceCompSxxRat 1 2 = 5 / 4 ∧
    resourceCompSyyRat 1 2 < resourceCompSxxRat 1 2 ∧
    resourceCompSxxRat 1 2 + 2 * resourceCompSxyRat 1 + resourceCompSyyRat 1 2 = 0 ∧
    resourceCompSxyRat 1 + resourceCompSyyRat 1 2 = -(1 / 4) ∧
    resourceCompSxyRat 1 + resourceCompSyyRat 1 2 < 0 ∧
    resourceCompSxxRat 1 2 + resourceCompSyyRat 1 2 = 2 ∧
    0 < resourceCompSxxRat 1 2 + resourceCompSyyRat 1 2 ∧
    resourceCompSyyRat 2 1 = -(3 / 4) ∧
    resourceCompSyyRat 2 1 < 0 ∧
    resourceCompSxyRat 2 + resourceCompSyyRat 2 1 = -1 ∧
    resourceCompSxyRat 2 + resourceCompSyyRat 2 1 < 0 ∧
    hologenomeCritFidelityRat (1 / 5) (2 / 5) = 1 / 2 ∧
    (1 / 4 : ℚ) < hologenomeStepRat (3 / 4) (2 / 5) (1 / 5) (1 / 4) ∧
    1 < (1 + (3 / 4 : ℚ) * (2 / 5)) / (1 + 1 / 5) ∧
    hologenomeStepRat (1 / 4) (2 / 5) (1 / 5) (1 / 4) < (1 / 4 : ℚ) ∧
    (1 + (1 / 4 : ℚ) * (2 / 5)) / (1 + 1 / 5) < 1 := by
  decide +kernel

end RationalWitnesses

end Rhone.Dynamics.AdaptiveDynamics
