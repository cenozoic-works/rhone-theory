/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.KimuraScaleFactor
public import Rhone.Diffusion.KimuraScaleGeometry
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Three-type Wright–Fisher selection at complete linkage

Source: durrett2008, §8.3, Theorems 8.14–8.15 and equations (8.12)–(8.13), pp. 334–336. -/

@[expose] public section

namespace Rhone.Diffusion

open Set

noncomputable def hillRobertsonGenerator (σ : ℝ) (f : ℝ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  p * (1 - p) / 2 * deriv (fun x => deriv (fun y => f y q) x) p +
    p * (1 - q) * deriv (fun x => deriv (f x) q) p +
    q * (1 - q) / 2 * deriv (deriv (f p)) q +
    σ * p * (1 - q) * deriv (fun x => f x q) p +
    σ * q * (1 - q) * deriv (f p) q

noncomputable def hillRobertsonFixation (σ p q : ℝ) : ℝ :=
  if q = 0 then 0 else p / q * kimuraFixationFn σ q

theorem hillRobertsonGenerator_exp_tilt (σ p q : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    hillRobertsonGenerator σ (fun x y => f x * Real.exp (-(σ * y))) p q =
      Real.exp (-(σ * q)) * (wfGenerator f p - σ ^ 2 * q * (1 - q) / 2 * f p) := by
  let E (y : ℝ) := Real.exp (-(σ * y))
  have hE (y : ℝ) : HasDerivAt E (-σ * E y) y := by
    simpa [E, mul_comm] using (((hasDerivAt_id y).const_mul (-σ)).exp)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  have hp (x y : ℝ) : deriv (fun v => f v * E y) x = deriv f x * E y :=
    ((hf1 x).hasDerivAt.mul_const (E y)).deriv
  have hq (x : ℝ) : deriv (fun v => f x * E v) = (fun y => f x * (-σ * E y)) :=
    funext fun y => ((hE y).const_mul (f x)).deriv
  change hillRobertsonGenerator σ (fun x y => f x * E y) p q = _
  unfold hillRobertsonGenerator wfGenerator
  simp_rw [hp, hq]
  rw [((hf2 p).hasDerivAt.mul_const (E q)).deriv,
    ((hf1 p).hasDerivAt.mul_const (-σ * E q)).deriv,
    (((hE q).const_mul (-σ)).const_mul (f p)).deriv]
  change _ = E q * _
  ring

/-- Source: durrett2008, §8.3, Theorem 8.15. -/
theorem exists_hillRobertsonFixation_contDiff_harmonic (σ : ℝ) :
    ∃ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) ∧
      (∀ p q : ℝ, q = 0 → p = 0 → f p q = hillRobertsonFixation σ p q) ∧
      (∀ p q : ℝ, q ≠ 0 → f p q = hillRobertsonFixation σ p q) ∧
      ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → hillRobertsonGenerator σ f p q = 0 := by
  obtain ⟨d, hd, hfactor⟩ := kimuraFixationFn_exists_contDiff_factor σ
  let f : ℝ → ℝ → ℝ := fun p q => p * d q
  refine ⟨f, contDiff_fst.mul (hd.comp contDiff_snd), ?_, ?_, ?_⟩
  · rintro p q rfl rfl
    simp [f, hillRobertsonFixation]
  · intro p q hq
    rw [hillRobertsonFixation, ite_eq_right hq, ← hfactor]
    dsimp [f]
    field_simp
  · intro p q hp0 hpq _
    have hd1 : Differentiable ℝ d := hd.differentiable (by norm_num)
    have hd2 : Differentiable ℝ (deriv d) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hd).2.2.differentiable (by norm_num)
    have hp (x y : ℝ) : deriv (fun v => f v y) x = d y := by
      simpa only [f, id_eq, one_mul] using (((hasDerivAt_id x).mul_const (d y))).deriv
    have hq (x : ℝ) : deriv (f x) = (fun y => x * deriv d y) :=
      funext fun y => ((hd1 y).hasDerivAt.const_mul x).deriv
    have hk1 : deriv (kimuraFixationFn σ) = fun y => d y + y * deriv d y := by
      funext y
      conv_lhs => rw [show kimuraFixationFn σ = (fun z => z * d z) from funext (fun z => (hfactor z).symm)]
      have hfun : (id : ℝ → ℝ) * d = (fun z => z * d z) :=
        funext fun z => by simp only [Pi.mul_apply, id_eq]
      rw [← hfun]
      simpa only [one_mul, id_eq] using (((hasDerivAt_id y).mul (hd1 y).hasDerivAt)).deriv
    have hk2 (z : ℝ) : deriv (deriv (kimuraFixationFn σ)) z =
        deriv d z + (deriv d z + z * deriv (deriv d) z) := by
      have hfun : d + id * deriv d = (fun y => d y + y * deriv d y) :=
        funext fun y => by simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      rw [hk1, ← hfun]
      simpa only [one_mul, id_eq] using
        ((hd1 z).hasDerivAt.add ((hasDerivAt_id z).mul (hd2 z).hasDerivAt)).deriv
    unfold hillRobertsonGenerator
    simp_rw [hp, hq]
    have hcross : deriv (fun x : ℝ => x * deriv d q) p = deriv d q := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id p).mul_const (deriv d q)).deriv
    rw [deriv_const, hcross,
      ((hd2 q).hasDerivAt.const_mul p).deriv]
    simp only [mul_zero, zero_add]
    have he (z : ℝ) : z * (1 - z) / 2 *
        (deriv d z + (deriv d z + z * deriv (deriv d) z)) +
        σ * (z * (1 - z)) * (d z + z * deriv d z) = 0 := by
      have hk := wfGeneratorSel_kimuraFixationFn σ z
      unfold wfGeneratorSel wfGenerator at hk
      rw [hk2] at hk
      rwa [hk1] at hk
    have hz (z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
        deriv d z + z * deriv (deriv d) z / 2 + σ * (d z + z * deriv d z) = 0 := by
      have he' : z * (1 - z) *
          (deriv d z + z * deriv (deriv d) z / 2 + σ * (d z + z * deriv d z)) = 0 := by
        linear_combination he z
      exact (mul_eq_zero.mp he').resolve_left (mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm))
    calc
      _ = p * (1 - q) *
          (deriv d q + q * deriv (deriv d) q / 2 + σ * (d q + q * deriv d q)) := by ring
      _ = 0 := by
        by_cases hq0 : q = 0
        · have hp : p = 0 := le_antisymm (hq0 ▸ hpq) hp0
          simp [hp]
        by_cases hq1 : q = 1
        · simp [hq1]
        rw [hz q hq0 hq1, mul_zero]

/-- Source: durrett2008, §8.3, Theorem 8.15 and p. 337. -/
theorem hillRobertsonFixation_lt_isolated {σ p q : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hpq : p < q) :
    hillRobertsonFixation σ p q < kimuraFixationFn σ p := by
  have hq : 0 < q := hp.trans hpq
  have hweight : 0 < p / q := div_pos hp hq
  have hrest : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq).2 hpq)
  have hneg : -(2 * σ * q) < 0 := neg_neg_of_pos (by positivity)
  have hconv := strictConvexOn_exp.2 (x := 0) (Set.mem_univ _) (y := -(2 * σ * q))
    (Set.mem_univ _) (ne_of_gt hneg) hrest hweight (sub_add_cancel 1 (p / q))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : p / q * -(2 * σ * q) = -(2 * σ * p) := by
    field_simp
  rw [harg] at hconv
  simp only [hillRobertsonFixation, ite_eq_right hq.ne', kimuraFixationFn_of_ne hσ.ne',
    kimuraFixation, ← mul_div_assoc]
  have hden : 0 < 1 - Real.exp (-(2 * σ)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith))
  exact (div_lt_div_iff_of_pos_right hden).2 (by linarith only [hconv])

/-- Source: durrett2008, §8.3, Theorem 8.15 and p. 337. -/
theorem hillRobertsonFixation_le_isolated {σ p q : ℝ}
    (hσ : 0 < σ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    hillRobertsonFixation σ p q ≤ kimuraFixationFn σ p := by
  rcases hp.eq_or_lt with hp0 | hp0
  · subst p
    by_cases hq : q = 0 <;> simp [hillRobertsonFixation, hq, kimuraFixationFn_zero]
  · rcases hpq.eq_or_lt with he | hlt
    · subst q
      simp [hillRobertsonFixation, hp0.ne']
    · exact (hillRobertsonFixation_lt_isolated hσ hp0 hlt).le

/-- Source: durrett2008, §8.3, equation (8.12). -/
theorem two_favored_singletons_hillRobertson_diffusion :
    (2 / 5 : ℝ) < hillRobertsonFixation 2 (1 / 4) (1 / 2) := by
  have hE : Real.exp (-(4 : ℝ)) = Real.exp (-(2 : ℝ)) ^ 2 := by
    rw [show -(4 : ℝ) = -2 + -2 by norm_num, Real.exp_add, pow_two]
  have he1 : (2 : ℝ) < Real.exp 1 := by
    convert Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0) using 1
    norm_num
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [mul_pos (sub_pos.mpr he1) (Real.exp_pos 1)]
  have hsmall : Real.exp (-(2 : ℝ)) < 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (div_lt_div_iff_of_pos_left zero_lt_one (Real.exp_pos _) (by norm_num)).2 he2
  have hpos := Real.exp_pos (-(2 : ℝ))
  norm_num [hillRobertsonFixation, kimuraFixationFn, kimuraFixation]
  rw [hE]
  have hid : (1 - Real.exp (-(2 : ℝ))) / (1 - Real.exp (-(2 : ℝ)) ^ 2) =
      1 / (1 + Real.exp (-(2 : ℝ))) := by
    have h1 : 1 - Real.exp (-(2 : ℝ)) ^ 2 ≠ 0 := by
      exact (show 0 < 1 - Real.exp (-(2 : ℝ)) ^ 2 by nlinarith).ne'
    have h2 : 1 + Real.exp (-(2 : ℝ)) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-(2 : ℝ))).ne'
    field_simp
    ring
  rw [hid, ← mul_div_assoc, mul_one]
  exact (lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (-(2 : ℝ)))).2 (by linarith)

end Rhone.Diffusion
