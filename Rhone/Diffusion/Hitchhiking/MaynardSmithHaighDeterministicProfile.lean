/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-!
# Deterministic hitchhiking series

Source: maynard_smith_haigh1974, “sec. 2, eq. (8), p. 25”. -/

public section

namespace Rhone.Diffusion
open MeasureTheory Filter Set
open scoped Topology

/-- Source: maynard_smith_haigh1974, “sec. 2, eq. (8), p. 25”. -/
theorem maynardSmithHaigh_series_error_bound_and_tendsto_profile
    (p q c : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    let beta : ℝ := q * (1 - p) *
      (1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c)
    let summand : ℝ → ℕ → ℝ := fun epsilon n =>
      (1 - c * epsilon) ^ n /
        (1 - p + p * (1 + epsilon) ^ (n + 1))
    (∀ epsilon : ℝ, 0 < epsilon → c * epsilon < 1 →
      Summable (summand epsilon) ∧
      |c * epsilon * q * (1 - p) * (∑' n : ℕ, summand epsilon n) - beta| ≤
        q * (1 - p) * (c * epsilon / (1 - c * epsilon)) *
          (1 + (1 + c) ^ 2 / p)) ∧
      Filter.Tendsto
        (fun epsilon : ℝ =>
          c * epsilon * q * (1 - p) * (∑' n : ℕ, summand epsilon n))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds beta) := by
  intro beta summand
  have hp0 : 0 < p := hp.1
  have hpnon : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hsum (epsilon : ℝ) (he : 0 < epsilon) (hr : c * epsilon < 1) :
      Summable (summand epsilon) := by
    have hb : 0 < 1 + epsilon := by positivity
    have hbinv : (1 + epsilon)⁻¹ < 1 := (inv_lt_one₀ hb).mpr (by linarith)
    have hgeo := (summable_geometric_of_lt_one (inv_nonneg.mpr hb.le) hbinv).mul_left
      (1 / (p * (1 + epsilon)))
    apply Summable.of_nonneg_of_le (f := fun n : ℕ =>
      1 / (p * (1 + epsilon)) * ((1 + epsilon)⁻¹) ^ n) _ _ hgeo
    · intro n
      exact div_nonneg (pow_nonneg (by nlinarith [mul_nonneg hc he.le]) _)
        (add_nonneg hpnon (by positivity))
    · intro n
      have hnum : (1 - c * epsilon) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith) (by nlinarith [mul_nonneg hc he.le])
      have hd : 0 < 1 - p + p * (1 + epsilon) ^ (n + 1) :=
        add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (by positivity)
      calc
        summand epsilon n ≤ 1 / (1 - p + p * (1 + epsilon) ^ (n + 1)) :=
          div_le_div_of_nonneg_right hnum hd.le
        _ ≤ 1 / (p * (1 + epsilon) ^ (n + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hp.2])
        _ = _ := by rw [pow_succ, inv_pow]; field_simp
  by_cases hp1 : p = 1
  · have hb : beta = 0 := by simp [beta, hp1]
    constructor
    · intro epsilon he hr
      refine ⟨hsum epsilon he hr, ?_⟩
      simp [hp1, hb]
    · simpa only [hp1, sub_self, mul_zero, zero_mul, hb] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
          (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 0))
  have hpm : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp.2 hp1)
  let D : ℝ → ℝ := fun u => 1 - p + p * Real.exp u
  let F : ℝ → ℝ → ℝ := fun k u => Real.exp (-k * u) / D u
  let I : ℝ → ℝ := fun k => ∫ u in Ioi (0 : ℝ), F k u
  have hD (u : ℝ) : 0 < D u :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
  have hFc (k : ℝ) : Continuous (F k) := by
    dsimp only [F, D]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add (continuous_const.mul Real.continuous_exp)) (fun u => (hD u).ne')
  have hFpos (k u : ℝ) : 0 ≤ F k u :=
    (div_pos (Real.exp_pos _) (hD u)).le
  have hFbound (k : ℝ) (hk : 0 ≤ k) (u : ℝ) (hu : 0 ≤ u) :
      F k u ≤ Real.exp (-u) / p := by
    have hE : Real.exp (-k * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      F k u ≤ 1 / D u := div_le_div_of_nonneg_right hE (hD u).le
      _ ≤ 1 / (p * Real.exp u) := one_div_le_one_div_of_le
        (mul_pos hp.1 (Real.exp_pos u)) (by dsimp [D]; linarith [hp.2])
      _ = Real.exp (-u) / p := by rw [Real.exp_neg]; field_simp
  have hFI (k : ℝ) (hk : 0 ≤ k) : IntegrableOn (F k) (Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_neg_Ioi 0).div_const p).mono' (hFc k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFpos k u)] using hFbound k hk u hu.le
  have hIbound (k : ℝ) (hk : 0 ≤ k) : I k ∈ Icc (0 : ℝ) (1 / p) := by
    refine ⟨integral_nonneg fun u => hFpos k u, ?_⟩
    have hm := integral_mono_ae (hFI k hk) ((integrableOn_exp_neg_Ioi 0).div_const p)
      (show ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), F k u ≤ Real.exp (-u) / p from by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hFbound k hk u hu.le)
    have he : (∫ u in Ioi (0 : ℝ), Real.exp (-u) / p) = 1 / p := by
      rw [integral_div]
      have hx := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
      simpa using congrArg (fun z : ℝ => z / p) hx
    exact hm.trans_eq he
  have hProfileLimit (p q c : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1)
      (_hq : q ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
      let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
      let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
        (1 - y v) * Real.exp (-c * v)
      let b : ℝ → ℝ := fun u => Qf u + (1 - y u) * q * Real.exp (-c * u)
      Tendsto y atTop (𝓝 1) ∧
        Tendsto b atTop (𝓝 (q * (1 - p) *
          (1 - ∫ t in (0 : ℝ)..1,
            Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c))) := by
    intro y Qf b
    have hden (u : ℝ) : 0 < 1 - p + p * Real.exp u :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
    have hyc : Continuous y := by
      dsimp only [y]
      exact (continuous_const.mul Real.continuous_exp).div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        (fun u => (hden u).ne')
    have hynormal (u : ℝ) : y u = p / (p + (1 - p) * Real.exp (-u)) := by
      rw [Real.exp_neg]
      dsimp only [y]
      have he := (Real.exp_pos u).ne'
      have hd : p + (1 - p) * (Real.exp u)⁻¹ ≠ 0 :=
        (add_pos_of_pos_of_nonneg hp.1
          (mul_nonneg (sub_nonneg.mpr hp.2) (inv_nonneg.mpr (Real.exp_pos u).le))).ne'
      apply (div_eq_div_iff (hden u).ne' hd).mpr
      field_simp [he]
      ring
    have hylim : Tendsto y atTop (𝓝 1) := by
      have hd : Tendsto (fun u : ℝ => p + (1 - p) * Real.exp (-u)) atTop
          (𝓝 (p + (1 - p) * 0)) := tendsto_const_nhds.add
        (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
      have he := (show Tendsto (fun _ : ℝ => p) atTop (𝓝 p) from
        tendsto_const_nhds).div hd (by simpa only [mul_zero, add_zero] using hp.1.ne')
      have he' : Tendsto (fun u : ℝ => p / (p + (1 - p) * Real.exp (-u))) atTop
          (𝓝 1) := by simpa only [Pi.div_def, mul_zero, add_zero, div_self hp.1.ne'] using he
      exact he'.congr' (Eventually.of_forall fun u => (hynormal u).symm)
    refine ⟨hylim, ?_⟩
    by_cases hp1 : p = 1
    · have hyone (u : ℝ) : y u = 1 := by simp [y, hp1]
      have hbone : b = fun _ => (0 : ℝ) := by
        funext u
        simp only [b, Qf, hyone, sub_self, zero_mul, intervalIntegral.integral_zero,
          mul_zero, add_zero]
      simp only [hbone, hp1, sub_self, mul_zero, zero_mul]
      exact tendsto_const_nhds
    have hpm : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp.2 hp1)
    have hyd (u : ℝ) : HasDerivAt y (y u * (1 - y u)) u := by
      have he := Real.hasDerivAt_exp u
      have hd := ((he.const_mul p).div
        ((hasDerivAt_const u (1 - p)).add (he.const_mul p)) (hden u).ne')
      change HasDerivAt y
        ((p * Real.exp u * (1 - p + p * Real.exp u) -
          p * Real.exp u * (0 + p * Real.exp u)) / (1 - p + p * Real.exp u) ^ 2) u at hd
      convert hd using 1
      dsimp only [y]
      field_simp [(hden u).ne']
      ring
    have hyzero : y 0 = p := by simp [y]
    have hypos (u : ℝ) : 0 < y u := div_pos (mul_pos hp.1 (Real.exp_pos u)) (hden u)
    have hylt (u : ℝ) : y u < 1 := by
      apply (div_lt_one (hden u)).mpr
      linarith
    have hyge (u : ℝ) (hu : 0 ≤ u) : p ≤ y u := by
      apply (le_div_iff₀ (hden u)).mpr
      have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
      nlinarith [mul_nonneg (mul_nonneg hp.1.le hpm.le) (sub_nonneg.mpr he)]
    let z : ℝ → ℝ := fun u => (y u - p) / (1 - p)
    have hzc : Continuous z := (hyc.sub continuous_const).div_const _
    have hzd (u : ℝ) : HasDerivAt z (y u * (1 - y u) / (1 - p)) u :=
      ((hyd u).sub_const p).div_const _
    have hz0 : z 0 = 0 := by simp only [z, hyzero, sub_self, zero_div]
    have hzunit (u : ℝ) (hu : 0 ≤ u) : z u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr (hyge u hu)) hpm.le, ?_⟩
      exact (div_le_one hpm).mpr (by linarith [hylt u])
    have hzlim : Tendsto z atTop (𝓝 1) := by
      have he := (hylim.sub_const p).div_const (1 - p)
      simpa only [div_self hpm.ne'] using he
    let a : ℝ → ℝ := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hac : Continuous a := continuous_subtype_val.comp continuous_projIcc
    have haunit (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).property
    have hae (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a t = t := by
      dsimp only [a]
      rw [Set.projIcc_of_mem zero_le_one ht]
    let k : ℝ → ℝ := fun t => Real.rpow (p * (1 - a t) / (p + (1 - p) * a t)) c
    have hkc : Continuous k := by
      have hd (t : ℝ) : 0 < p + (1 - p) * a t :=
        add_pos_of_pos_of_nonneg hp.1 (mul_nonneg hpm.le (haunit t).1)
      exact ((continuous_const.mul (continuous_const.sub hac)).div
        (continuous_const.add (continuous_const.mul hac)) (fun t => (hd t).ne')).rpow_const
          (fun _ => Or.inr hc)
    have hkz (u : ℝ) (hu : 0 ≤ u) : k (z u) = Real.exp (-c * u) := by
      have hb : p * (1 - z u) / (p + (1 - p) * z u) = Real.exp (-u) := by
        rw [Real.exp_neg]
        dsimp only [z, y]
        field_simp [(hden u).ne', hpm.ne', (Real.exp_pos u).ne', hp.1.ne']
        ring
      dsimp only [k]
      rw [hae _ (hzunit u hu), hb, Real.rpow_eq_pow, ← Real.exp_mul]
      congr 1
      ring
    let H : ℝ → ℝ := fun u => (1 - y u) * Real.exp (-c * u)
    have hHc : Continuous H := (continuous_const.sub hyc).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hbd (u : ℝ) : HasDerivAt b (-q * Real.exp (-c * u) * y u * (1 - y u)) u := by
      have hE := (Real.hasDerivAt_exp (-c * u)).comp u
        ((hasDerivAt_id u).const_mul (-c))
      have hQ := ((hHc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul (c * q)
      have hb := hQ.add ((((hasDerivAt_const u 1).sub (hyd u)).mul_const q).mul hE)
      change HasDerivAt b (c * q * H u +
        ((0 - y u * (1 - y u)) * q * Real.exp (-c * u) +
          (1 - y u) * q * (Real.exp (-c * u) * (-c * 1)))) u at hb
      convert hb using 1
      dsimp only [H]
      ring
    let J : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, k v
    have hJd (t : ℝ) : HasDerivAt J (k t) t :=
      (hkc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hJc : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJd t).continuousAt
    let W : ℝ → ℝ := fun u => b u + q * (1 - p) * J (z u)
    have hWc : Continuous W := by
      have hbc : Continuous b := continuous_iff_continuousAt.mpr fun u => (hbd u).continuousAt
      exact hbc.add (continuous_const.mul (hJc.comp hzc))
    have hWd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt W 0 u := by
      have hd := (hbd u).add (((hJd (z u)).comp u (hzd u)).const_mul (q * (1 - p)))
      change HasDerivAt W (-q * Real.exp (-c * u) * y u * (1 - y u) +
        q * (1 - p) * (k (z u) * (y u * (1 - y u) / (1 - p)))) u at hd
      convert hd using 1
      rw [hkz u hu]
      field_simp [hpm.ne']
      ring
    have hWeq (u : ℝ) (hu : 0 ≤ u) : W u = W 0 := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hWc.continuousOn
        (fun v hv => hWd v hv.1.le) (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ => (0 : ℝ)) volume 0 u)
      simpa only [intervalIntegral.integral_zero, sub_eq_zero] using he.symm
    have hbexpr (u : ℝ) (hu : 0 ≤ u) : b u = q * (1 - p) * (1 - J (z u)) := by
      have he := hWeq u hu
      have hb0 : b 0 = (1 - p) * q := by simp [b, Qf, hyzero]
      have hJ0 : J (z 0) = 0 := by simp [J, hz0]
      dsimp only [W] at he
      rw [hb0, hJ0, mul_zero, add_zero] at he
      linarith only [he]
    have hJend : J 1 = ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      dsimp only [k]
      rw [hae t ht']
    have hlim' : Tendsto (fun u => q * (1 - p) * (1 - J (z u))) atTop
        (𝓝 (q * (1 - p) * (1 - J 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hJc.continuousAt.tendsto.comp hzlim))
    rw [hJend] at hlim'
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (hbexpr u hu).symm
  have hBeta (k : ℝ) (hk : 0 ≤ k) :
      k * I k = 1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) k := by
    let y : ℝ → ℝ := fun u => p * Real.exp u / D u
    have hyl := (hProfileLimit p 1 k hp (by norm_num) hk).1
    have hbl := (hProfileLimit p 1 k hp (by norm_num) hk).2
    have hyeq (u : ℝ) : 1 - y u = (1 - p) / D u := by
      dsimp only [y, D]
      field_simp [(hD u).ne']
      ring
    have hyone (u : ℝ) : 0 ≤ 1 - y u := by rw [hyeq]; positivity
    have htail : Tendsto (fun u : ℝ => (1 - y u) * Real.exp (-k * u))
        atTop (𝓝 0) := by
      apply squeeze_zero'
      · exact Eventually.of_forall fun u => mul_nonneg (hyone u) (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_le_of_le_one_right (hyone u) (Real.exp_le_one_iff.mpr (by nlinarith))
      · simpa only [sub_self] using (tendsto_const_nhds.sub hyl :
          Tendsto (fun u : ℝ => 1 - y u) atTop (𝓝 (1 - 1)))
    have hHu : (fun u : ℝ => (1 - y u) * Real.exp (-k * u)) =
        fun u => (1 - p) * F k u := by
      funext u
      rw [hyeq]
      dsimp only [F]
      ring
    have hHint : IntegrableOn (fun u : ℝ => (1 - y u) * Real.exp (-k * u))
        (Ioi (0 : ℝ)) := by rw [hHu]; exact (hFI k hk).const_mul _
    have hHil := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hHint tendsto_id
    have hHil' : Tendsto
        (fun u : ℝ => k * ∫ v in (0 : ℝ)..u, (1 - y v) * Real.exp (-k * v))
        atTop (𝓝 (k * ((1 - p) * I k))) := by
      simpa only [hHu, integral_const_mul, id_eq, I] using hHil.const_mul k
    have hbl' : Tendsto
        (fun u : ℝ => k * (∫ v in (0 : ℝ)..u, (1 - y v) * Real.exp (-k * v)) +
          (1 - y u) * Real.exp (-k * u)) atTop
        (𝓝 ((1 - p) * (1 - ∫ t in (0 : ℝ)..1,
          Real.rpow (p * (1 - t) / (p + (1 - p) * t)) k))) := by
      simpa only [mul_one, one_mul] using hbl
    have he := tendsto_nhds_unique (hHil'.add htail) hbl'
    change k * ((1 - p) * I k) + 0 =
      (1 - p) * (1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) k) at he
    nlinarith only [he, hpm]
  have hFanti (k : ℝ) (hk : 0 ≤ k) : Antitone (F k) := by
    intro u v huv
    have hn : Real.exp (-k * v) ≤ Real.exp (-k * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hd : D u ≤ D v := by
      dsimp only [D]
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) hp0.le]
    exact div_le_div₀ (Real.exp_pos _).le hn (hD u) hd
  have hIdiff (a k : ℝ) (hk : 0 ≤ k) (hka : k ≤ a) :
      I k - I a ∈ Icc (0 : ℝ) ((a - k) / p) := by
    have ha : 0 ≤ a := hk.trans hka
    have hdiff (u : ℝ) (hu : 0 ≤ u) :
        0 ≤ F k u - F a u ∧
        F k u - F a u ≤
          (Real.exp (-(k + 1) * u) - Real.exp (-(a + 1) * u)) / p := by
      have hn : Real.exp (-a * u) ≤ Real.exp (-k * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hd : p * Real.exp u ≤ D u := by dsimp only [D]; linarith [hp.2]
      constructor
      · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hn (hD u).le)
      · rw [show F k u - F a u =
          (Real.exp (-k * u) - Real.exp (-a * u)) / D u by
            dsimp only [F]; ring]
        calc
          _ ≤ (Real.exp (-k * u) - Real.exp (-a * u)) /
              (p * Real.exp u) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hn)
              (mul_pos hp0 (Real.exp_pos u)) hd
          _ = _ := by
            rw [show -(k + 1) * u = -k * u + -u by ring,
              show -(a + 1) * u = -a * u + -u by ring,
              Real.exp_add, Real.exp_add, Real.exp_neg]
            field_simp
    have hEk := integrableOn_exp_mul_Ioi (a := -(k + 1)) (by linarith) 0
    have hEa := integrableOn_exp_mul_Ioi (a := -(a + 1)) (by linarith) 0
    have hIE (z : ℝ) (hz : 0 ≤ z) :
        (∫ u in Ioi (0 : ℝ), Real.exp (-(z + 1) * u)) = 1 / (z + 1) := by
      rw [integral_exp_mul_Ioi (a := -(z + 1)) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp
    have hn : 0 ≤ ∫ u in Ioi (0 : ℝ), F k u - F a u := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hdiff u hu.le).1
    have hm := integral_mono_ae ((hFI k hk).sub (hFI a ha))
      ((hEk.sub hEa).div_const p)
      (show ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), F k u - F a u ≤
        (Real.exp (-(k + 1) * u) - Real.exp (-(a + 1) * u)) / p from by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact (hdiff u hu.le).2)
    simp only [Pi.sub_apply] at hm
    rw [integral_sub (hFI k hk) (hFI a ha)] at hn hm
    rw [integral_div, integral_sub hEk hEa, hIE k hk, hIE a ha] at hm
    refine ⟨hn, hm.trans ?_⟩
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [show 1 / (k + 1) - 1 / (a + 1) =
      (a - k) / ((k + 1) * (a + 1)) by field_simp; ring]
    have hprod : 1 ≤ (k + 1) * (a + 1) := by nlinarith
    have hpos : 0 < (k + 1) * (a + 1) := by positivity
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  have hLog (c epsilon : ℝ) (hc : 0 ≤ c) (hepsilon : 0 < epsilon)
      (hce : c * epsilon < 1) :
      let h := Real.log (1 + epsilon)
      let a := -Real.log (1 - c * epsilon) / h
      let A := c * epsilon / (h * (1 - c * epsilon))
      0 < h ∧
        a ∈ Set.Icc c (c + c * epsilon * (1 + c) / (1 - c * epsilon)) ∧
        A ∈ Set.Icc c (c + c * epsilon * (1 + c) / (1 - c * epsilon)) := by
    let h := Real.log (1 + epsilon)
    let y := 1 - c * epsilon
    let k := -Real.log y
    have hx : 0 < 1 + epsilon := by linarith
    have hy : 0 < y := by dsimp only [y]; linarith
    have hh : 0 < h := Real.log_pos (by linarith)
    have hhupper : h ≤ epsilon := by
      have he := Real.log_le_sub_one_of_pos hx
      dsimp only [h]
      linarith only [he]
    have hhlower : epsilon / (1 + epsilon) ≤ h := by
      have he := Real.one_sub_inv_le_log_of_pos hx
      have heq : 1 - (1 + epsilon)⁻¹ = epsilon / (1 + epsilon) := by
        field_simp [hx.ne']
        ring_nf
      rwa [heq] at he
    have hklower : c * epsilon ≤ k := by
      have he := Real.log_le_sub_one_of_pos hy
      dsimp only [k,y] at *
      linarith only [he]
    have hkupper : k ≤ c * epsilon / y := by
      have he := Real.one_sub_inv_le_log_of_pos hy
      have heq : 1 - y⁻¹ = -(c * epsilon / y) := by
        field_simp [hy.ne']
        dsimp only [y]
        ring_nf
      rw [heq] at he
      dsimp only [k]
      linarith only [he]
    have halower : c ≤ k / h := by
      apply (le_div_iff₀ hh).mpr
      exact (mul_le_mul_of_nonneg_left hhupper hc).trans hklower
    have haA : k / h ≤ c * epsilon / (h * y) := by
      calc
        _ ≤ (c * epsilon / y) / h := div_le_div_of_nonneg_right hkupper hh.le
        _ = _ := by ring_nf
    have hAupper : c * epsilon / (h * y) ≤ c * (1 + epsilon) / y := by
      apply (div_le_iff₀ (mul_pos hh hy)).mpr
      have heps := (div_le_iff₀ hx).mp hhlower
      calc
        _ ≤ c * (h * (1 + epsilon)) := mul_le_mul_of_nonneg_left heps hc
        _ = _ := by field_simp [hy.ne',hh.ne']
    have heq : c * (1 + epsilon) / y =
        c + c * epsilon * (1 + c) / y := by
      field_simp [hy.ne']
      dsimp only [y]
      ring_nf
    change 0 < h ∧
      k / h ∈ Set.Icc c (c + c * epsilon * (1 + c) / y) ∧
      c * epsilon / (h * y) ∈ Set.Icc c (c + c * epsilon * (1 + c) / y)
    rw [heq] at hAupper
    exact ⟨hh, ⟨halower, haA.trans hAupper⟩, ⟨halower.trans haA,hAupper⟩⟩
  have hmesh (k h : ℝ) (hk : 0 ≤ k) (hh : 0 < h) :
      let S := h * ∑' n : ℕ, F k (h * (n + 1))
      0 ≤ I k - S ∧ I k - S ≤ h := by
    intro S
    let f : ℝ → ℝ := fun u => F k (h * u)
    have hanti : AntitoneOn f (Ici 0) := by
      intro u _ v _ huv
      exact hFanti k hk (mul_le_mul_of_nonneg_left huv hh.le)
    have hint : IntegrableOn f (Ioi 0) := by
      apply (integrableOn_Ioi_comp_mul_left_iff (F k) 0 hh).mpr
      simpa only [mul_zero] using hFI k hk
    have hnon : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u := fun u _ => hFpos k _
    have hsumf := hanti.summable_of_integrableOn_Ioi_zero hint hnon
    have hupper := hanti.tsum_add_one_le_integral hint hnon
    have hlower := hanti.integral_le_tsum hsumf hnon
    have hscale : h * (∫ u in Ioi (0 : ℝ), f u) = I k := by
      simpa only [f, mul_zero, smul_eq_mul, I] using
        integral_comp_mul_left_Ioi' (F k) 0 hh
    have hzero : f 0 = 1 := by simp [f, F, D]
    rw [hsumf.tsum_eq_zero_add] at hlower
    simp only [Nat.cast_zero, hzero] at hlower
    have hupper' := mul_le_mul_of_nonneg_left hupper hh.le
    have hlower' := mul_le_mul_of_nonneg_left hlower hh.le
    dsimp only [f] at hupper' hlower'
    push_cast at hupper' hlower'
    dsimp only [S]
    constructor <;> nlinarith only [hupper', hlower', hscale]
  have hbound (epsilon : ℝ) (he : 0 < epsilon) (hr : c * epsilon < 1) :
      |c * epsilon * q * (1 - p) * (∑' n : ℕ, summand epsilon n) - beta| ≤
        q * (1 - p) * (c * epsilon / (1 - c * epsilon)) *
          (1 + (1 + c) ^ 2 / p) := by
    let h := Real.log (1 + epsilon)
    let a := -Real.log (1 - c * epsilon) / h
    let A := c * epsilon / (h * (1 - c * epsilon))
    let S := h * ∑' n : ℕ, F a (h * (n + 1))
    obtain ⟨hh, ha, hA⟩ := hLog c epsilon hc he hr
    change 0 < h at hh
    change a ∈ Icc c (c + c * epsilon * (1 + c) / (1 - c * epsilon)) at ha
    change A ∈ Icc c (c + c * epsilon * (1 + c) / (1 - c * epsilon)) at hA
    have hy : 0 < 1 - c * epsilon := sub_pos.mpr hr
    have hx : 0 < 1 + epsilon := by positivity
    have haterm (n : ℕ) : F a (h * (n + 1)) =
        (1 - c * epsilon) * summand epsilon n := by
      have hn : -a * (h * (n + 1)) = (n + 1) * Real.log (1 - c * epsilon) := by
        dsimp only [a]; field_simp
      have hd : Real.exp (h * (n + 1)) = (1 + epsilon) ^ (n + 1) := by
        rw [mul_comm]
        norm_cast
        rw [Real.exp_nat_mul, Real.exp_log hx]
      dsimp only [F, D]
      rw [hn, hd]
      have hexp : Real.exp (((n : ℝ) + 1) * Real.log (1 - c * epsilon)) =
          (1 - c * epsilon) ^ (n + 1) := by
        norm_cast
        rw [Real.exp_nat_mul, Real.exp_log hy]
      rw [hexp, pow_succ]
      dsimp only [summand]
      ring
    have hseries : c * epsilon * (∑' n : ℕ, summand epsilon n) = A * S := by
      dsimp only [S]
      simp_rw [haterm]
      rw [tsum_mul_left]
      dsimp only [A]
      field_simp
    have hB : beta = q * (1 - p) * (c * I c) := by
      rw [hBeta c hc]
    have hS := hmesh a h (hc.trans ha.1) hh
    change 0 ≤ I a - S ∧ I a - S ≤ h at hS
    have hdiff := hIdiff a c hc ha.1
    have hIc := hIbound c hc
    have hA0 : 0 ≤ A := hc.trans hA.1
    have hscale : A * h = c * epsilon / (1 - c * epsilon) := by
      dsimp only [A]; field_simp
    have habs : |A * S - c * I c| ≤
        A * h + (A - c) / p + c * ((a - c) / p) := by
      have h1 : |A * (S - I a)| ≤ A * h := by
        rw [abs_mul, abs_of_nonneg hA0, abs_sub_comm, abs_of_nonneg hS.1]
        exact mul_le_mul_of_nonneg_left hS.2 hA0
      have h2 : |(A - c) * I a| ≤ (A - c) / p := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hA.1),
          abs_of_nonneg (hIbound a (hc.trans ha.1)).1]
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left (hIbound a (hc.trans ha.1)).2
            (sub_nonneg.mpr hA.1)
      have h3 : |c * (I a - I c)| ≤ c * ((a - c) / p) := by
        rw [abs_mul, abs_of_nonneg hc, abs_sub_comm, abs_of_nonneg hdiff.1]
        exact mul_le_mul_of_nonneg_left hdiff.2 hc
      calc
        _ = |A * (S - I a) + (A - c) * I a + c * (I a - I c)| := by congr 1; ring
        _ ≤ |A * (S - I a) + (A - c) * I a| + |c * (I a - I c)| := abs_add_le _ _
        _ ≤ _ := by linarith only [abs_add_le (A * (S - I a)) ((A - c) * I a), h1,h2,h3]
    have hconst : A * h + (A - c) / p + c * ((a - c) / p) ≤
        (c * epsilon / (1 - c * epsilon)) * (1 + (1 + c)^2 / p) := by
      have h1 := div_le_div_of_nonneg_right (show A - c ≤
        c * epsilon * (1 + c) / (1 - c * epsilon) by linarith only [hA.2]) hp0.le
      have h2 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (show a - c ≤
          c * epsilon * (1 + c) / (1 - c * epsilon) by linarith only [ha.2]) hp0.le) hc
      rw [hscale]
      calc
        _ ≤ c * epsilon / (1 - c * epsilon) +
            (c * epsilon * (1 + c) / (1 - c * epsilon)) / p +
            c * ((c * epsilon * (1 + c) / (1 - c * epsilon)) / p) := by linarith only [h1,h2]
        _ = _ := by ring
    rw [hB, show c * epsilon * q * (1 - p) * (∑' n : ℕ, summand epsilon n) =
      q * (1 - p) * (A * S) by rw [← hseries]; ring]
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hq.1 hpnon)]
    exact (mul_le_mul_of_nonneg_left (habs.trans hconst) (mul_nonneg hq.1 hpnon)).trans_eq
      (by ring)
  constructor
  · exact fun epsilon he hr => ⟨hsum epsilon he hr, hbound epsilon he hr⟩
  · have hid : Tendsto (fun epsilon : ℝ => epsilon)
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 0) := nhdsWithin_le_nhds
    have hce : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), c * epsilon < 1 := by
      have ht : Tendsto (fun epsilon : ℝ => c * epsilon)
          (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 (c * 0)) := tendsto_const_nhds.mul hid
      exact ht.eventually (gt_mem_nhds (by simp))
    have hlim : Tendsto (fun epsilon : ℝ =>
        q * (1 - p) * (c * epsilon / (1 - c * epsilon)) * (1 + (1+c)^2 / p))
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 0) := by
      convert (((tendsto_const_nhds.mul hid).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hid))
          (by norm_num : (1 : ℝ) - c*0 ≠ 0)).const_mul
          (q*(1-p))).mul_const (1+(1+c)^2/p) using 1; simp
    have habslim : Tendsto (fun epsilon : ℝ =>
        |c * epsilon * q * (1 - p) * (∑' n : ℕ, summand epsilon n) - beta|)
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        ?_ hlim
      filter_upwards [self_mem_nhdsWithin, hce] with epsilon he hr
      exact hbound epsilon he hr
    exact (tendsto_iff_norm_sub_tendsto_zero).mpr (by simpa only [Real.norm_eq_abs] using habslim)

end Rhone.Diffusion
