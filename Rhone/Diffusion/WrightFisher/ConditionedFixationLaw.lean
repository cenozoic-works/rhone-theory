/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.FixationProbability
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The neutral Wright–Fisher law conditioned on fixation

Source: durrett2008, “Example 7.28”; durrett2008, sec. 7.9, pp. 287–288. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

/--
Source: durrett2008, “Example 7.28”; durrett2008, sec. 7.9, pp. 287–288. -/
theorem IsWrightFisherDiffusionLaw.integral_cond_first_one_cylinder
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x)
    (t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ t)
    (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, h (fun j => w (r j))
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      (∫ w, w t * h (fun j => w (r j)) ∂P) / x := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let F : Set C(ℝ≥0, ℝ) := wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero
  have hmass : P F = ENNReal.ofReal x := hP.first_one_before_zero_probability
  have hmass0 : P F ≠ 0 := by rw [hmass]; exact (ENNReal.ofReal_pos.mpr hx).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond P F) :=
    ProbabilityTheory.cond_isProbabilityMeasure hmass0
  let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
  have hH : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hbound (u : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ‖clampUnit (w u) * H w‖ ≤ ‖h‖ := by
    have hh : ‖clampUnit (w u)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (clampUnit_mem _).1]
      exact (clampUnit_mem _).2
    simpa only [one_mul] using (norm_mul_le _ _).trans
      (mul_le_mul hh (hHb w) (norm_nonneg _) zero_le_one)
  have hint (u : ℝ≥0) : Integrable (fun w => clampUnit (w u) * H w) P :=
    (integrable_const ‖h‖).mono'
      ((continuous_clampUnit.comp (continuous_eval_const u)).mul hH).aestronglyMeasurable
      (Eventually.of_forall (hbound u))
  have hraw (u : ℝ≥0) : Integrable (fun w => w u * H w) P :=
    (hint u).congr (hP.mem.mono fun w hw => by simp only [clampUnit_of_mem (hw u)])
  have hmean (u : ℝ≥0) (htu : t ≤ u) :
      (∫ w, clampUnit (w u) * H w ∂P) = ∫ w, w t * H w ∂P := by
    have hm := hP.martingale (fun y => (X : ℝ[X]).eval y) ⟨X, rfl⟩
      t u htu k r hr h
    have hgen : wfGenerator (fun y : ℝ => y) = fun _ => 0 := by
      funext y
      simpa only [eval_X] using (show wfGenerator (fun z => (X : ℝ[X]).eval z) y = 0 from by
        rw [wfGenerator_eval]
        simp)
    simp only [eval_X] at hm
    simp only [hgen, intervalIntegral.integral_zero, sub_zero] at hm
    change (∫ w, (w u - w t) * H w ∂P) = 0 at hm
    simp_rw [sub_mul] at hm
    rw [integral_sub (hraw u) (hraw t)] at hm
    rw [integral_congr_ae (g := fun w => w u * H w)
      (hP.mem.mono fun w hw => by simp only [clampUnit_of_mem (hw u)])]
    exact sub_eq_zero.mp hm
  have hlimit : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => clampUnit (w (n : ℝ≥0)))
      atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hP.boundary_absorbing_ae, hP.boundary_hit_ae] with w hab hhit
    have heventually (t : ℝ≥0) (c : ℝ) (hconst : ∀ u, t ≤ u → w u = c) :
        ∀ᶠ n : ℕ in atTop, w (n : ℝ≥0) = c := by
      filter_upwards [eventually_ge_atTop ⌈(t : ℝ)⌉₊] with n hn
      apply hconst
      have hn' : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact_mod_cast (Nat.le_ceil (t : ℝ)).trans hn'
    by_cases hwF : w ∈ F
    · obtain ⟨t, ht, _⟩ := (show ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0 from hwF)
      have hev := heventually t 1 (fun u htu => hab.2 t u htu ht)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      simp [hn, Set.indicator_of_mem hwF, clampUnit_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
    · obtain ⟨t, ht | ht⟩ := hhit
      · have hev := heventually t 0 (fun u htu => hab.1 t u htu ht)
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with n hn
        simp [hn, Set.indicator_of_notMem hwF,
          clampUnit_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
      · exfalso
        apply hwF
        refine ⟨t, ht, ?_⟩
        intro u hut hu
        have hz := hab.1 u t hut hu
        linarith
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun n => ((continuous_clampUnit.comp
      (continuous_eval_const (n : ℝ≥0))).mul hH).aestronglyMeasurable)
    (integrable_const ‖h‖) (fun n => Eventually.of_forall (hbound (n : ℝ≥0)))
    (hlimit.mono fun w hw => hw.mul_const (H w))
  have hmeanlim : Tendsto (fun n : ℕ => ∫ w, clampUnit (w (n : ℝ≥0)) * H w ∂P)
      atTop (𝓝 (∫ w, w t * H w ∂P)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈(t : ℝ)⌉₊] with n hn
    symm
    apply hmean
    have hn' : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (Nat.le_ceil (t : ℝ)).trans hn'
  have heq : (∫ w, F.indicator H w ∂P) = ∫ w, w t * H w ∂P := by
    have he := tendsto_nhds_unique hlim hmeanlim
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by by_cases hw : w ∈ F <;> simp [hw]
  change (∫ w, H w ∂ProbabilityTheory.cond P F) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, hmass,
    ENNReal.toReal_ofReal hx.le, smul_eq_mul, ← integral_indicator hF, heq]
  exact inv_mul_eq_div _ _

/-- Source: durrett2008, “Example 7.28”; durrett2008, eq. (7.54), p. 288. -/
theorem IsWrightFisherDiffusionLaw.cond_first_one_isMutationLaw
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x) :
    IsWrightFisherSelectionMutationDiffusionLaw 0 2 0 x
      (ProbabilityTheory.cond P wfFirstOneBeforeZero) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let Q := ProbabilityTheory.cond P wfFirstOneBeforeZero
  have hmass : P wfFirstOneBeforeZero = ENNReal.ofReal x :=
    hP.first_one_before_zero_probability
  have hmass0 : P wfFirstOneBeforeZero ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hx).ne'
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hmass0
  have hAC : Q ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hQmem : ∀ᵐ w ∂Q, ∀ t, w t ∈ Icc (0 : ℝ) 1 := hAC.ae_le hP.mem
  refine ⟨inferInstance, hAC.ae_le hP.start, hQmem, ?_⟩
  rintro _ ⟨p, rfl⟩ s t hst k r hr h
  let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
  have hH : Continuous H := h.continuous.comp
    (continuous_pi fun j => continuous_eval_const (r j))
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hdensity (u : ℝ≥0) (hsu : s ≤ u) (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ w, g (w u) * H w ∂Q) = (∫ w, w u * g (w u) * H w ∂P) / x := by
    let G : ℝ →ᵇ ℝ :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun z : Icc (0 : ℝ) 1 => g z, hg.comp continuous_subtype_val⟩).compContinuous
          ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
    let K : (Fin (k + 1) → ℝ) →ᵇ ℝ :=
      G.compContinuous ⟨fun z => z 0, continuous_apply 0⟩ *
        h.compContinuous ⟨fun z j => z j.succ, continuous_pi fun j => continuous_apply j.succ⟩
    let r' : Fin (k + 1) → ℝ≥0 := Fin.cons u r
    have hK (w : C(ℝ≥0, ℝ)) :
        K (fun j => w (r' j)) = g (clampUnit (w u)) * H w := by
      rfl
    have hd := hP.integral_cond_first_one_cylinder hx u (k + 1) r'
      (fun j => Fin.cases (le_refl u) (fun i => (hr i).trans hsu) j) K
    calc
      (∫ w, g (w u) * H w ∂Q) = ∫ w, K (fun j => w (r' j)) ∂Q := by
        apply integral_congr_ae
        filter_upwards [hQmem] with w hw
        rw [hK, clampUnit_of_mem (hw u)]
      _ = (∫ w, w u * K (fun j => w (r' j)) ∂P) / x := hd
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hP.mem] with w hw
        rw [hK, clampUnit_of_mem (hw u)]
        ring
  have hint (μ : Measure C(ℝ≥0, ℝ)) (hμ : IsProbabilityMeasure μ)
      (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ Icc (0 : ℝ) 1)
      (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ≥0) :
      Integrable (fun w => g (w u) * H w) μ := by
    have := hμ
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    apply Integrable.mono' (integrable_const (|B| * ‖h‖))
      ((hg.comp (continuous_eval_const u)).mul hH).aestronglyMeasurable
    filter_upwards [hmem] with w hw
    change ‖g (w u) * H w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hB _ (hw u)).trans (le_abs_self B)) (hHb w)
      (norm_nonneg _) (abs_nonneg _)
  have hprod (μ : Measure C(ℝ≥0, ℝ)) (hμ : IsProbabilityMeasure μ)
      (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ Icc (0 : ℝ) 1)
      (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (Function.uncurry fun (u : ℝ) (w : C(ℝ≥0, ℝ)) =>
        g (w u.toNNReal) * H w) ((volume.restrict (uIoc (s : ℝ) t)).prod μ) := by
    have := hμ
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) t)) := by
      rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)]
      infer_instance
    have hc : Continuous fun z : ℝ × C(ℝ≥0, ℝ) => g (z.2 z.1.toNNReal) * H z.2 :=
      (hg.comp (continuous_eval.comp
        (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
          (hH.comp continuous_snd)
    apply Integrable.mono' (integrable_const (|B| * ‖h‖)) hc.aestronglyMeasurable
    have hae := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (uIoc (s : ℝ) t)) (ν := μ)).ae hmem
    filter_upwards [hae] with z hz
    change ‖g (z.2 z.1.toNNReal) * H z.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hB _ (hz _)).trans (le_abs_self B)) (hHb z.2)
      (norm_nonneg _) (abs_nonneg _)
  have htime (μ : Measure C(ℝ≥0, ℝ)) (hμ : IsProbabilityMeasure μ)
      (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ Icc (0 : ℝ) 1)
      (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun w => (∫ u in (s : ℝ)..t, g (w u.toNNReal)) * H w) μ := by
    have := hμ
    have hh : Integrable (fun w : C(ℝ≥0, ℝ) =>
        ∫ u in (s : ℝ)..t, g (w u.toNNReal) * H w) μ := by
      simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst),
        uIoc_of_le (show (s : ℝ) ≤ t from hst), Function.uncurry_apply_pair]
        using (hprod μ hμ hmem g hg).integral_prod_right
    simpa only [intervalIntegral.integral_mul_const] using hh
  have hswap (μ : Measure C(ℝ≥0, ℝ)) (hμ : IsProbabilityMeasure μ)
      (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ Icc (0 : ℝ) 1)
      (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ w, (∫ u in (s : ℝ)..t, g (w u.toNNReal)) * H w ∂μ) =
        ∫ u in (s : ℝ)..t, ∫ w, g (w u.toNNReal) * H w ∂μ := by
    rw [intervalIntegral_integral_swap (hprod μ hμ hmem g hg)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => (intervalIntegral.integral_mul_const (H w) _).symm
  let A : ℝ → ℝ := wfSelectionMutationGenerator 0 2 0 (fun z => p.eval z)
  have hA : Continuous A := by
    have he : A = fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
        (1 - z) * p.derivative.eval z := by
      funext z
      dsimp only [A]
      rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
      ring
    rw [he]
    fun_prop
  have hxA : Continuous fun z => z * A z := continuous_id.mul hA
  have hpA (z : ℝ) : wfGenerator (fun y => (X * p).eval y) z = z * A z := by
    rw [wfGenerator_eval]
    dsimp only [A]
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    simp only [
      derivative_mul, derivative_X, derivative_add,
      eval_add, eval_mul, eval_X, one_mul, zero_mul, zero_add]
    ring
  have hm := hP.martingale (fun y => (X * p).eval y) ⟨X * p, rfl⟩ s t hst k r hr h
  simp only [hpA] at hm
  simp only [eval_mul, eval_X] at hm
  change (∫ w, (w t * p.eval (w t) - w s * p.eval (w s) -
    ∫ u in (s : ℝ)..t, w u.toNNReal * A (w u.toNNReal)) * H w ∂P) = 0 at hm
  simp_rw [sub_mul] at hm
  have hiP (u : ℝ≥0) : Integrable (fun w => w u * p.eval (w u) * H w) P := by
    exact hint P inferInstance hP.mem (fun z => z * p.eval z)
      (continuous_id.mul p.continuous) u
  have hiPA : Integrable
      (fun w => (∫ u in (s : ℝ)..t, w u.toNNReal * A (w u.toNNReal)) * H w) P :=
    htime P inferInstance hP.mem _ hxA
  have eP := integral_sub ((hiP t).sub (hiP s)) hiPA
  simp only [Pi.sub_apply] at eP
  rw [eP, integral_sub (hiP t) (hiP s), hswap P inferInstance hP.mem _ hxA] at hm
  change (∫ w, (p.eval (w t) - p.eval (w s) -
    ∫ u in (s : ℝ)..t, A (w u.toNNReal)) * H w ∂Q) = 0
  simp_rw [sub_mul]
  have hiQ (u : ℝ≥0) : Integrable (fun w => p.eval (w u) * H w) Q :=
    hint Q inferInstance hQmem _ p.continuous u
  have eQ := integral_sub ((hiQ t).sub (hiQ s)) (htime Q inferInstance hQmem _ hA)
  simp only [Pi.sub_apply] at eQ
  rw [eQ, integral_sub (hiQ t) (hiQ s), hswap Q inferInstance hQmem _ hA,
    hdensity t hst _ p.continuous, hdensity s le_rfl _ p.continuous]
  have hi : (∫ u in (s : ℝ)..t, ∫ w, A (w u.toNNReal) * H w ∂Q) =
      (∫ u in (s : ℝ)..t, ∫ w, w u.toNNReal * A (w u.toNNReal) * H w ∂P) / x := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u hu
    apply hdensity _ _ _ hA
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    change (s : ℝ) ≤ (u.toNNReal : ℝ)
    rw [Real.coe_toNNReal u (s.coe_nonneg.trans hu.1)]
    exact hu.1
  rw [hi]
  rw [← sub_div, ← sub_div, hm, zero_div]

end Rhone.Diffusion
