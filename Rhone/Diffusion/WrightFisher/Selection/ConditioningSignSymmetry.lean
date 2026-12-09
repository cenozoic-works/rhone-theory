/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.Conditioning
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selection sign symmetry under successful fixation conditioning -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

set_option maxHeartbeats 800000 in
theorem IsWrightFisherSelectionMutationDiffusionLaw.cond_first_one_eq_neg_selection
    {sigma x : ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw (-sigma) 0 0 x Q)
    (hx : 0 < x) :
    ProbabilityTheory.cond P
        {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      ProbabilityTheory.cond Q
        {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} := by
  classical
  let E := C(ℝ≥0, ℝ)
  let F : Set E := wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let D : ℝ → ℝ := fun z => Real.exp ((-(2 * sigma)) * (z - x))
  let a : ℝ := Real.exp ((-(2 * sigma)) * (1 - x))
  let b : ℝ := Real.exp (2 * sigma * x)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hD2 : ContDiff ℝ 2 D := by dsimp only [D]; fun_prop
  have hDx : D x = 1 := by simp only [D, sub_self, mul_zero, Real.exp_zero]
  have hscale (z : ℝ) : D z = b + (a - b) * kimuraFixationFn sigma z := by
    by_cases hs : sigma = 0
    · simp [D, a, b, hs]
    · have hn : 1 - Real.exp (-(2 * sigma)) ≠ 0 := by
        intro hh
        have he : Real.exp (-(2 * sigma)) = Real.exp 0 := by rw [Real.exp_zero]; linarith
        have hz := Real.exp_injective he
        exact hs (by linarith)
      rw [kimuraFixationFn_of_ne hs]
      unfold kimuraFixation
      have he (z : ℝ) : Real.exp ((-(2 * sigma)) * (z - x)) =
          Real.exp (2 * sigma * x) * Real.exp (-(2 * sigma * z)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [D, a, b]
      rw [he z, he 1]
      field_simp
      ring
  obtain ⟨_, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry sigma
  have hk : 0 < kimuraFixationFn sigma x :=
    (mul_pos hm hx).trans_le (hgeo x hP.start_mem).2.2.1
  have hmass : P F = ENNReal.ofReal (kimuraFixationFn sigma x) :=
    hP.first_one_before_zero_probability
  let ca := ENNReal.ofReal a
  let cb := ENNReal.ofReal b
  let R : Measure E := ca • P.restrict F + cb • P.restrict Fᶜ
  have hca0 : ca ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hcat : ca ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcbt : cb ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ca • P.restrict F) := (P.restrict F).smul_finite hcat
  have : IsFiniteMeasure (cb • P.restrict Fᶜ) := (P.restrict Fᶜ).smul_finite hcbt
  have : IsFiniteMeasure R := by dsimp only [R]; infer_instance
  have hAC : R ≪ P :=
    ((Measure.absolutelyContinuous_restrict).smul_left ca).add_left
      ((Measure.absolutelyContinuous_restrict).smul_left cb)
  have hRmem := hAC.ae_le hP.mem
  have hRDensity (t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ t)
      (h : (Fin k → ℝ) →ᵇ ℝ) :
      (∫ w, h (fun j => w (r j)) ∂R) =
        ∫ w, D (w t) * h (fun j => w (r j)) ∂P := by
    let H : E → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHi (M : Measure E) [IsFiniteMeasure M] : Integrable H M :=
      Integrable.of_bound hHc.aestronglyMeasurable ‖h‖
        (Eventually.of_forall fun w => h.norm_coe_le_norm _)
    have hkHi : Integrable (fun w : E => kimuraFixationFn sigma (w t) * H w) P := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((kimuraFixationFn_geometry sigma).1.continuous.continuousOn
          (s := Icc (0 : ℝ) 1))
      apply Integrable.of_bound
        ((((kimuraFixationFn_geometry sigma).1.continuous.comp
          (continuous_eval_const t)).mul hHc).aestronglyMeasurable) (|B| * ‖h‖)
      filter_upwards [hP.mem] with w hw
      change ‖kimuraFixationFn sigma (w t) * H w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((hB _ (hw t)).trans (le_abs_self B))
        (h.norm_coe_le_norm _) (norm_nonneg _) (abs_nonneg B)
    have hd := hP.integral_cond_first_one_cylinder hx t k r hr h
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      hmass, ENNReal.toReal_ofReal hk.le, smul_eq_mul] at hd
    have hdF : (∫ w in F, H w ∂P) =
        ∫ w, kimuraFixationFn sigma (w t) * H w ∂P := by
      have he := congrArg (fun z : ℝ => z * kimuraFixationFn sigma x) hd
      change ((kimuraFixationFn sigma x)⁻¹ * (∫ w in F, H w ∂P)) *
          kimuraFixationFn sigma x =
        ((∫ w, kimuraFixationFn sigma (w t) * H w ∂P) /
          kimuraFixationFn sigma x) * kimuraFixationFn sigma x at he
      field_simp [hk.ne'] at he
      exact he
    have hiD : Integrable (fun w : E => D (w t) * H w) P := by
      apply ((hHi P).const_mul b |>.add (hkHi.const_mul (a - b))).congr
      filter_upwards [] with w
      change b * H w + (a - b) * (kimuraFixationFn sigma (w t) * H w) = D (w t) * H w
      rw [hscale]
      ring
    change (∫ w, H w ∂R) = _
    calc
      _ = a * (∫ w in F, H w ∂P) + b * (∫ w in Fᶜ, H w ∂P) := by
        dsimp only [R]
        rw [integral_add_measure (hHi _) (hHi _),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
        rfl
      _ = b * (∫ w, H w ∂P) + (a - b) *
          (∫ w, kimuraFixationFn sigma (w t) * H w ∂P) := by
        have hc := integral_add_compl hF (hHi P)
        rw [hdF] at hc ⊢
        rw [show (∫ w in Fᶜ, H w ∂P) = (∫ w, H w ∂P) -
          (∫ w, kimuraFixationFn sigma (w t) * H w ∂P) by linarith only [hc]]
        ring
      _ = ∫ w, D (w t) * H w ∂P := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hHi P).const_mul b) (hkHi.const_mul (a - b))]
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          change b * H w + (a - b) * (kimuraFixationFn sigma (w t) * H w) =
            D (w t) * H w
          rw [hscale]
          ring
  have hRprob : IsProbabilityMeasure R := by
    have he := hRDensity 0 0 Fin.elim0 (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one] at he
    have hz : (∫ w : E, D (w 0) ∂P) = 1 := by
      calc
        _ = ∫ _w : E, (1 : ℝ) ∂P := integral_congr_ae (hP.start.mono fun w hw => by
          rw [hw, hDx])
        _ = 1 := by
          rw [integral_const]
          change P.real univ * 1 = 1
          rw [probReal_univ, mul_one]
    rw [hz] at he
    apply isProbabilityMeasure_iff_real.mpr
    simpa using he
  have : IsProbabilityMeasure R := hRprob
  have hRlaw : IsWrightFisherSelectionMutationDiffusionLaw (-sigma) 0 0 x R := by
    refine ⟨hRprob, hAC.ae_le hP.start, hRmem, ?_⟩
    rintro _ ⟨p, rfl⟩ s t hst k r hr h
    let H : E → ℝ := fun w => h (fun j => w (r j))
    have hH : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
    have hdensity (u : ℝ≥0) (hsu : s ≤ u) (g : ℝ → ℝ) (hg : Continuous g) :
        (∫ w, g (w u) * H w ∂R) = (∫ w, D (w u) * g (w u) * H w ∂P) := by
      let G : ℝ →ᵇ ℝ :=
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun z : Icc (0 : ℝ) 1 => g z, hg.comp continuous_subtype_val⟩).compContinuous
            ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
      let K : (Fin (k + 1) → ℝ) →ᵇ ℝ :=
        G.compContinuous ⟨fun z => z 0, continuous_apply 0⟩ *
          h.compContinuous ⟨fun z j => z j.succ, continuous_pi fun j => continuous_apply j.succ⟩
      let r' : Fin (k + 1) → ℝ≥0 := Fin.cons u r
      have hK (w : E) : K (fun j => w (r' j)) = g (clampUnit (w u)) * H w := rfl
      have hd := hRDensity u (k + 1) r'
        (fun j => Fin.cases (le_refl u) (fun i => (hr i).trans hsu) j) K
      calc
        (∫ w, g (w u) * H w ∂R) = ∫ w, K (fun j => w (r' j)) ∂R := by
          apply integral_congr_ae
          filter_upwards [hRmem] with w hw
          rw [hK, clampUnit_of_mem (hw u)]
        _ = (∫ w, D (w u) * K (fun j => w (r' j)) ∂P) := hd
        _ = _ := by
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
    let A : ℝ → ℝ := wfSelectionMutationGenerator (-sigma) 0 0 (fun z => p.eval z)
    have hA : Continuous A := by
      change Continuous (fun z => wfSelectionMutationGenerator (-sigma) 0 0
        (fun y => p.eval y) z)
      simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
      fun_prop
    have hDA : Continuous (fun z => D z * A z) := hDc.mul hA
    have hDder (z : ℝ) : HasDerivAt D ((-(2 * sigma)) * D z) z := by
      convert (((hasDerivAt_id z).sub_const x).const_mul (-(2 * sigma))).exp using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    let f : ℝ → ℝ := fun z => D z * p.eval z
    have hf : ContDiff ℝ 2 f := hD2.mul (by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        Polynomial.contDiff_aeval (𝕜 := ℝ) p 2)
    have hfder (z : ℝ) : HasDerivAt f
        ((-(2 * sigma)) * D z * p.eval z + D z * p.derivative.eval z) z :=
      (hDder z).mul (p.hasDerivAt z)
    have hdf : deriv f = fun z =>
        (-(2 * sigma)) * D z * p.eval z + D z * p.derivative.eval z :=
      funext fun z => (hfder z).deriv
    have hfsecond (z : ℝ) : HasDerivAt (deriv f)
        ((-(2 * sigma)) ^ 2 * D z * p.eval z +
          2 * (-(2 * sigma)) * D z * p.derivative.eval z +
          D z * p.derivative.derivative.eval z) z := by
      rw [hdf]
      convert (((hDder z).const_mul (-(2 * sigma))).mul (p.hasDerivAt z)).add
        ((hDder z).mul (p.derivative.hasDerivAt z)) using 1
      all_goals
        first | rfl | ring
    have hgen (z : ℝ) : wfSelectionMutationGenerator sigma 0 0 f z = D z * A z := by
      rw [wfSelectionMutationGenerator, wfGenerator, (hfsecond z).deriv, (hfder z).deriv]
      dsimp only [A]
      rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
      ring
    have hm := hP.martingale_contDiff hf s t hst k r hr h
    simp only [hgen] at hm
    change (∫ w, (D (w t) * p.eval (w t) - D (w s) * p.eval (w s) -
      ∫ u in (s : ℝ)..t, D (w u.toNNReal) * A (w u.toNNReal)) * H w ∂P) = 0 at hm
    simp_rw [sub_mul] at hm
    have hiP (u : ℝ≥0) : Integrable (fun w => D (w u) * p.eval (w u) * H w) P :=
      hint P inferInstance hP.mem (fun z => D z * p.eval z) (hDc.mul p.continuous) u
    have hiPA : Integrable
        (fun w => (∫ u in (s : ℝ)..t, D (w u.toNNReal) * A (w u.toNNReal)) * H w) P :=
      htime P inferInstance hP.mem _ hDA
    have eP := integral_sub ((hiP t).sub (hiP s)) hiPA
    simp only [Pi.sub_apply] at eP
    rw [eP, integral_sub (hiP t) (hiP s), hswap P inferInstance hP.mem _ hDA] at hm
    change (∫ w, (p.eval (w t) - p.eval (w s) -
      ∫ u in (s : ℝ)..t, A (w u.toNNReal)) * H w ∂R) = 0
    simp_rw [sub_mul]
    have hiR (u : ℝ≥0) : Integrable (fun w => p.eval (w u) * H w) R :=
      hint R inferInstance hRmem _ p.continuous u
    have eR := integral_sub ((hiR t).sub (hiR s)) (htime R inferInstance hRmem _ hA)
    simp only [Pi.sub_apply] at eR
    rw [eR, integral_sub (hiR t) (hiR s), hswap R inferInstance hRmem _ hA,
      hdensity t hst _ p.continuous, hdensity s le_rfl _ p.continuous]
    have heq : (∫ u in (s : ℝ)..t, ∫ w, A (w u.toNNReal) * H w ∂R) =
        ∫ u in (s : ℝ)..t, ∫ w, D (w u.toNNReal) * A (w u.toNNReal) * H w ∂P := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : (s : ℝ) ≤ u := by
        have := hu.1
        simpa only [min_eq_left (show (s : ℝ) ≤ t from hst)] using this
      exact hdensity u.toNNReal (by
        rw [← Real.toNNReal_coe (r := s)]
        exact Real.toNNReal_monotone hu') _ hA
    rw [heq]
    exact hm
  have hRQ : R = Q := IsWrightFisherSelectionMutationDiffusionLaw.unique
    (by positivity) (by positivity) hRlaw hQ
  change ProbabilityTheory.cond P F = ProbabilityTheory.cond Q F
  rw [← hRQ]
  have hRF : R.restrict F = ca • P.restrict F := by
    simp only [R, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_restrict hF, inter_self, inter_compl_self,
      Measure.restrict_empty, smul_zero, add_zero]
  have hRmass : R F = ca * P F := by
    have he := congrArg (fun μ : Measure E => μ univ) hRF
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.smul_apply, smul_eq_mul] using he
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hRF, hRmass, smul_smul]
  have hc : (ca * P F)⁻¹ * ca = (P F)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hca0) (Or.inl hcat)]
    calc
      ca⁻¹ * (P F)⁻¹ * ca = (P F)⁻¹ * (ca⁻¹ * ca) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hca0 hcat, mul_one]
  rw [hc]

end Rhone.Diffusion
