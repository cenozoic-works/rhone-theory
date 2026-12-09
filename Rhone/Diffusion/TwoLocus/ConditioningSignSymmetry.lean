/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.TwoLocus.ExponentialTilt
public import Rhone.Diffusion.TwoLocus.SelectedConditioning
public import Rhone.Diffusion.TwoLocus.PathLawUniqueness
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Whole joint successful-path selection sign symmetry -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_pathLaw_sign_symmetry
    {KA KB : ℕ} {sigma rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {x0 : gameteSimplex KA KB}
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hQ : IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f)) *
              h (fun j => w (r j)) ∂Q) = 0))
    (hp0 : 0 < MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
      (margA (KB := KB) i0)) :
    ProbabilityTheory.cond P
      ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero) =
    ProbabilityTheory.cond Q
      ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero) := by
  classical
  have := hRho
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let : IsProbabilityMeasure P := hP.1
  let Y : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z (margA (KB := KB) i0)
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  have hYunit : ∀ z ∈ gameteSimplex KA KB, Y z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he : Y z = ∑ j, z (i0, j) := by simp [Y, margA]
    rw [he]
    refine ⟨Finset.sum_nonneg fun j _ => hz.1 _, ?_⟩
    calc
      ∑ j, z (i0, j) ≤ ∑ i, ∑ j, z (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hz.1 _)
          (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hmemY : ∀ᵐ w ∂P, ∀ t : ℝ≥0, Y (w t) ∈ Icc (0 : ℝ) 1 :=
    hP.2.2.1.mono fun w hw t => hYunit _ (hw t)
  have hcube {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) : z ∈ cube G := by
    intro g _
    exact ⟨hz.1 g, (Finset.single_le_sum (fun j _ => hz.1 j)
      (Finset.mem_univ g)).trans_eq hz.2⟩
  let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath i0
  have hVc : Continuous V :=
    (ContinuousMap.continuous_postcomp ⟨Y, hYc⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun u : ℝ≥0 => (1 / 2 : ℝ≥0) * u,
        continuous_const.mul continuous_id⟩)
  let F : Set E := V ⁻¹' wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hVc.measurable
  let p0 : ℝ := Y (x0 : G → ℝ)
  let eta : ℝ := sigma / 2
  let D : ℝ → ℝ := fun z => Real.exp ((-(2 * eta)) * (z - p0))
  let a : ℝ := Real.exp ((-(2 * eta)) * (1 - p0))
  let b : ℝ := Real.exp (2 * eta * p0)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hDx : D p0 = 1 := by simp only [D, sub_self, mul_zero, Real.exp_zero]
  have hscale (z : ℝ) : D z = b + (a - b) * kimuraFixationFn eta z := by
    by_cases hs : eta = 0
    · simp [D, a, b, hs]
    · have hn : 1 - Real.exp (-(2 * eta)) ≠ 0 := by
        intro hh
        have he : Real.exp (-(2 * eta)) = Real.exp 0 := by rw [Real.exp_zero]; linarith
        have hz := Real.exp_injective he
        exact hs (by linarith)
      rw [kimuraFixationFn_of_ne hs]
      unfold kimuraFixation
      have he (z : ℝ) : Real.exp ((-(2 * eta)) * (z - p0)) =
          Real.exp (2 * eta * p0) * Real.exp (-(2 * eta * z)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [D, a, b]
      rw [he z, he 1]
      field_simp
      ring
  have hKB : 0 < KB := by
    by_contra hh
    have he : KB = 0 := Nat.eq_zero_of_not_pos hh
    subst KB
    have hs := x0.property.2
    simp at hs
  let anchor : Fin KB := ⟨0, hKB⟩
  let nu : Fin KB → ℝ := fun j => if j = anchor then 1 else 0
  have hnu : ∑ j, nu j = 1 := by simp [nu]
  have hGen (f : MvPolynomial G ℝ) :
      twoLocusGenerator 0 0 rho piA piB i0 sigma f =
        twoLocusGenerator 0 0 rho piA nu i0 sigma f := by
    simp [twoLocusGenerator, neutralGenerator, neutralDrift]
  have hPstar : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA nu i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0) := by
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    intro f s t hst k r hr h
    simpa only [hGen] using hP.2.2.2 f s t hst k r hr h
  have hscalar : IsWrightFisherSelectionMutationDiffusionLaw eta 0 0 p0 (P.map V) := by
    simpa only [zero_mul, twoLocusFavoredHalfLaw] using
      (twoLocus_favoredMarginal_half (thetaA := 0) hnu hPstar)
  obtain ⟨_, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry eta
  have hk : 0 < kimuraFixationFn eta p0 :=
    (mul_pos hm hp0).trans_le (hgeo p0 hscalar.start_mem).2.2.1
  have hmass : P F = ENNReal.ofReal (kimuraFixationFn eta p0) := by
    have he := hscalar.first_one_before_zero_probability
    change (P.map V) wfFirstOneBeforeZero = ENNReal.ofReal (kimuraFixationFn eta p0) at he
    rw [Measure.map_apply hVc.measurable measurableSet_wfFirstOneBeforeZero] at he
    exact he
  have hDexp (z : ℝ) : D z = b * Real.exp (-sigma * z) := by
    dsimp only [D, b, eta]
    rw [← Real.exp_add]
    congr 1
    ring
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
  have hRmem := hAC.ae_le hP.2.2.1
  have hRDensity (t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ t)
      (h : (Fin k → G → ℝ) →ᵇ ℝ) :
      (∫ w, h (fun j => w (r j)) ∂ R) =
        ∫ w, D (Y (w t)) * h (fun j => w (r j)) ∂P := by
    let H : E → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHi (M : Measure E) [IsFiniteMeasure M] : Integrable H M :=
      Integrable.of_bound hHc.aestronglyMeasurable ‖h‖
        (Eventually.of_forall fun w => h.norm_coe_le_norm _)
    have hkHi : Integrable (fun w : E => kimuraFixationFn eta (Y (w t)) * H w) P := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((kimuraFixationFn_geometry eta).1.continuous.continuousOn
          (s := Icc (0 : ℝ) 1))
      apply Integrable.of_bound
        ((((kimuraFixationFn_geometry eta).1.continuous.comp
          (hYc.comp (continuous_eval_const t))).mul hHc).aestronglyMeasurable) (|B| * ‖h‖)
      filter_upwards [hmemY] with w hw
      change ‖kimuraFixationFn eta (Y (w t)) * H w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((hB _ (hw t)).trans (le_abs_self B))
        (h.norm_coe_le_norm _) (norm_nonneg _) (abs_nonneg B)
    have hd := twoLocus_integral_cond_favored_first_one_cylinder hnu hPstar hp0 t k r hr h
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      hmass, ENNReal.toReal_ofReal hk.le, smul_eq_mul] at hd
    have hdF : (∫ w in F, H w ∂P) =
        ∫ w, kimuraFixationFn eta (Y (w t)) * H w ∂P := by
      have he := congrArg (fun z : ℝ => z * kimuraFixationFn eta p0) hd
      change ((kimuraFixationFn eta p0)⁻¹ * (∫ w in F, H w ∂P)) *
          kimuraFixationFn eta p0 =
        ((∫ w, kimuraFixationFn eta (Y (w t)) * H w ∂P) /
          kimuraFixationFn eta p0) * kimuraFixationFn eta p0 at he
      field_simp [hk.ne'] at he
      exact he
    have hiD : Integrable (fun w : E => D (Y (w t)) * H w) P := by
      apply ((hHi P).const_mul b |>.add (hkHi.const_mul (a - b))).congr
      filter_upwards [] with w
      change b * H w + (a - b) * (kimuraFixationFn eta (Y (w t)) * H w) = D (Y (w t)) * H w
      rw [hscale]
      ring
    change (∫ w, H w ∂ R) = _
    calc
      _ = a * (∫ w in F, H w ∂P) + b * (∫ w in Fᶜ, H w ∂P) := by
        dsimp only [R]
        rw [integral_add_measure (hHi _) (hHi _),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
        rfl
      _ = b * (∫ w, H w ∂P) + (a - b) *
          (∫ w, kimuraFixationFn eta (Y (w t)) * H w ∂P) := by
        have hc := integral_add_compl hF (hHi P)
        rw [hdF] at hc ⊢
        rw [show (∫ w in Fᶜ, H w ∂P) = (∫ w, H w ∂P) -
          (∫ w, kimuraFixationFn eta (Y (w t)) * H w ∂P) by linarith only [hc]]
        ring
      _ = ∫ w, D (Y (w t)) * H w ∂P := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hHi P).const_mul b) (hkHi.const_mul (a - b))]
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          change b * H w + (a - b) * (kimuraFixationFn eta (Y (w t)) * H w) =
            D (Y (w t)) * H w
          rw [hscale]
          ring
  have hRprob : IsProbabilityMeasure R := by
    have he := hRDensity 0 0 Fin.elim0 (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one] at he
    have hz : (∫ w : E, D (Y (w 0)) ∂P) = 1 := by
      calc
        _ = ∫ _w : E, (1 : ℝ) ∂P := integral_congr_ae (hP.2.1.mono fun w hw => by
          rw [hw, hDx])
        _ = 1 := by
          rw [integral_const]
          change P.real univ * 1 = 1
          rw [probReal_univ, mul_one]
    rw [hz] at he
    apply isProbabilityMeasure_iff_real.mpr
    simpa using he
  have : IsProbabilityMeasure R := hRprob
  have hRlaw : IsProbabilityMeasure R ∧
      (∀ᵐ w ∂ R, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂ R, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f)) *
              h (fun j => w (r j)) ∂ R) = 0) := by
    refine ⟨hRprob, hAC.ae_le hP.2.1, hRmem, ?_⟩
    intro f s t hst k r hr h
    let H : E → ℝ := fun w => h (fun j => w (r j))
    have hH : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
    have hdensity (u : ℝ≥0) (hsu : s ≤ u) (g : (G → ℝ) → ℝ) (hg : Continuous g) :
        (∫ w, g (w u) * H w ∂ R) = (∫ w, D (Y (w u)) * g (w u) * H w ∂P) := by
      let : CompactSpace (cube G) := isCompact_iff_compactSpace.mp isCompact_cube
      let Gb : (G → ℝ) →ᵇ ℝ :=
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun z : cube G => g z, hg.comp continuous_subtype_val⟩).compContinuous
            ⟨fun z => (⟨clampVec z, clampVec_mem z⟩ : cube G),
              continuous_clampVec.subtype_mk (fun z => clampVec_mem z)⟩
      let K : (Fin (k + 1) → G → ℝ) →ᵇ ℝ :=
        Gb.compContinuous ⟨fun z => z 0, continuous_apply 0⟩ *
          h.compContinuous ⟨fun z j => z j.succ, continuous_pi fun j => continuous_apply j.succ⟩
      let r' : Fin (k + 1) → ℝ≥0 := Fin.cons u r
      have hK (w : E) : K (fun j => w (r' j)) = g (clampVec (w u)) * H w := rfl
      have hd := hRDensity u (k + 1) r'
        (fun j => Fin.cases (le_refl u) (fun i => (hr i).trans hsu) j) K
      calc
        (∫ w, g (w u) * H w ∂ R) = ∫ w, K (fun j => w (r' j)) ∂ R := by
          apply integral_congr_ae
          filter_upwards [hRmem] with w hw
          rw [hK, clampVec_of_mem (hcube (hw u))]
        _ = (∫ w, D (Y (w u)) * K (fun j => w (r' j)) ∂P) := hd
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hP.2.2.1] with w hw
          rw [hK, clampVec_of_mem (hcube (hw u))]
          ring
    have hint (μ : Measure E) (hμ : IsProbabilityMeasure μ)
        (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ gameteSimplex KA KB)
        (g : (G → ℝ) → ℝ) (hg : Continuous g) (u : ℝ≥0) :
        Integrable (fun w => g (w u) * H w) μ := by
      have := hμ
      obtain ⟨B, hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hg.continuousOn (s := gameteSimplex KA KB))
      apply Integrable.mono' (integrable_const (|B| * ‖h‖))
        ((hg.comp (continuous_eval_const u)).mul hH).aestronglyMeasurable
      filter_upwards [hmem] with w hw
      change ‖g (w u) * H w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((hB _ (hw u)).trans (le_abs_self B)) (hHb w)
        (norm_nonneg _) (abs_nonneg _)
    have hprod (μ : Measure E) (hμ : IsProbabilityMeasure μ)
        (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ gameteSimplex KA KB)
        (g : (G → ℝ) → ℝ) (hg : Continuous g) :
        Integrable (Function.uncurry fun (u : ℝ) (w : E) =>
          g (w u.toNNReal) * H w) ((volume.restrict (uIoc (s : ℝ) t)).prod μ) := by
      have := hμ
      obtain ⟨B, hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hg.continuousOn (s := gameteSimplex KA KB))
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) t)) := by
        rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)]
        infer_instance
      have hc : Continuous fun z : ℝ × E => g (z.2 z.1.toNNReal) * H z.2 :=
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
    have htime (μ : Measure E) (hμ : IsProbabilityMeasure μ)
        (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ gameteSimplex KA KB)
        (g : (G → ℝ) → ℝ) (hg : Continuous g) :
        Integrable (fun w => (∫ u in (s : ℝ)..t, g (w u.toNNReal)) * H w) μ := by
      have := hμ
      have hh : Integrable (fun w : E =>
          ∫ u in (s : ℝ)..t, g (w u.toNNReal) * H w) μ := by
        simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst),
          uIoc_of_le (show (s : ℝ) ≤ t from hst), Function.uncurry_apply_pair]
          using (hprod μ hμ hmem g hg).integral_prod_right
      simpa only [intervalIntegral.integral_mul_const] using hh
    have hswap (μ : Measure E) (hμ : IsProbabilityMeasure μ)
        (hmem : ∀ᵐ w ∂μ, ∀ u, w u ∈ gameteSimplex KA KB)
        (g : (G → ℝ) → ℝ) (hg : Continuous g) :
        (∫ w, (∫ u in (s : ℝ)..t, g (w u.toNNReal)) * H w ∂μ) =
          ∫ u in (s : ℝ)..t, ∫ w, g (w u.toNNReal) * H w ∂μ := by
      rw [intervalIntegral_integral_swap (hprod μ hμ hmem g hg)]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => (intervalIntegral.integral_mul_const (H w) _).symm
    let A : (G → ℝ) → ℝ := fun z =>
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f)
    have hA : Continuous A := MvPolynomial.continuous_eval _
    have hDA : Continuous (fun z => D (Y z) * A z) := (hDc.comp hYc).mul hA
    have hm0 := twoLocus_exponential_polynomial_cylinder_identity
      (sigma := sigma) (rho := rho) (piA := piA) (piB := piB) (i0 := i0)
      ⟨hP.1, hP.2.2.1, hP.2.2.2⟩ f s t hst k r hr h
    change (∫ w, (Real.exp (-sigma * Y (w t)) * MvPolynomial.eval (w t) f -
        Real.exp (-sigma * Y (w s)) * MvPolynomial.eval (w s) f -
        ∫ u in (s : ℝ)..t, Real.exp (-sigma * Y (w u.toNNReal)) * A (w u.toNNReal)) *
        H w ∂P) = 0 at hm0
    have hm : (∫ w, (D (Y (w t)) * MvPolynomial.eval (w t) f -
        D (Y (w s)) * MvPolynomial.eval (w s) f -
        ∫ u in (s : ℝ)..t, D (Y (w u.toNNReal)) * A (w u.toNNReal)) * H w ∂P) = 0 := by
      have he : b * (∫ w, (Real.exp (-sigma * Y (w t)) * MvPolynomial.eval (w t) f -
          Real.exp (-sigma * Y (w s)) * MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t, Real.exp (-sigma * Y (w u.toNNReal)) * A (w u.toNNReal)) *
          H w ∂P) = 0 := by rw [hm0, mul_zero]
      rw [← integral_const_mul] at he
      rw [← he]
      apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      change (D (Y (w t)) * MvPolynomial.eval (w t) f -
          D (Y (w s)) * MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t, D (Y (w u.toNNReal)) * A (w u.toNNReal)) * H w =
        b * ((Real.exp (-sigma * Y (w t)) * MvPolynomial.eval (w t) f -
          Real.exp (-sigma * Y (w s)) * MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t,
            Real.exp (-sigma * Y (w u.toNNReal)) * A (w u.toNNReal)) * H w)
      have hi : (∫ u in (s : ℝ)..t, D (Y (w u.toNNReal)) * A (w u.toNNReal)) =
          b * ∫ u in (s : ℝ)..t,
            Real.exp (-sigma * Y (w u.toNNReal)) * A (w u.toNNReal) := by
        simp_rw [hDexp, mul_assoc, intervalIntegral.integral_const_mul]
      rw [hi, hDexp, hDexp]
      ring
    simp_rw [sub_mul] at hm
    have hiP (u : ℝ≥0) : Integrable (fun w => D (Y (w u)) * MvPolynomial.eval (w u) f * H w) P :=
      hint P inferInstance hP.2.2.1 (fun z => D (Y z) * MvPolynomial.eval z f)
        ((hDc.comp hYc).mul (MvPolynomial.continuous_eval f)) u
    have hiPA : Integrable
        (fun w => (∫ u in (s : ℝ)..t, D (Y (w u.toNNReal)) * A (w u.toNNReal)) * H w) P :=
      htime P inferInstance hP.2.2.1 _ hDA
    have eP := integral_sub ((hiP t).sub (hiP s)) hiPA
    simp only [Pi.sub_apply] at eP
    rw [eP, integral_sub (hiP t) (hiP s), hswap P inferInstance hP.2.2.1 _ hDA] at hm
    change (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
      ∫ u in (s : ℝ)..t, A (w u.toNNReal)) * H w ∂ R) = 0
    simp_rw [sub_mul]
    have hiR (u : ℝ≥0) : Integrable (fun w => MvPolynomial.eval (w u) f * H w) R :=
      hint R inferInstance hRmem _ (MvPolynomial.continuous_eval f) u
    have eR := integral_sub ((hiR t).sub (hiR s)) (htime R inferInstance hRmem _ hA)
    simp only [Pi.sub_apply] at eR
    rw [eR, integral_sub (hiR t) (hiR s), hswap R inferInstance hRmem _ hA,
      hdensity t hst _ (MvPolynomial.continuous_eval f),
      hdensity s le_rfl _ (MvPolynomial.continuous_eval f)]
    have heq : (∫ u in (s : ℝ)..t, ∫ w, A (w u.toNNReal) * H w ∂ R) =
        ∫ u in (s : ℝ)..t, ∫ w, D (Y (w u.toNNReal)) * A (w u.toNNReal) * H w ∂P := by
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
  have hRQ : R = Q := twoLocus_polynomialDiffusionLaw_unique hRlaw hQ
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
