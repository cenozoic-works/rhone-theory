/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.L2General

/-!
# Actual stationary mixing for two finite-history L2 observables -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction InnerProductSpace

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_finite_history_L2_mixing
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ v : ℝ≥0, P.map (fun w => w v) = ProbabilityTheory.betaMeasure a b)
    (f : ℝ → ℝ) (hf : MemLp f 2 (ProbabilityTheory.betaMeasure a b))
    (s u : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → ℝ) → ℝ)
    (hh : MemLp h 2 (P.map (fun w : C(ℝ≥0, ℝ) => fun j => w (r j)))) :
    let m : ℝ := ∫ z, f z ∂ProbabilityTheory.betaMeasure a b
    let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
    let M : ℝ := ∫ w, H w ∂P
    |∫ w, (f (w (s + u)) - m) * (H w - M) ∂P| ≤
      Real.exp (-(a + b) * u / 2) *
        Real.sqrt (∫ z, (f z - m) ^ 2 ∂ProbabilityTheory.betaMeasure a b) *
        Real.sqrt (∫ w, (H w - M) ^ 2 ∂P) := by
  intro m H M
  classical
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  let V : C(ℝ≥0, ℝ) → (Fin k → ℝ) := fun w j => w (r j)
  let nu : Measure (Fin k → ℝ) := P.map V
  have hVC : Continuous V := continuous_pi fun j => continuous_eval_const (r j)
  have : IsProbabilityMeasure nu := by dsimp only [nu]; infer_instance
  have hpast : MeasurePreserving V P nu := ⟨hVC.measurable, rfl⟩
  have hfuture : MeasurePreserving (fun w : C(ℝ≥0, ℝ) => w (s + u)) P beta :=
    ⟨(continuous_eval_const (s + u)).measurable, hstat (s + u)⟩
  let F : C(ℝ≥0, ℝ) → ℝ := fun w => f (w (s + u)) - m
  have hFmem : MemLp F 2 P := (hf.sub (memLp_const m)).comp_measurePreserving hfuture
  let FP : Lp ℝ 2 P := hFmem.toLp F
  have hinner {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g v : Ω → ℝ) (hg : MemLp g 2 ν) (hv : MemLp v 2 ν) :
      ⟪hg.toLp g, hv.toLp v⟫_ℝ = ∫ z, g z * v z ∂ν := by
    have _hprod : Integrable (g * v) ν := hg.integrable_mul hv
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with z hzg hzv
    rw [Real.inner_apply, hzg, hzv]
  have hnorm {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g : Ω → ℝ) (hg : MemLp g 2 ν) :
      ‖hg.toLp g‖ = Real.sqrt (∫ z, (g z) ^ 2 ∂ν) := by
    rw [norm_eq_sqrt_real_inner, hinner ν g g hg hg]
    simp only [pow_two]
  have hFnorm : ‖FP‖ = Real.sqrt (∫ z, (f z - m) ^ 2 ∂beta) := by
    rw [hnorm P F hFmem]
    have hsq : AEStronglyMeasurable (fun z : ℝ => (f z - m) ^ 2)
        (P.map (fun w : C(ℝ≥0, ℝ) => w (s + u))) := by
      rw [hfuture.map_eq]
      exact (show MemLp (fun z : ℝ => f z - m) 2 beta from
        hf.sub (memLp_const m)).integrable_sq.aestronglyMeasurable
    have hh := integral_map (μ := P) (f := fun z : ℝ => (f z - m) ^ 2)
      hfuture.aemeasurable hsq
    rw [hfuture.map_eq] at hh
    exact congrArg Real.sqrt hh.symm
  let oneN : Lp ℝ 2 nu := (memLp_const (1 : ℝ)).toLp (fun _ : Fin k → ℝ => 1)
  let mean : Lp ℝ 2 nu → ℝ := fun z => ⟪z, oneN⟫_ℝ
  let center : Lp ℝ 2 nu → Lp ℝ 2 nu := fun z => z - mean z • oneN
  let pull : Lp ℝ 2 nu →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ V hpast
  have hmean (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      mean (hg.toLp g) = ∫ z, g z ∂nu := by
    change ⟪hg.toLp g, (memLp_const (1 : ℝ)).toLp (fun _ : Fin k → ℝ => 1)⟫_ℝ = _
    rw [hinner nu g (fun _ => 1) hg (memLp_const 1)]
    simp only [mul_one]
  have hcent (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      center (hg.toLp g) = (hg.sub (memLp_const (∫ z, g z ∂nu))).toLp
        (fun z => g z - ∫ y, g y ∂nu) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hg.toLp g) (mean (hg.toLp g) • oneN), hg.coeFn_toLp,
      Lp.coeFn_smul (mean (hg.toLp g)) oneN,
      (memLp_const (1 : ℝ) : MemLp (fun _ : Fin k → ℝ => (1 : ℝ)) 2 nu).coeFn_toLp,
      (show MemLp (fun z => g z - ∫ y, g y ∂nu) 2 nu from
        hg.sub (memLp_const (∫ z, g z ∂nu))).coeFn_toLp] with z hs hzg hsmul h1 ht
    have h1' : oneN z = 1 := h1
    change (hg.toLp g - mean (hg.toLp g) • oneN) z = _
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hzg, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1', ht, hmean]
    simp only [mul_one]
  have htransport (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      (∫ z, g z ∂nu) = ∫ w, g (V w) ∂P :=
    integral_map hVC.aemeasurable hg.aestronglyMeasurable
  have hactualProduct (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      Integrable (fun w => F w * (g (V w) - ∫ z, g z ∂nu)) P :=
    hFmem.integrable_mul
      ((hg.sub (memLp_const (∫ z, g z ∂nu))).comp_measurePreserving hpast)
  have hcorr (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      ⟪FP, pull (center (hg.toLp g))⟫_ℝ =
        ∫ w, F w * (g (V w) - ∫ w', g (V w') ∂P) ∂P := by
    have _hactual := hactualProduct g hg
    rw [hcent]
    change ⟪hFmem.toLp F, Lp.compMeasurePreserving V hpast
      ((hg.sub (memLp_const (∫ z, g z ∂nu))).toLp _)⟫_ℝ = _
    rw [Lp.toLp_compMeasurePreserving, hinner P F _ hFmem _]
    rw [htransport g hg]
    simp only [Function.comp_apply, Pi.sub_apply]
  have hPastNorm (g : (Fin k → ℝ) → ℝ) (hg : MemLp g 2 nu) :
      ‖center (hg.toLp g)‖ =
        Real.sqrt (∫ w, (g (V w) - ∫ w', g (V w') ∂P) ^ 2 ∂P) := by
    rw [hcent, hnorm]
    have hh := integral_map (μ := P)
      (f := fun z : Fin k → ℝ => (g z - ∫ y, g y ∂nu) ^ 2) hVC.aemeasurable
      ((hg.sub (memLp_const (∫ z, g z ∂nu))).aestronglyMeasurable.pow 2)
    rw [show P.map V = nu from rfl] at hh
    rw [hh, htransport g hg]
  have hc : Continuous center := by
    dsimp only [center, mean]
    fun_prop
  let S : Set (Lp ℝ 2 nu) := {z |
    |⟪FP, pull (center z)⟫_ℝ| ≤
      Real.exp (-(a + b) * (u : ℝ) / 2) * ‖FP‖ * ‖center z‖}
  have hclosed : IsClosed S := by
    apply isClosed_le
    · fun_prop
    · fun_prop
  have hBmem (g : (Fin k → ℝ) →ᵇ ℝ) : MemLp (fun z => g z) 2 nu :=
    MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun z => g.norm_coe_le_norm z)
  have hBtoLp (g : (Fin k → ℝ) →ᵇ ℝ) :
      BoundedContinuousFunction.toLp 2 nu ℝ g = (hBmem g).toLp (fun z => g z) := by
    apply Lp.ext
    exact (g.coeFn_toLp 2 nu ℝ).trans (hBmem g).coeFn_toLp.symm
  have hmemB (g : (Fin k → ℝ) →ᵇ ℝ) : BoundedContinuousFunction.toLp 2 nu ℝ g ∈ S := by
    rw [hBtoLp]
    change |⟪FP, pull (center ((hBmem g).toLp (fun z => g z)))⟫_ℝ| ≤ _
    rw [hcorr, hPastNorm, hFnorm]
    exact hP.mutation_stationary_L2_mixing ha hb hstat f hf s u k r hr g
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ nu ℝ
    (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hh' : MemLp h 2 nu := hh
  have hmem : hh'.toLp h ∈ S := hd.induction_on (hh'.toLp h) hclosed hmemB
  have _hactual := hactualProduct h hh'
  change |⟪FP, pull (center (hh'.toLp h))⟫_ℝ| ≤ _ at hmem
  rw [hcorr, hPastNorm, hFnorm] at hmem
  exact hmem

end Rhone.Diffusion
