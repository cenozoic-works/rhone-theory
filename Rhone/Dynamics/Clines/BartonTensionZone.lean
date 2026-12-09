/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Rhone.Dynamics.Clines.StepSelectionCline
public import Rhone.Dynamics.Clines.SymmetricUnderdominanceCline

/-!
# Barton tension zones and barriers to gene flow

Source: barton1979_hybrid_zones, §§2–3, pp. 342–356; barton_hewitt1981_hybrid_inviability, p. 374.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Rhone.Dynamics.BartonTensionZone

noncomputable def tanhCline (w x₀ x : ℝ) : ℝ :=
  (1 + Real.tanh ((x - x₀) / w)) / 2

noncomputable def clineHamiltonian (σ s p v : ℝ) : ℝ :=
  (σ ^ 2 / 4) * v ^ 2 - (s / 2) * p ^ 2 * (1 - p) ^ 2

noncomputable def barrierStrength (Δp slope : ℝ) : ℝ :=
  Δp / slope

noncomputable def couplingRatio (s r : ℝ) : ℝ :=
  s / r

noncomputable def geneFlowFactor (s r : ℝ) : ℝ :=
  r / (s + r)

noncomputable def discreteGeneFlowFactor (s r : ℝ) : ℝ :=
  (1 - s) * r / (s + r - s * r)

def flankedTwoLocusBarrier (θ : ℝ) : ℝ :=
  (1 + θ) ^ 2 - 1

def nLocusBarrier (n : ℕ) (θ : ℝ) : ℝ :=
  (1 + θ) ^ n - 1

theorem tanhCline_eq_underdominanceCline (w x₀ x : ℝ) :
    tanhCline w x₀ x = underdominanceCline (2 / w) x₀ x := by
  unfold tanhCline underdominanceCline
  set u : ℝ := (x - x₀) / w
  have hu : -(2 / w) * (x - x₀) = -u - u := by
    simp only [u]
    ring
  rw [Real.tanh_eq, hu, Real.exp_sub]
  have hExp : 0 < Real.exp u := Real.exp_pos u
  have hSum : 0 < Real.exp u + Real.exp (-u) := by positivity
  have hDen : 0 < 1 + Real.exp (-u) / Real.exp u := by positivity
  field_simp
  ring

private theorem tanhCline_eq_underdominanceCline_fun (w x₀ : ℝ) :
    tanhCline w x₀ = underdominanceCline (2 / w) x₀ :=
  funext (tanhCline_eq_underdominanceCline w x₀)

theorem tanhCline_mem (w x₀ x : ℝ) :
    tanhCline w x₀ x ∈ Ioo 0 1 := by
  rw [tanhCline_eq_underdominanceCline]
  exact underdominanceCline_mem (2 / w) x₀ x

@[simp] theorem tanhCline_center (w x₀ : ℝ) :
    tanhCline w x₀ x₀ = 1 / 2 := by
  rw [tanhCline_eq_underdominanceCline, underdominanceCline_center]

theorem hasDerivAt_tanhCline (w x₀ x : ℝ) :
    HasDerivAt (tanhCline w x₀)
      ((2 / w) * tanhCline w x₀ x * (1 - tanhCline w x₀ x)) x := by
  rw [tanhCline_eq_underdominanceCline_fun]
  exact hasDerivAt_underdominanceCline (2 / w) x₀ x

theorem deriv_tanhCline (w x₀ x : ℝ) :
    deriv (tanhCline w x₀) x =
      (2 / w) * tanhCline w x₀ x * (1 - tanhCline w x₀ x) :=
  (hasDerivAt_tanhCline w x₀ x).deriv

theorem tanhCline_strictMono {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    StrictMono (tanhCline w x₀) := by
  rw [tanhCline_eq_underdominanceCline_fun]
  exact underdominanceCline_strictMono (by positivity) x₀

theorem tanhCline_tendsto_atBot {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    Tendsto (tanhCline w x₀) atBot (𝓝 0) := by
  rw [tanhCline_eq_underdominanceCline_fun]
  exact underdominanceCline_tendsto_atBot (by positivity) x₀

theorem tanhCline_tendsto_atTop {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    Tendsto (tanhCline w x₀) atTop (𝓝 1) := by
  rw [tanhCline_eq_underdominanceCline_fun]
  exact underdominanceCline_tendsto_atTop (by positivity) x₀

theorem deriv_tanhCline_tendsto_atBot {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    Tendsto (deriv (tanhCline w x₀)) atBot (𝓝 0) := by
  rw [show deriv (tanhCline w x₀) = fun x ↦
      (2 / w) * tanhCline w x₀ x * (1 - tanhCline w x₀ x) from funext (deriv_tanhCline w x₀)]
  have hp := tanhCline_tendsto_atBot hw x₀
  simpa using (hp.const_mul (2 / w)).mul (hp.const_sub 1)

theorem deriv_tanhCline_tendsto_atTop {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    Tendsto (deriv (tanhCline w x₀)) atTop (𝓝 0) := by
  rw [show deriv (tanhCline w x₀) = fun x ↦
      (2 / w) * tanhCline w x₀ x * (1 - tanhCline w x₀ x) from funext (deriv_tanhCline w x₀)]
  have hp := tanhCline_tendsto_atTop hw x₀
  simpa using (hp.const_mul (2 / w)).mul (hp.const_sub 1)

private theorem two_div_width_eq_sqrt {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    2 / Real.sqrt (2 * σ ^ 2 / s) = Real.sqrt (2 * s / σ ^ 2) := by
  have hw : 0 < Real.sqrt (2 * σ ^ 2 / s) := Real.sqrt_pos.2 (by positivity)
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 / Real.sqrt (2 * σ ^ 2 / s) by positivity)]
  congr 1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem tanhCline_stationary {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (x₀ : ℝ) :
    IsStationaryUnderdominanceCline (σ ^ 2) s
      (tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀) := by
  rw [tanhCline_eq_underdominanceCline_fun, two_div_width_eq_sqrt hσ hs]
  exact underdominanceCline_stationary (sq_pos_of_pos hσ) hs x₀

theorem tanhCline_ode {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (x₀ x : ℝ) :
    let p := tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀
    (σ ^ 2 / 2) * deriv (deriv p) x + s * p x * (1 - p x) * (2 * p x - 1) = 0 := by
  have hStat := (tanhCline_stationary hσ hs x₀).1 x
  simpa only [underdominanceReaction_eq] using hStat.2.2.2

theorem tanhCline_max_slope {w : ℝ} (hw : 0 < w) (x₀ : ℝ) :
    deriv (tanhCline w x₀) x₀ = 1 / (2 * w) ∧
      ∀ x, deriv (tanhCline w x₀) x ≤ deriv (tanhCline w x₀) x₀ := by
  constructor
  · rw [deriv_tanhCline, tanhCline_center]
    field_simp
    ring
  · intro x
    rw [tanhCline_eq_underdominanceCline_fun]
    exact deriv_underdominanceCline_le_center (by positivity) x₀ x

theorem tanhCline_barton_width {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (x₀ : ℝ) :
    let w := Real.sqrt (2 * σ ^ 2 / s)
    (deriv (tanhCline w x₀) x₀)⁻¹ = 2 * w ∧
      (deriv (tanhCline w x₀) x₀)⁻¹ = Real.sqrt (8 * σ ^ 2 / s) := by
  set w := Real.sqrt (2 * σ ^ 2 / s)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hSlope : deriv (tanhCline w x₀) x₀ = 1 / (2 * w) := (tanhCline_max_slope hw x₀).1
  refine ⟨by rw [hSlope, one_div, inv_inv], ?_⟩
  rw [tanhCline_eq_underdominanceCline_fun, two_div_width_eq_sqrt hσ hs]
  exact underdominanceCline_width (sq_pos_of_pos hσ) hs x₀

theorem tanhCline_center_slope_lt_stepSelectionProfile {σ s : ℝ}
    (hσ : 0 < σ) (hs : 0 < s) (x₀ : ℝ) :
    deriv (tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀) x₀ <
      deriv (stepSelectionProfile (Real.sqrt (s / (2 * σ ^ 2)))) 0 := by
  have hStep := (stepSelectionProfile_center (sq_pos_of_pos hσ) hs).2.deriv
  have hWidth := (tanhCline_barton_width hσ hs x₀).2
  have hwPos : 0 < Real.sqrt (8 * σ ^ 2 / s) := Real.sqrt_pos.2 (by positivity)
  have hTanh : deriv (tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀) x₀ =
      Real.sqrt (s / (8 * σ ^ 2)) := by
    have hInv : deriv (tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀) x₀ =
        (Real.sqrt (8 * σ ^ 2 / s))⁻¹ := by
      rw [← hWidth, inv_inv]
    rw [hInv, ← Real.sqrt_inv, inv_div]
  rw [hTanh, hStep]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_left hs (by positivity) (by nlinarith [sq_pos_of_pos hσ])

theorem clineHamiltonian_const {σ s : ℝ} {p : ℝ → ℝ}
    (hp : ∀ x, DifferentiableAt ℝ p x)
    (hpp : ∀ x, DifferentiableAt ℝ (deriv p) x)
    (hode : ∀ x, (σ ^ 2 / 2) * deriv (deriv p) x +
      s * p x * (1 - p x) * (2 * p x - 1) = 0)
    (x y : ℝ) :
    clineHamiltonian σ s (p x) (deriv p x) =
      clineHamiltonian σ s (p y) (deriv p y) := by
  let E : ℝ → ℝ := fun z ↦ clineHamiltonian σ s (p z) (deriv p z)
  have hDeriv : ∀ z, HasDerivAt E 0 z := by
    intro z
    have h1 : HasDerivAt p (deriv p z) z := (hp z).hasDerivAt
    have h2 : HasDerivAt (deriv p) (deriv (deriv p) z) z := (hpp z).hasDerivAt
    have hKin := (h2.pow 2).const_mul (σ ^ 2 / 4)
    have hPot := ((h1.pow 2).const_mul (s / 2)).mul ((h1.const_sub 1).pow 2)
    have hSub : HasDerivAt E _ z := hKin.sub hPot
    refine hSub.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.pow_apply]
    linear_combination deriv p z * hode z
  exact is_const_of_deriv_eq_zero (fun z ↦ (hDeriv z).differentiableAt)
    (fun z ↦ (hDeriv z).deriv) x y

theorem clineHamiltonian_zero_of_heteroclinic {σ s : ℝ} {p : ℝ → ℝ}
    (hp : ∀ x, DifferentiableAt ℝ p x)
    (hpp : ∀ x, DifferentiableAt ℝ (deriv p) x)
    (hode : ∀ x, (σ ^ 2 / 2) * deriv (deriv p) x +
      s * p x * (1 - p x) * (2 * p x - 1) = 0)
    (hp0 : Tendsto p atBot (𝓝 0))
    (hd0 : Tendsto (deriv p) atBot (𝓝 0))
    (x : ℝ) :
    clineHamiltonian σ s (p x) (deriv p x) = 0 := by
  have hLim : Tendsto (fun y ↦ clineHamiltonian σ s (p y) (deriv p y)) atBot (𝓝 0) := by
    have hKin : Tendsto (fun y ↦ (σ ^ 2 / 4) * deriv p y ^ 2) atBot (𝓝 0) := by
      simpa using (hd0.pow 2).const_mul (σ ^ 2 / 4)
    have hPot : Tendsto (fun y ↦ (s / 2) * p y ^ 2 * (1 - p y) ^ 2) atBot (𝓝 0) := by
      simpa using ((hp0.pow 2).const_mul (s / 2)).mul ((hp0.const_sub 1).pow 2)
    simpa [clineHamiltonian] using hKin.sub hPot
  have hConst : Tendsto (fun y ↦ clineHamiltonian σ s (p y) (deriv p y))
      atBot (𝓝 (clineHamiltonian σ s (p x) (deriv p x))) := by
    have hEq : (fun y ↦ clineHamiltonian σ s (p y) (deriv p y)) =
        fun _ ↦ clineHamiltonian σ s (p x) (deriv p x) :=
      funext fun y ↦ clineHamiltonian_const hp hpp hode y x
    rw [hEq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hConst hLim

private theorem hasDerivAt_artanh {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh ((1 - u ^ 2)⁻¹) u := by
  have h1 : 0 < 1 + u := by linarith [hu.1]
  have h2 : 0 < 1 - u := by linarith [hu.2]
  have hQuot : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u := by
    have hNum : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 u := (hasDerivAt_id u).const_add 1
    have hDen : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := (hasDerivAt_id u).const_sub 1
    exact hNum.div hDen (ne_of_gt h2)
  have hLog : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)))
      ((1 / 2 : ℝ) * (((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) /
        ((1 + u) / (1 - u)))) u :=
    (hQuot.log (ne_of_gt (div_pos h1 h2))).const_mul (1 / 2)
  have hEq : Real.artanh =ᶠ[𝓝 u] fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)
  refine (hLog.congr_of_eventuallyEq hEq).congr_deriv ?_
  have hSq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have h1ne : 1 + u ≠ 0 := ne_of_gt h1
  have h2ne : 1 - u ≠ 0 := ne_of_gt h2
  field_simp
  ring

private theorem deriv_nonneg_of_strictMono {p : ℝ → ℝ} (hmono : StrictMono p)
    {x : ℝ} (hp : DifferentiableAt ℝ p x) : 0 ≤ deriv p x := by
  have hSub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
    nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
  have hLim := (hasDerivAt_iff_tendsto_slope_zero.mp hp.hasDerivAt).mono_left hSub
  refine ge_of_tendsto hLim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hlt : x < x + t := by linarith [mem_Ioi.mp ht]
  have hdiff : 0 < p (x + t) - p x := sub_pos.mpr (hmono hlt)
  have htpos : 0 < t := mem_Ioi.mp ht
  exact smul_nonneg (inv_nonneg.mpr htpos.le) hdiff.le

theorem tanhCline_unique_up_to_translation {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {p : ℝ → ℝ}
    (hmem : ∀ x, p x ∈ Ioo 0 1)
    (hmono : StrictMono p)
    (hp : ∀ x, DifferentiableAt ℝ p x)
    (hpp : ∀ x, DifferentiableAt ℝ (deriv p) x)
    (hode : ∀ x, (σ ^ 2 / 2) * deriv (deriv p) x +
      s * p x * (1 - p x) * (2 * p x - 1) = 0)
    (hp0 : Tendsto p atBot (𝓝 0))
    (hd0 : Tendsto (deriv p) atBot (𝓝 0)) :
    ∃! x₀, ∀ x, p x = tanhCline (Real.sqrt (2 * σ ^ 2 / s)) x₀ x := by
  set w : ℝ := Real.sqrt (2 * σ ^ 2 / s)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hwSq : w ^ 2 = 2 * σ ^ 2 / s := Real.sq_sqrt (by positivity)
  have hDerivEq : ∀ x, deriv p x = (2 / w) * p x * (1 - p x) := by
    intro x
    have hH := clineHamiltonian_zero_of_heteroclinic hp hpp hode hp0 hd0 x
    unfold clineHamiltonian at hH
    have hSq : deriv p x ^ 2 = ((2 / w) * p x * (1 - p x)) ^ 2 := by
      have hCoeff : (2 / w) ^ 2 = 2 * s / σ ^ 2 := by
        rw [div_pow, hwSq]
        field_simp
      have hMul : deriv p x ^ 2 = (2 * s / σ ^ 2) * (p x * (1 - p x)) ^ 2 := by
        have hσ2 : σ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hσ)
        field_simp at hH ⊢
        linarith
      rw [hMul, ← hCoeff]
      ring
    have hNonneg1 : 0 ≤ deriv p x := deriv_nonneg_of_strictMono hmono (hp x)
    have hpx := hmem x
    have hNonneg2 : 0 ≤ (2 / w) * p x * (1 - p x) := by
      have h1 : 0 < p x := hpx.1
      have h2 : 0 < 1 - p x := sub_pos.mpr hpx.2
      positivity
    exact (sq_eq_sq₀ hNonneg1 hNonneg2).mp hSq
  let g : ℝ → ℝ := fun x ↦ Real.artanh (2 * p x - 1) - x / w
  have hgDeriv : ∀ x, HasDerivAt g 0 x := by
    intro x
    have hpx := hmem x
    have hu : 2 * p x - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hpx.1], by linarith [hpx.2]⟩
    have hInner : HasDerivAt (fun y ↦ 2 * p y - 1) (2 * deriv p x) x :=
      ((hp x).hasDerivAt.const_mul 2).sub_const 1
    have hComp : HasDerivAt (fun y ↦ Real.artanh (2 * p y - 1))
        ((1 - (2 * p x - 1) ^ 2)⁻¹ * (2 * deriv p x)) x :=
      HasDerivAt.comp (h₂ := Real.artanh) x (hasDerivAt_artanh hu) hInner
    have hLin : HasDerivAt (fun y ↦ y / w) (1 / w) x := (hasDerivAt_id x).div_const w
    refine (hComp.sub hLin).congr_deriv ?_
    rw [hDerivEq x]
    have h1 : p x ≠ 0 := ne_of_gt hpx.1
    have h2 : 1 - p x ≠ 0 := ne_of_gt (sub_pos.mpr hpx.2)
    have hFact : 1 - (2 * p x - 1) ^ 2 = 4 * p x * (1 - p x) := by ring
    rw [hFact]
    field_simp
    ring
  have hgConst : ∀ x, g x = g 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hgDeriv z).differentiableAt)
      (fun z ↦ (hgDeriv z).deriv) x 0
  let x₀ : ℝ := -w * Real.artanh (2 * p 0 - 1)
  refine ⟨x₀, ?_, ?_⟩
  · intro x
    have hgx : Real.artanh (2 * p x - 1) = (x - x₀) / w := by
      have h := hgConst x
      simp only [g, zero_div, sub_zero] at h
      have hwne : w ≠ 0 := ne_of_gt hw
      simp only [x₀]
      field_simp at h ⊢
      linarith
    have hpx := hmem x
    have hu : 2 * p x - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hpx.1], by linarith [hpx.2]⟩
    have hTanh : 2 * p x - 1 = Real.tanh ((x - x₀) / w) := by
      rw [← hgx, Real.tanh_artanh hu]
    unfold tanhCline
    linarith
  · intro x₁ hx₁
    have h0 := hx₁ 0
    have hx0 : p 0 = tanhCline w x₀ 0 := by
      have hpx := hmem 0
      have hu : 2 * p 0 - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hpx.1], by linarith [hpx.2]⟩
      have hArg : (0 - x₀) / w = Real.artanh (2 * p 0 - 1) := by
        simp only [x₀]
        have hwne : w ≠ 0 := ne_of_gt hw
        field_simp
        ring
      unfold tanhCline
      rw [hArg, Real.tanh_artanh hu]
      ring
    have hEq : tanhCline w x₁ 0 = tanhCline w x₀ 0 := h0.symm.trans hx0
    unfold tanhCline at hEq
    have hTanhEq : Real.tanh ((0 - x₁) / w) = Real.tanh ((0 - x₀) / w) := by linarith
    have hArgEq : (0 - x₁) / w = (0 - x₀) / w := Real.tanh_injective hTanhEq
    have hwne : w ≠ 0 := ne_of_gt hw
    field_simp at hArgEq
    linarith

theorem continuous_permeable_barrier_strength {σ κ Δp slope : ℝ}
    (hκ : κ ≠ 0) (hslope : slope ≠ 0)
    (hflux : (σ ^ 2 / 2) * slope = κ * Δp) :
    barrierStrength Δp slope = σ ^ 2 / (2 * κ) := by
  unfold barrierStrength
  field_simp
  linarith

theorem stepping_stone_barrier_strength {m m_b step_b δ : ℝ}
    (hm : m ≠ 0) (hmb : m_b ≠ 0) (hδ : δ ≠ 0)
    (hflux : m_b * step_b = m * δ) :
    barrierStrength (step_b - δ) δ = m / m_b - 1 ∧
      m / (1 + barrierStrength (step_b - δ) δ) = m_b := by
  have hB : barrierStrength (step_b - δ) δ = m / m_b - 1 := by
    unfold barrierStrength
    field_simp
    linarith
  refine ⟨hB, ?_⟩
  rw [hB, add_sub_cancel]
  field_simp

theorem geneFlowFactor_eq_inv_one_add_couplingRatio {s r : ℝ} (hr : r ≠ 0) :
    geneFlowFactor s r = (1 + couplingRatio s r)⁻¹ := by
  unfold geneFlowFactor couplingRatio
  field_simp
  ring

theorem single_locus_barrier_eq_couplingRatio {s r : ℝ} (hr : r ≠ 0) :
    (geneFlowFactor s r)⁻¹ - 1 = couplingRatio s r := by
  unfold geneFlowFactor couplingRatio
  field_simp
  ring

theorem discreteGeneFlowFactor_fixed_point {s r g : ℝ} (hden : s + r - s * r ≠ 0) :
    g = (1 - s) * r + (1 - s) * (1 - r) * g ↔ g = discreteGeneFlowFactor s r := by
  unfold discreteGeneFlowFactor
  constructor
  · intro h
    have hMul : g * (s + r - s * r) = (1 - s) * r := by linarith
    exact eq_div_of_mul_eq hden hMul
  · intro h
    rw [h]
    field_simp
    ring

theorem discreteGeneFlowFactor_le_geneFlowFactor {s r : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hsr : 0 < s + r) :
    discreteGeneFlowFactor s r ≤ geneFlowFactor s r := by
  unfold discreteGeneFlowFactor geneFlowFactor
  have hden : 0 < s + r - s * r := by
    rcases hs0.eq_or_lt with rfl | hsPos
    · linarith
    · have : s * r ≤ r := mul_le_of_le_one_left hr0 hs1
      linarith
  rw [div_le_div_iff₀ hden hsr]
  nlinarith [sq_nonneg s]

theorem discrete_single_locus_barrier {s r : ℝ}
    (hs : s ≠ 1) (hr : r ≠ 0) :
    (discreteGeneFlowFactor s r)⁻¹ - 1 = s / ((1 - s) * r) := by
  unfold discreteGeneFlowFactor
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  field_simp
  ring

theorem flanked_two_locus_barrier_amplification {θ : ℝ} (hθ : 0 < θ) :
    flankedTwoLocusBarrier θ = 2 * θ + θ ^ 2 ∧
      2 * θ < flankedTwoLocusBarrier θ ∧
      flankedTwoLocusBarrier θ / (2 * θ) = 1 + θ / 2 := by
  have hEq : flankedTwoLocusBarrier θ = 2 * θ + θ ^ 2 := by
    unfold flankedTwoLocusBarrier
    ring
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    nlinarith [sq_pos_of_pos hθ]
  · rw [hEq]
    have hθne : θ ≠ 0 := ne_of_gt hθ
    field_simp

theorem n_locus_barrier_superadditive {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (n : ℝ) * θ < (1 + θ) ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [sq_pos_of_pos hθ]
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have hkPos : (0 : ℝ) < k := by
      have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
      linarith
    have h1 : 1 + (k : ℝ) * θ < (1 + θ) ^ k := by linarith
    have h2 : (1 + (k : ℝ) * θ) * (1 + θ) < (1 + θ) ^ k * (1 + θ) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    nlinarith [sq_pos_of_pos hθ]

theorem nLocusBarrier_eq_inv_geneFlowFactor_pow {n : ℕ} {s r : ℝ} (hr : r ≠ 0) :
    nLocusBarrier n (couplingRatio s r) = (geneFlowFactor s r ^ n)⁻¹ - 1 := by
  unfold nLocusBarrier
  rw [geneFlowFactor_eq_inv_one_add_couplingRatio hr, inv_pow, inv_inv]

end Rhone.Dynamics.BartonTensionZone
