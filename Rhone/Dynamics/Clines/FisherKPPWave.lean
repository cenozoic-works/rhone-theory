/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.Clines.SymmetricUnderdominanceCline
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Fisher KPP wave -/

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.FisherKPPWave
open Filter Set
open scoped Topology

private theorem tangent_bound {w dw : ℝ → ℝ} (hwd : ∀ x, HasDerivAt w (dw x) x)
    {R b y : ℝ} (hy : R ≤ y) (h : ∀ x ≥ R, dw x ≤ b) :
    w y - w R ≤ b*(y-R) := by
  have hd : Differentiable ℝ w := fun x => (hwd x).differentiableAt
  apply (convex_Ici R).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn _ R (mem_Ici.mpr le_rfl) y (mem_Ici.mpr hy) hy
  intro x hx
  rw [(hwd x).deriv]
  exact h x (interior_subset hx)

private theorem impossible_concave_tail {w dw ddw : ℝ → ℝ} {R δ : ℝ}
    (hwd : ∀ x, HasDerivAt w (dw x) x)
    (hdwd : ∀ x, HasDerivAt dw (ddw x) x)
    (hδ : 0 < δ) (hw : ∀ x ≥ R, 0 < w x)
    (hacc : ∀ x ≥ R, ddw x ≤ -δ*w x) : False := by
  have hdd (x : ℝ) (hx : R ≤ x) : ddw x ≤ 0 :=
    (hacc x hx).trans (by nlinarith [mul_pos hδ (hw x hx)])
  have hdw (x : ℝ) (hx : R ≤ x) : 0 ≤ dw x := by
    by_contra! hneg
    have hbound (y : ℝ) (hy : x ≤ y) : dw y ≤ dw x := by
      have hh := tangent_bound hdwd hy (b := 0) (fun t ht => hdd t (hx.trans ht))
      linarith
    let y := x+(w x+1)/(-dw x)
    have hy : x ≤ y := le_add_of_nonneg_right (div_nonneg (by linarith [hw x hx]) (by linarith))
    have hprod : dw x * (y-x) = -(w x+1) := by
      have hn : dw x ≠ 0 := hneg.ne
      dsimp [y]
      field_simp [hn]
      ring
    have hh := tangent_bound hwd hy hbound
    rw [hprod] at hh
    linarith [hw y (hx.trans hy)]
  have hmono (x : ℝ) (hx : R ≤ x) : w R ≤ w x := by
    have hneg : ∀ t, HasDerivAt (fun z => -w z) (-dw t) t := fun t => (hwd t).neg
    have hh := tangent_bound hneg hx (b := 0) (fun t ht => by linarith [hdw t ht])
    linarith
  have hRpos : 0 < w R := hw R le_rfl
  let y := R+(dw R+1)/(δ*w R)
  have hy : R ≤ y :=
    le_add_of_nonneg_right (div_nonneg (by linarith [hdw R le_rfl]) (mul_pos hδ hRpos).le)
  have hprod : (-δ*w R)*(y-R) = -(dw R+1) := by
    dsimp [y]
    field_simp [hδ.ne', hRpos.ne']
    ring
  have hf (x : ℝ) (hx : R ≤ x) : ddw x ≤ -δ*w R :=
    (hacc x hx).trans (mul_le_mul_of_nonpos_left (hmono x hx) (neg_nonpos.mpr hδ.le))
  have hh := tangent_bound hdwd hy hf
  rw [hprod] at hh
  linarith [hdw y hy]

theorem squared_speed_bound (D s v : ℝ) (hD : 0 < D) (hs : 0 < s)
    (p dp ddp : ℝ → ℝ) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hdp : ∀ x, HasDerivAt dp (ddp x) x)
    (hode : ∀ x, D*ddp x + v*dp x + s*p x*(1-p x) = 0)
    (htail : ∀ᶠ x in atTop, 0 < p x) (hlim : Tendsto p atTop (𝓝 0)) :
    4*D*s ≤ v^2 := by
  by_contra! hslow
  let k := v/(2*D)
  let z := s/D-k^2
  have hpos : 0 < z := by
    have hcalc : z = (4*D*s-v^2)/(4*D^2) := by
      unfold z k
      field_simp [hD.ne']
      ring
    rw [hcalc]
    exact div_pos (sub_pos.mpr hslow) (by positivity)
  let δ := z/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsD : 0 < s/D := div_pos hs hD
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htail.and
    (hlim.eventually_lt_const (show 0 < δ/(s/D) from div_pos hδ hsD)))
  let e (x : ℝ) := Real.exp (k*x)
  let w (x : ℝ) := e x*p x
  let dw (x : ℝ) := e x*(k*p x+dp x)
  let ddw (x : ℝ) := e x*(k^2*p x+2*k*dp x+ddp x)
  have he (x : ℝ) : HasDerivAt e (k*e x) x := by
    have hh := ((hasDerivAt_id x).const_mul k).exp
    simpa [e, mul_comm] using hh
  have hw (x : ℝ) : HasDerivAt w (dw x) x := by
    convert (he x).mul (hp x) using 1
    dsimp [dw, w]
    ring
  have hdw (x : ℝ) : HasDerivAt dw (ddw x) x := by
    convert (he x).mul (((hp x).const_mul k).add (hdp x)) using 1
    dsimp [ddw, dw]
    ring
  apply impossible_concave_tail hw hdw hδ
  · intro x hx
    exact mul_pos (Real.exp_pos _) (hR x hx).1
  · intro x hx
    have hid : k^2*p x+2*k*dp x+ddp x = -(z-(s/D)*p x)*p x := by
      unfold z k
      field_simp [hD.ne']
      linear_combination (4*D) * hode x
    have hb : (s/D)*p x ≤ δ := by
      have hh := (lt_div_iff₀ hsD).1 (hR x hx).2
      simpa [mul_comm] using hh.le
    have hcoef : -(z-(s/D)*p x) ≤ -δ := by dsimp [δ] at *; linarith
    change e x*(k^2*p x+2*k*dp x+ddp x) ≤ -δ*(e x*p x)
    rw [hid]
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcoef (hR x hx).1.le) (Real.exp_pos (k*x)).le
    dsimp [e] at *
    nlinarith

theorem textbook_speed_lower_bound (m s v : ℝ) (hm : 0 < m) (hs : 0 < s) (hv : 0 ≤ v)
    (p dp ddp : ℝ → ℝ) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hdp : ∀ x, HasDerivAt dp (ddp x) x)
    (hode : ∀ x, (m/2)*ddp x + v*dp x + s*p x*(1-p x) = 0)
    (htail : ∀ᶠ x in atTop, 0 < p x) (hlim : Tendsto p atTop (𝓝 0)) :
    Real.sqrt (2*m*s) ≤ v := by
  have hsq := squared_speed_bound (m/2) s v (by positivity) hs p dp ddp hp hdp hode htail hlim
  have hroot := Real.sq_sqrt (show 0 ≤ 2*m*s by positivity)
  by_contra! h
  nlinarith [Real.sqrt_nonneg (2*m*s), sq_nonneg (Real.sqrt (2*m*s)-v)]

def specialProfile (k x : ℝ) : ℝ := (underdominanceCline k 0 (-x))^2

theorem special_profile_wave (D k : ℝ) (hk : 0 < k) :
    ∃ dp ddp : ℝ → ℝ,
      (∀ x, HasDerivAt (specialProfile k) (dp x) x) ∧
      (∀ x, HasDerivAt dp (ddp x) x) ∧
      (∀ x, D*ddp x + (5*D*k)*dp x +
        (6*D*k^2)*specialProfile k x*(1-specialProfile k x) = 0) ∧
      (∀ x, specialProfile k x ∈ Ioo 0 1) ∧
      Tendsto (specialProfile k) atBot (𝓝 1) ∧
      Tendsto (specialProfile k) atTop (𝓝 0) := by
  let l (x : ℝ) := underdominanceCline k 0 (-x)
  have hl (x : ℝ) : HasDerivAt l (-k*l x*(1-l x)) x := by
    have h := (hasDerivAt_underdominanceCline k 0 (-x)).comp x (hasDerivAt_neg x)
    change HasDerivAt l ((k*l x*(1-l x)) * (-1)) x at h
    have eq : (k*l x*(1-l x)) * (-1) = -k*l x*(1-l x) := by ring
    rwa [eq] at h
  let dp (x : ℝ) := -2*k*(l x)^2*(1-l x)
  let ddp (x : ℝ) := 2*k^2*(l x)^2*(1-l x)*(2-3*l x)
  refine ⟨dp, ddp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change HasDerivAt (fun y => (l y)^2) (dp x) x
    convert (hl x).pow 2 using 1
    dsimp [dp]
    ring
  · intro x
    have hprod := (((hl x).pow 2).const_mul (-2*k)).mul ((hl x).const_sub 1)
    convert hprod using 1
    dsimp [ddp]
    ring
  · intro x
    change D*ddp x + (5*D*k)*dp x + (6*D*k^2)*(l x)^2*(1-(l x)^2)=0
    dsimp [dp, ddp]
    ring
  · intro x
    have he := underdominanceCline_mem k 0 (-x)
    change (l x)^2 ∈ Ioo 0 1
    exact ⟨sq_pos_of_pos he.1, by nlinarith [he.1, he.2, mul_pos he.1 (sub_pos.mpr he.2)]⟩
  · have h := (underdominanceCline_tendsto_atTop hk 0).comp tendsto_neg_atBot_atTop
    change Tendsto (fun x : ℝ => (underdominanceCline k 0 (-x))^2) atBot (𝓝 1)
    simpa [Function.comp_def] using h.pow 2
  · have h := (underdominanceCline_tendsto_atBot hk 0).comp tendsto_neg_atTop_atBot
    change Tendsto (fun x : ℝ => (underdominanceCline k 0 (-x))^2) atTop (𝓝 0)
    simpa [Function.comp_def] using h.pow 2

end Rhone.Dynamics.FisherKPPWave
