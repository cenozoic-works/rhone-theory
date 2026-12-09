/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Coupled eco-evolutionary feedback and critical environmental-change speed -/

@[expose] public section

open Filter
open scoped Topology

namespace Rhone.Dynamics.EcoEvolutionaryFeedback

private theorem tendsto_atTop_add_nhds {f g : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t => f t + g t) atTop atTop := by
  rw [Filter.tendsto_atTop] at hf ⊢
  intro b
  have h1 := hf (b - (L - 1))
  have h2 := hg.eventually (Ici_mem_nhds (by linarith : L - 1 < L))
  exact (h1.and h2).mono fun t ⟨ht1, ht2⟩ => by linarith

private theorem tendsto_atBot_add_nhds {f g : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop atBot) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t => f t + g t) atTop atBot := by
  rw [Filter.tendsto_atBot] at hf ⊢
  intro b
  have h1 := hf (b - (L + 1))
  have h2 := hg.eventually (Iic_mem_nhds (by linarith : L < L + 1))
  exact (h1.and h2).mono fun t ⟨ht1, ht2⟩ => by linarith

private theorem tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.exp (-a * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

section Model

structure EcoEvoParams where
  rMax : ℝ
  VG : ℝ
  VS : ℝ
  hrMax : 0 < rMax
  hVG : 0 < VG
  hVS : 0 < VS

noncomputable def EcoEvoParams.adaptRate (p : EcoEvoParams) : ℝ :=
  p.VG / p.VS

theorem EcoEvoParams.adaptRate_pos (p : EcoEvoParams) :
    0 < p.adaptRate :=
  div_pos p.hVG p.hVS

def movingOptimum (k t : ℝ) : ℝ :=
  k * t

noncomputable def perCapitaGrowth (p : EcoEvoParams) (z θ : ℝ) : ℝ :=
  p.rMax - (z - θ) ^ 2 / (2 * p.VS)

structure IsCoupledEcoEvoSolution (p : EcoEvoParams) (θ z N : ℝ → ℝ) : Prop where
  deriv_z : ∀ t, HasDerivAt z (p.VG / p.VS * (θ t - z t)) t
  deriv_N : ∀ t, HasDerivAt N (N t * perCapitaGrowth p (z t) (θ t)) t
  pos_N : ∀ t, 0 < N t

end Model

section MovingOptimum

noncomputable def steadyStateLag (p : EcoEvoParams) (k : ℝ) : ℝ :=
  k * p.VS / p.VG

noncomputable def movingLag (p : EcoEvoParams) (k z0 t : ℝ) : ℝ :=
  steadyStateLag p k + (-z0 - steadyStateLag p k) * Real.exp (-(p.VG / p.VS) * t)

noncomputable def movingPhenotype (p : EcoEvoParams) (k z0 t : ℝ) : ℝ :=
  k * t - movingLag p k z0 t

noncomputable def asymptoticGrowthRate (p : EcoEvoParams) (k : ℝ) : ℝ :=
  p.rMax - k ^ 2 * p.VS / (2 * p.VG ^ 2)

noncomputable def movingLogGrowth (p : EcoEvoParams) (k z0 t : ℝ) : ℝ :=
  let L := steadyStateLag p k
  let c := -z0 - L
  let a := p.VG / p.VS
  asymptoticGrowthRate p k * t - L * c / p.VG * (1 - Real.exp (-a * t)) -
    c ^ 2 / (4 * p.VG) * (1 - Real.exp (-2 * a * t))

noncomputable def movingPop (p : EcoEvoParams) (k z0 N0 t : ℝ) : ℝ :=
  N0 * Real.exp (movingLogGrowth p k z0 t)

theorem hasDerivAt_movingPhenotype (p : EcoEvoParams) (k z0 t : ℝ) :
    HasDerivAt (movingPhenotype p k z0)
      (p.VG / p.VS * (movingOptimum k t - movingPhenotype p k z0 t)) t := by
  unfold movingPhenotype movingLag movingOptimum steadyStateLag
  have h1 : HasDerivAt (fun s => k * s) (k * 1) t := (hasDerivAt_id t).const_mul k
  have h2 : HasDerivAt (fun s => -(p.VG / p.VS) * s) (-(p.VG / p.VS) * 1) t :=
    (hasDerivAt_id t).const_mul (-(p.VG / p.VS))
  have h3 : HasDerivAt
      (fun s => k * p.VS / p.VG + (-z0 - k * p.VS / p.VG) * Real.exp (-(p.VG / p.VS) * s))
      ((-z0 - k * p.VS / p.VG) * (Real.exp (-(p.VG / p.VS) * t) * (-(p.VG / p.VS) * 1))) t :=
    (h2.exp.const_mul (-z0 - k * p.VS / p.VG)).const_add (k * p.VS / p.VG)
  convert h1.sub h3 using 1
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hVS : p.VS ≠ 0 := p.hVS.ne'
  field_simp [hVG, hVS]
  ring

theorem hasDerivAt_movingLogGrowth (p : EcoEvoParams) (k z0 t : ℝ) :
    HasDerivAt (movingLogGrowth p k z0)
      (perCapitaGrowth p (movingPhenotype p k z0 t) (movingOptimum k t)) t := by
  unfold movingLogGrowth perCapitaGrowth movingPhenotype movingLag movingOptimum
  unfold steadyStateLag asymptoticGrowthRate
  set L : ℝ := k * p.VS / p.VG
  set c : ℝ := -z0 - L
  set a : ℝ := p.VG / p.VS
  have h1 : HasDerivAt (fun s => (p.rMax - k ^ 2 * p.VS / (2 * p.VG ^ 2)) * s)
      ((p.rMax - k ^ 2 * p.VS / (2 * p.VG ^ 2)) * 1) t :=
    (hasDerivAt_id t).const_mul _
  have ha1 : HasDerivAt (fun s => -a * s) (-a * 1) t := (hasDerivAt_id t).const_mul (-a)
  have h2 : HasDerivAt (fun s => L * c / p.VG * (1 - Real.exp (-a * s)))
      (L * c / p.VG * -(Real.exp (-a * t) * (-a * 1))) t :=
    (ha1.exp.const_sub 1).const_mul (L * c / p.VG)
  have ha2 : HasDerivAt (fun s => -2 * a * s) (-2 * a * 1) t :=
    (hasDerivAt_id t).const_mul (-2 * a)
  have h3 : HasDerivAt (fun s => c ^ 2 / (4 * p.VG) * (1 - Real.exp (-2 * a * s)))
      (c ^ 2 / (4 * p.VG) * -(Real.exp (-2 * a * t) * (-2 * a * 1))) t :=
    (ha2.exp.const_sub 1).const_mul (c ^ 2 / (4 * p.VG))
  convert (h1.sub h2).sub h3 using 1
  have hexp2 : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp2]
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hVS : p.VS ≠ 0 := p.hVS.ne'
  simp only [L, c, a]
  field_simp [hVG, hVS]
  ring

theorem hasDerivAt_movingPop (p : EcoEvoParams) (k z0 N0 t : ℝ) :
    HasDerivAt (movingPop p k z0 N0)
      (movingPop p k z0 N0 t *
        perCapitaGrowth p (movingPhenotype p k z0 t) (movingOptimum k t)) t := by
  unfold movingPop
  convert ((hasDerivAt_movingLogGrowth p k z0 t).exp).const_mul N0 using 1
  ring

theorem movingEcoEvo_isSolution (p : EcoEvoParams) (k z0 : ℝ) {N0 : ℝ} (hN0 : 0 < N0) :
    IsCoupledEcoEvoSolution p (movingOptimum k) (movingPhenotype p k z0)
      (movingPop p k z0 N0) where
  deriv_z := hasDerivAt_movingPhenotype p k z0
  deriv_N := hasDerivAt_movingPop p k z0 N0
  pos_N := fun _ => mul_pos hN0 (Real.exp_pos _)

theorem eq_movingPhenotype_of_isSolution (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N) :
    ∀ t, z t = movingPhenotype p k (z 0) t := by
  intro t
  set a : ℝ := p.VG / p.VS
  set L : ℝ := steadyStateLag p k
  let g : ℝ → ℝ := fun s => Real.exp (a * s) * (k * s - z s - L)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hE : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * s) * (a * 1)) s :=
      ((hasDerivAt_id s).const_mul a).exp
    have hD : HasDerivAt (fun u => k * u - z u - L)
        (k * 1 - p.VG / p.VS * (movingOptimum k s - z s)) s :=
      (((hasDerivAt_id s).const_mul k).sub (h.deriv_z s)).sub_const L
    convert hE.mul hD using 1
    have hVG : p.VG ≠ 0 := p.hVG.ne'
    have hVS : p.VS ≠ 0 := p.hVS.ne'
    simp only [a, L, steadyStateLag, movingOptimum]
    field_simp [hVG, hVS]
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have h0 : g 0 = -z 0 - L := by
    simp [g]
  have hEq : Real.exp (a * t) * (k * t - z t - L) = -z 0 - L := hconst.trans h0
  have hmul := congrArg (fun x => Real.exp (-a * t) * x) hEq
  have hcancel : Real.exp (-a * t) * (Real.exp (a * t) * (k * t - z t - L)) = k * t - z t - L := by
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -a * t + a * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  unfold movingPhenotype movingLag
  simp only [a, L] at hmul
  linarith

theorem eq_movingPop_of_isSolution (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N) :
    ∀ t, N t = movingPop p k (z 0) (N 0) t := by
  intro t
  have hz := eq_movingPhenotype_of_isSolution p k h
  let f : ℝ → ℝ := fun s => N s * Real.exp (-movingLogGrowth p k (z 0) s)
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hN : HasDerivAt N
        (N s * perCapitaGrowth p (movingPhenotype p k (z 0) s) (movingOptimum k s)) s := by
      simpa only [hz s] using h.deriv_N s
    have hE : HasDerivAt (fun u => Real.exp (-movingLogGrowth p k (z 0) u))
        (Real.exp (-movingLogGrowth p k (z 0) s) *
          -perCapitaGrowth p (movingPhenotype p k (z 0) s) (movingOptimum k s)) s :=
      (hasDerivAt_movingLogGrowth p k (z 0) s).neg.exp
    convert hN.mul hE using 1
    ring
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hlog0 : movingLogGrowth p k (z 0) 0 = 0 := by
    simp [movingLogGrowth]
  have h0 : f 0 = N 0 := by
    simp [f, hlog0]
  have hEq : N t * Real.exp (-movingLogGrowth p k (z 0) t) = N 0 := hconst.trans h0
  have hmul := congrArg (fun x => x * Real.exp (movingLogGrowth p k (z 0) t)) hEq
  have hcancel :
      N t * Real.exp (-movingLogGrowth p k (z 0) t) * Real.exp (movingLogGrowth p k (z 0) t) =
        N t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  exact hmul

theorem lag_error_eq (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N) (t : ℝ) :
    |movingOptimum k t - z t - steadyStateLag p k| =
      |-z 0 - steadyStateLag p k| * Real.exp (-(p.VG / p.VS) * t) := by
  have hz := eq_movingPhenotype_of_isSolution p k h t
  have hsub : movingOptimum k t - z t - steadyStateLag p k =
      (-z 0 - steadyStateLag p k) * Real.exp (-(p.VG / p.VS) * t) := by
    rw [hz]
    unfold movingOptimum movingPhenotype movingLag
    ring
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem lag_tendsto_steadyState (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N) :
    Tendsto (fun t => movingOptimum k t - z t) atTop (𝓝 (steadyStateLag p k)) := by
  have heq : (fun t => movingOptimum k t - z t) =
      fun t => steadyStateLag p k + (-z 0 - steadyStateLag p k) *
        Real.exp (-(p.VG / p.VS) * t) := by
    funext t
    rw [eq_movingPhenotype_of_isSolution p k h t]
    unfold movingOptimum movingPhenotype movingLag
    ring
  rw [heq]
  have hexp : Tendsto (fun t => Real.exp (-(p.VG / p.VS) * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop p.adaptRate_pos
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

end MovingOptimum

section CriticalSpeed

noncomputable def kCrit (rMax VG VS : ℝ) : ℝ :=
  VG * Real.sqrt (2 * rMax / VS)

theorem kCrit_pos {rMax VG VS : ℝ} (hr : 0 < rMax) (hVG : 0 < VG) (hVS : 0 < VS) :
    0 < kCrit rMax VG VS :=
  mul_pos hVG (Real.sqrt_pos.mpr (div_pos (by linarith) hVS))

private theorem asymptoticGrowthRate_eq_factor (p : EcoEvoParams) (k : ℝ) :
    asymptoticGrowthRate p k =
      p.VS / (2 * p.VG ^ 2) * (kCrit p.rMax p.VG p.VS ^ 2 - |k| ^ 2) := by
  unfold asymptoticGrowthRate kCrit
  rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos (by linarith [p.hrMax]) p.hVS)), sq_abs]
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hVS : p.VS ≠ 0 := p.hVS.ne'
  field_simp [hVG, hVS]

theorem asymptoticGrowthRate_eq_zero_iff (p : EcoEvoParams) (k : ℝ) :
    asymptoticGrowthRate p k = 0 ↔ |k| = kCrit p.rMax p.VG p.VS := by
  rw [asymptoticGrowthRate_eq_factor]
  have hfac : 0 < p.VS / (2 * p.VG ^ 2) := div_pos p.hVS (by positivity [p.hVG])
  have hkc : 0 ≤ kCrit p.rMax p.VG p.VS := le_of_lt (kCrit_pos p.hrMax p.hVG p.hVS)
  constructor
  · intro h
    have hsq : kCrit p.rMax p.VG p.VS ^ 2 - |k| ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h0 | h0
      · linarith
      · exact h0
    have hsq' : |k| ^ 2 = kCrit p.rMax p.VG p.VS ^ 2 := by linarith
    nlinarith [abs_nonneg k, hkc]
  · intro h
    rw [h, sub_self, mul_zero]

theorem asymptoticGrowthRate_pos_iff (p : EcoEvoParams) (k : ℝ) :
    0 < asymptoticGrowthRate p k ↔ |k| < kCrit p.rMax p.VG p.VS := by
  rw [asymptoticGrowthRate_eq_factor]
  have hfac : 0 < p.VS / (2 * p.VG ^ 2) := div_pos p.hVS (by positivity [p.hVG])
  have hkc : 0 ≤ kCrit p.rMax p.VG p.VS := le_of_lt (kCrit_pos p.hrMax p.hVG p.hVS)
  rw [mul_pos_iff_of_pos_left hfac, sub_pos]
  constructor
  · intro h
    nlinarith [abs_nonneg k, hkc]
  · intro h
    nlinarith [abs_nonneg k, hkc]

theorem asymptoticGrowthRate_neg_iff (p : EcoEvoParams) (k : ℝ) :
    asymptoticGrowthRate p k < 0 ↔ kCrit p.rMax p.VG p.VS < |k| := by
  rw [asymptoticGrowthRate_eq_factor]
  have hfac : 0 < p.VS / (2 * p.VG ^ 2) := div_pos p.hVS (by positivity [p.hVG])
  have hkc : 0 ≤ kCrit p.rMax p.VG p.VS := le_of_lt (kCrit_pos p.hrMax p.hVG p.hVS)
  rw [mul_neg_iff]
  constructor
  · intro h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · nlinarith [abs_nonneg k, hkc]
    · linarith
  · intro h
    left
    exact ⟨hfac, by nlinarith [abs_nonneg k, hkc]⟩

private theorem movingLogGrowth_transient_tendsto (p : EcoEvoParams) (k z0 : ℝ) :
    Tendsto
      (fun t =>
        -(steadyStateLag p k * (-z0 - steadyStateLag p k) / p.VG *
            (1 - Real.exp (-(p.VG / p.VS) * t))) -
          (-z0 - steadyStateLag p k) ^ 2 / (4 * p.VG) *
            (1 - Real.exp (-2 * (p.VG / p.VS) * t)))
      atTop
      (𝓝 (-(steadyStateLag p k * (-z0 - steadyStateLag p k) / p.VG) -
        (-z0 - steadyStateLag p k) ^ 2 / (4 * p.VG))) := by
  have h1 : Tendsto (fun t => Real.exp (-(p.VG / p.VS) * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop p.adaptRate_pos
  have h2 : Tendsto (fun t => Real.exp (-2 * (p.VG / p.VS) * t)) atTop (𝓝 0) := by
    have h2' := tendsto_exp_neg_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) p.adaptRate_pos)
    simpa [EcoEvoParams.adaptRate, neg_mul, mul_assoc] using h2'
  have ht1 : Tendsto
      (fun t => -(steadyStateLag p k * (-z0 - steadyStateLag p k) / p.VG *
        (1 - Real.exp (-(p.VG / p.VS) * t))))
      atTop (𝓝 (-(steadyStateLag p k * (-z0 - steadyStateLag p k) / p.VG))) := by
    have h := ((tendsto_const_nhds
      (x := steadyStateLag p k * (-z0 - steadyStateLag p k) / p.VG)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)).neg
    simpa using h
  have ht2 : Tendsto
      (fun t => (-z0 - steadyStateLag p k) ^ 2 / (4 * p.VG) *
        (1 - Real.exp (-2 * (p.VG / p.VS) * t)))
      atTop (𝓝 ((-z0 - steadyStateLag p k) ^ 2 / (4 * p.VG))) := by
    have h := (tendsto_const_nhds
      (x := (-z0 - steadyStateLag p k) ^ 2 / (4 * p.VG))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
    simpa using h
  exact ht1.sub ht2

theorem evo_persistence_below_kCrit (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N)
    (hk : |k| < kCrit p.rMax p.VG p.VS) :
    0 < asymptoticGrowthRate p k ∧ Tendsto N atTop atTop := by
  have hr : 0 < asymptoticGrowthRate p k := (asymptoticGrowthRate_pos_iff p k).mpr hk
  refine ⟨hr, ?_⟩
  have hlog : Tendsto (movingLogGrowth p k (z 0)) atTop atTop := by
    have hlin : Tendsto (fun t => asymptoticGrowthRate p k * t) atTop atTop :=
      tendsto_id.const_mul_atTop hr
    have htr := movingLogGrowth_transient_tendsto p k (z 0)
    have hsum := tendsto_atTop_add_nhds hlin htr
    refine hsum.congr fun t => ?_
    unfold movingLogGrowth
    ring
  have hpop : Tendsto (movingPop p k (z 0) (N 0)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlog).const_mul_atTop (h.pos_N 0)
  exact hpop.congr fun t => (eq_movingPop_of_isSolution p k h t).symm

theorem evo_extinction_above_kCrit (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N)
    (hk : kCrit p.rMax p.VG p.VS < |k|) :
    asymptoticGrowthRate p k < 0 ∧ Tendsto N atTop (𝓝 0) := by
  have hr : asymptoticGrowthRate p k < 0 := (asymptoticGrowthRate_neg_iff p k).mpr hk
  refine ⟨hr, ?_⟩
  have hlog : Tendsto (movingLogGrowth p k (z 0)) atTop atBot := by
    have hlin : Tendsto (fun t => asymptoticGrowthRate p k * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hr
    have htr := movingLogGrowth_transient_tendsto p k (z 0)
    have hsum := tendsto_atBot_add_nhds hlin htr
    refine hsum.congr fun t => ?_
    unfold movingLogGrowth
    ring
  have hpop : Tendsto (movingPop p k (z 0) (N 0)) atTop (𝓝 0) := by
    unfold movingPop
    simpa using (Real.tendsto_exp_atBot.comp hlog).const_mul (N 0)
  exact hpop.congr fun t => (eq_movingPop_of_isSolution p k h t).symm

theorem evo_boundary_at_kCrit (p : EcoEvoParams) (k : ℝ) {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (movingOptimum k) z N)
    (hk : |k| = kCrit p.rMax p.VG p.VS) :
    asymptoticGrowthRate p k = 0 ∧
      Tendsto N atTop
        (𝓝 (N 0 * Real.exp
          (-(steadyStateLag p k * (-z 0 - steadyStateLag p k) / p.VG) -
            (-z 0 - steadyStateLag p k) ^ 2 / (4 * p.VG)))) := by
  have hr : asymptoticGrowthRate p k = 0 := (asymptoticGrowthRate_eq_zero_iff p k).mpr hk
  refine ⟨hr, ?_⟩
  have hlog : Tendsto (movingLogGrowth p k (z 0)) atTop
      (𝓝 (-(steadyStateLag p k * (-z 0 - steadyStateLag p k) / p.VG) -
        (-z 0 - steadyStateLag p k) ^ 2 / (4 * p.VG))) := by
    refine (movingLogGrowth_transient_tendsto p k (z 0)).congr fun t => ?_
    unfold movingLogGrowth
    rw [hr]
    ring
  have hpop : Tendsto (movingPop p k (z 0) (N 0)) atTop
      (𝓝 (N 0 * Real.exp
        (-(steadyStateLag p k * (-z 0 - steadyStateLag p k) / p.VG) -
          (-z 0 - steadyStateLag p k) ^ 2 / (4 * p.VG)))) := by
    unfold movingPop
    exact (Real.continuous_exp.continuousAt.tendsto.comp hlog).const_mul (N 0)
  exact hpop.congr fun t => (eq_movingPop_of_isSolution p k h t).symm

noncomputable def logisticEqCapacity (p : EcoEvoParams) (K k : ℝ) : ℝ :=
  K * asymptoticGrowthRate p k / p.rMax

noncomputable def logisticPop (p : EcoEvoParams) (K k N0 t : ℝ) : ℝ :=
  let Kstar := logisticEqCapacity p K k
  Kstar * N0 / (N0 + (Kstar - N0) * Real.exp (-asymptoticGrowthRate p k * t))

theorem logisticEqCapacity_pos_of_lt_kCrit (p : EcoEvoParams) {K k : ℝ}
    (hK : 0 < K) (hk : |k| < kCrit p.rMax p.VG p.VS) :
    0 < logisticEqCapacity p K k := by
  unfold logisticEqCapacity
  exact div_pos (mul_pos hK ((asymptoticGrowthRate_pos_iff p k).mpr hk)) p.hrMax

theorem logisticEqCapacity_lt_K (p : EcoEvoParams) {K k : ℝ}
    (hK : 0 < K) (hk : k ≠ 0) :
    logisticEqCapacity p K k < K := by
  unfold logisticEqCapacity asymptoticGrowthRate
  have hlag : 0 < k ^ 2 * p.VS / (2 * p.VG ^ 2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hk) p.hVS) (by positivity [p.hVG])
  have hr : p.rMax - k ^ 2 * p.VS / (2 * p.VG ^ 2) < p.rMax := by linarith
  rw [div_lt_iff₀ p.hrMax]
  nlinarith

private theorem logisticDenom_pos (p : EcoEvoParams) {K k N0 t : ℝ}
    (hK : 0 < K) (hN0 : 0 < N0) (hk : |k| < kCrit p.rMax p.VG p.VS) (ht : 0 ≤ t) :
    0 < N0 + (logisticEqCapacity p K k - N0) * Real.exp (-asymptoticGrowthRate p k * t) := by
  have hr : 0 < asymptoticGrowthRate p k := (asymptoticGrowthRate_pos_iff p k).mpr hk
  have hKstar : 0 < logisticEqCapacity p K k := logisticEqCapacity_pos_of_lt_kCrit p hK hk
  have hexp_pos : 0 < Real.exp (-asymptoticGrowthRate p k * t) := Real.exp_pos _
  have hexp_le : Real.exp (-asymptoticGrowthRate p k * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hrewrite :
      N0 + (logisticEqCapacity p K k - N0) * Real.exp (-asymptoticGrowthRate p k * t) =
        N0 * (1 - Real.exp (-asymptoticGrowthRate p k * t)) +
          logisticEqCapacity p K k * Real.exp (-asymptoticGrowthRate p k * t) := by
    ring
  rw [hrewrite]
  nlinarith

theorem logisticPop_zero (p : EcoEvoParams) {K k N0 : ℝ}
    (hK : 0 < K) (hk : |k| < kCrit p.rMax p.VG p.VS) :
    logisticPop p K k N0 0 = N0 := by
  unfold logisticPop
  have hKstar : logisticEqCapacity p K k ≠ 0 :=
    (logisticEqCapacity_pos_of_lt_kCrit p hK hk).ne'
  simp [mul_div_cancel_left₀ _ hKstar]

theorem logisticPop_pos (p : EcoEvoParams) {K k N0 t : ℝ}
    (hK : 0 < K) (hN0 : 0 < N0) (hk : |k| < kCrit p.rMax p.VG p.VS) (ht : 0 ≤ t) :
    0 < logisticPop p K k N0 t := by
  unfold logisticPop
  exact div_pos (mul_pos (logisticEqCapacity_pos_of_lt_kCrit p hK hk) hN0)
    (logisticDenom_pos p hK hN0 hk ht)

theorem hasDerivAt_logisticPop (p : EcoEvoParams) {K k N0 t : ℝ}
    (hK : 0 < K) (hN0 : 0 < N0) (hk : |k| < kCrit p.rMax p.VG p.VS) (ht : 0 ≤ t) :
    HasDerivAt (logisticPop p K k N0)
      (logisticPop p K k N0 t *
        (asymptoticGrowthRate p k - p.rMax * logisticPop p K k N0 t / K)) t := by
  set r : ℝ := asymptoticGrowthRate p k
  set Kstar : ℝ := logisticEqCapacity p K k
  set D : ℝ → ℝ := fun s => N0 + (Kstar - N0) * Real.exp (-r * s)
  have hDpos : 0 < D t := logisticDenom_pos p hK hN0 hk ht
  have hDne : D t ≠ 0 := hDpos.ne'
  have hD : HasDerivAt D ((Kstar - N0) * (Real.exp (-r * t) * (-r * 1))) t :=
    ((((hasDerivAt_id t).const_mul (-r)).exp).const_mul (Kstar - N0)).const_add N0
  have hinv : HasDerivAt (fun s => (D s)⁻¹)
      (-((Kstar - N0) * (Real.exp (-r * t) * (-r * 1))) / D t ^ 2) t :=
    hD.inv hDne
  have hpop : logisticPop p K k N0 = fun s => (Kstar * N0) * (D s)⁻¹ := by
    funext s
    unfold logisticPop
    rw [div_eq_mul_inv]
  rw [hpop]
  convert hinv.const_mul (Kstar * N0) using 1
  have hrK : p.rMax * (Kstar * N0 * (D t)⁻¹) / K = r * N0 * (D t)⁻¹ := by
    have hrMax : p.rMax ≠ 0 := p.hrMax.ne'
    have hKne : K ≠ 0 := hK.ne'
    simp only [Kstar, logisticEqCapacity, r]
    field_simp [hDne, hrMax, hKne]
  rw [hrK]
  have hD_def : (Kstar - N0) * Real.exp (-r * t) = D t - N0 := by
    simp only [D]
    ring
  have hnum : -((Kstar - N0) * (Real.exp (-r * t) * (-r * 1))) = r * (D t - N0) := by
    calc -((Kstar - N0) * (Real.exp (-r * t) * (-r * 1)))
        = r * ((Kstar - N0) * Real.exp (-r * t)) := by ring
      _ = r * (D t - N0) := by rw [hD_def]
  rw [hnum]
  field_simp [hDne]

theorem logistic_persistence_tendsto_Kstar (p : EcoEvoParams) {K k N0 : ℝ}
    (_hK : 0 < K) (hN0 : 0 < N0) (hk : |k| < kCrit p.rMax p.VG p.VS) :
    Tendsto (logisticPop p K k N0) atTop (𝓝 (logisticEqCapacity p K k)) := by
  have hr : 0 < asymptoticGrowthRate p k := (asymptoticGrowthRate_pos_iff p k).mpr hk
  have hexp : Tendsto (fun t => Real.exp (-asymptoticGrowthRate p k * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hr
  have hdenom : Tendsto
      (fun t => N0 + (logisticEqCapacity p K k - N0) * Real.exp (-asymptoticGrowthRate p k * t))
      atTop (𝓝 N0) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hquot : Tendsto (logisticPop p K k N0) atTop
      (𝓝 (logisticEqCapacity p K k * N0 / N0)) :=
    tendsto_const_nhds.div hdenom hN0.ne'
  simpa [mul_div_cancel_right₀ _ hN0.ne'] using hquot

end CriticalSpeed

section SuddenShift

noncomputable def suddenShiftLag (p : EcoEvoParams) (θ0 t : ℝ) : ℝ :=
  θ0 * Real.exp (-(p.VG / p.VS) * t)

noncomputable def suddenShiftPhenotype (p : EcoEvoParams) (θ0 t : ℝ) : ℝ :=
  θ0 * (1 - Real.exp (-(p.VG / p.VS) * t))

noncomputable def suddenShiftLogGrowth (p : EcoEvoParams) (θ0 t : ℝ) : ℝ :=
  p.rMax * t - θ0 ^ 2 / (4 * p.VG) * (1 - Real.exp (-2 * (p.VG / p.VS) * t))

noncomputable def suddenShiftPop (p : EcoEvoParams) (θ0 N0 t : ℝ) : ℝ :=
  N0 * Real.exp (suddenShiftLogGrowth p θ0 t)

theorem hasDerivAt_suddenShiftPhenotype (p : EcoEvoParams) (θ0 t : ℝ) :
    HasDerivAt (suddenShiftPhenotype p θ0)
      (p.VG / p.VS * (θ0 - suddenShiftPhenotype p θ0 t)) t := by
  unfold suddenShiftPhenotype
  have h1 : HasDerivAt (fun s => -(p.VG / p.VS) * s) (-(p.VG / p.VS) * 1) t :=
    (hasDerivAt_id t).const_mul (-(p.VG / p.VS))
  convert (h1.exp.const_sub 1).const_mul θ0 using 1
  ring

theorem hasDerivAt_suddenShiftLogGrowth (p : EcoEvoParams) (θ0 t : ℝ) :
    HasDerivAt (suddenShiftLogGrowth p θ0)
      (perCapitaGrowth p (suddenShiftPhenotype p θ0 t) θ0) t := by
  unfold suddenShiftLogGrowth perCapitaGrowth suddenShiftPhenotype
  have h1 : HasDerivAt (fun s => p.rMax * s) (p.rMax * 1) t :=
    (hasDerivAt_id t).const_mul p.rMax
  have h2 : HasDerivAt (fun s => -2 * (p.VG / p.VS) * s) (-2 * (p.VG / p.VS) * 1) t :=
    (hasDerivAt_id t).const_mul (-2 * (p.VG / p.VS))
  have h3 : HasDerivAt
      (fun s => θ0 ^ 2 / (4 * p.VG) * (1 - Real.exp (-2 * (p.VG / p.VS) * s)))
      (θ0 ^ 2 / (4 * p.VG) * -(Real.exp (-2 * (p.VG / p.VS) * t) * (-2 * (p.VG / p.VS) * 1))) t :=
    (h2.exp.const_sub 1).const_mul (θ0 ^ 2 / (4 * p.VG))
  convert h1.sub h3 using 1
  have hexp2 : Real.exp (-2 * (p.VG / p.VS) * t) = Real.exp (-(p.VG / p.VS) * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp2]
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hVS : p.VS ≠ 0 := p.hVS.ne'
  field_simp [hVG, hVS]
  ring

theorem hasDerivAt_suddenShiftPop (p : EcoEvoParams) (θ0 N0 t : ℝ) :
    HasDerivAt (suddenShiftPop p θ0 N0)
      (suddenShiftPop p θ0 N0 t *
        perCapitaGrowth p (suddenShiftPhenotype p θ0 t) θ0) t := by
  unfold suddenShiftPop
  convert ((hasDerivAt_suddenShiftLogGrowth p θ0 t).exp).const_mul N0 using 1
  ring

theorem suddenShift_isSolution (p : EcoEvoParams) (θ0 : ℝ) {N0 : ℝ} (hN0 : 0 < N0) :
    IsCoupledEcoEvoSolution p (fun _ => θ0) (suddenShiftPhenotype p θ0)
      (suddenShiftPop p θ0 N0) where
  deriv_z := hasDerivAt_suddenShiftPhenotype p θ0
  deriv_N := hasDerivAt_suddenShiftPop p θ0 N0
  pos_N := fun _ => mul_pos hN0 (Real.exp_pos _)

theorem eq_suddenShiftPhenotype_of_isSolution (p : EcoEvoParams) {θ0 : ℝ} {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (fun _ => θ0) z N) (hz0 : z 0 = 0) :
    ∀ t, z t = suddenShiftPhenotype p θ0 t := by
  intro t
  set a : ℝ := p.VG / p.VS
  let g : ℝ → ℝ := fun s => Real.exp (a * s) * (θ0 - z s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hE : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * s) * (a * 1)) s :=
      ((hasDerivAt_id s).const_mul a).exp
    have hD : HasDerivAt (fun u => θ0 - z u) (-(p.VG / p.VS * (θ0 - z s))) s :=
      (h.deriv_z s).const_sub θ0
    convert hE.mul hD using 1
    simp only [a]
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have h0 : g 0 = θ0 := by
    simp [g, hz0]
  have hEq : Real.exp (a * t) * (θ0 - z t) = θ0 := hconst.trans h0
  have hmul := congrArg (fun x => Real.exp (-a * t) * x) hEq
  have hcancel : Real.exp (-a * t) * (Real.exp (a * t) * (θ0 - z t)) = θ0 - z t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -a * t + a * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  unfold suddenShiftPhenotype
  simp only [a] at hmul
  linarith

theorem eq_suddenShiftPop_of_isSolution (p : EcoEvoParams) {θ0 : ℝ} {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (fun _ => θ0) z N) (hz0 : z 0 = 0) :
    ∀ t, N t = suddenShiftPop p θ0 (N 0) t := by
  intro t
  have hz := eq_suddenShiftPhenotype_of_isSolution p h hz0
  let f : ℝ → ℝ := fun s => N s * Real.exp (-suddenShiftLogGrowth p θ0 s)
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hN : HasDerivAt N
        (N s * perCapitaGrowth p (suddenShiftPhenotype p θ0 s) θ0) s := by
      simpa only [hz s] using h.deriv_N s
    have hE : HasDerivAt (fun u => Real.exp (-suddenShiftLogGrowth p θ0 u))
        (Real.exp (-suddenShiftLogGrowth p θ0 s) *
          -perCapitaGrowth p (suddenShiftPhenotype p θ0 s) θ0) s :=
      (hasDerivAt_suddenShiftLogGrowth p θ0 s).neg.exp
    convert hN.mul hE using 1
    ring
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hlog0 : suddenShiftLogGrowth p θ0 0 = 0 := by
    simp [suddenShiftLogGrowth]
  have h0 : f 0 = N 0 := by
    simp [f, hlog0]
  have hEq : N t * Real.exp (-suddenShiftLogGrowth p θ0 t) = N 0 := hconst.trans h0
  have hmul := congrArg (fun x => x * Real.exp (suddenShiftLogGrowth p θ0 t)) hEq
  have hcancel :
      N t * Real.exp (-suddenShiftLogGrowth p θ0 t) * Real.exp (suddenShiftLogGrowth p θ0 t) =
        N t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  exact hmul

noncomputable def gomulkiewiczHoltThreshold (p : EcoEvoParams) : ℝ :=
  Real.sqrt (2 * p.rMax * p.VS)

theorem gomulkiewiczHoltThreshold_pos (p : EcoEvoParams) :
    0 < gomulkiewiczHoltThreshold p :=
  Real.sqrt_pos.mpr (by nlinarith [p.hrMax, p.hVS])

noncomputable def gomulkiewiczHoltCrossTime (p : EcoEvoParams) (θ0 : ℝ) : ℝ :=
  (p.VS / p.VG) * Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS))

noncomputable def gomulkiewiczHoltMinPop (p : EcoEvoParams) (θ0 N0 : ℝ) : ℝ :=
  N0 * Real.exp
    ((p.rMax * p.VS / p.VG) * Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS)) -
      (θ0 ^ 2 - 2 * p.rMax * p.VS) / (4 * p.VG))

private theorem exp_neg_two_adapt_crossTime (p : EcoEvoParams) {θ0 : ℝ} (hθ0 : 0 < θ0) :
    Real.exp (-2 * (p.VG / p.VS) * gomulkiewiczHoltCrossTime p θ0) =
      2 * p.rMax * p.VS / θ0 ^ 2 := by
  unfold gomulkiewiczHoltCrossTime
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hVS : p.VS ≠ 0 := p.hVS.ne'
  have hsqrt_pos : 0 < Real.sqrt (2 * p.rMax * p.VS) := gomulkiewiczHoltThreshold_pos p
  have hratio_pos : 0 < θ0 / Real.sqrt (2 * p.rMax * p.VS) := div_pos hθ0 hsqrt_pos
  have hexp_arg :
      -2 * (p.VG / p.VS) * ((p.VS / p.VG) * Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS))) =
        -(Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS)) +
          Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS))) := by
    field_simp [hVG, hVS]
    ring
  rw [hexp_arg, Real.exp_neg, Real.exp_add, Real.exp_log hratio_pos]
  have hsq : Real.sqrt (2 * p.rMax * p.VS) ^ 2 = 2 * p.rMax * p.VS :=
    Real.sq_sqrt (by nlinarith [p.hrMax, p.hVS])
  have hθ0ne : θ0 ≠ 0 := hθ0.ne'
  have hsqrtne : Real.sqrt (2 * p.rMax * p.VS) ≠ 0 := hsqrt_pos.ne'
  field_simp [hθ0ne, hsqrtne]
  linarith [hsq]

private theorem suddenShiftLogGrowth_crossTime (p : EcoEvoParams) {θ0 : ℝ} (hθ0 : 0 < θ0) :
    suddenShiftLogGrowth p θ0 (gomulkiewiczHoltCrossTime p θ0) =
      (p.rMax * p.VS / p.VG) * Real.log (θ0 / Real.sqrt (2 * p.rMax * p.VS)) -
        (θ0 ^ 2 - 2 * p.rMax * p.VS) / (4 * p.VG) := by
  unfold suddenShiftLogGrowth
  rw [exp_neg_two_adapt_crossTime p hθ0]
  unfold gomulkiewiczHoltCrossTime
  have hVG : p.VG ≠ 0 := p.hVG.ne'
  have hθ0ne : θ0 ≠ 0 := hθ0.ne'
  field_simp [hVG, hθ0ne]

private theorem suddenShift_perCapitaGrowth_eq (p : EcoEvoParams) (θ0 t : ℝ) :
    perCapitaGrowth p (suddenShiftPhenotype p θ0 t) θ0 =
      p.rMax - θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) := by
  unfold perCapitaGrowth suddenShiftPhenotype
  have hexp2 : Real.exp (-2 * (p.VG / p.VS) * t) = Real.exp (-(p.VG / p.VS) * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp2]
  ring

theorem gomulkiewiczHolt_U_shape_min (p : EcoEvoParams) {θ0 : ℝ} {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (fun _ => θ0) z N) (hz0 : z 0 = 0)
    (hθ : gomulkiewiczHoltThreshold p < θ0) :
    let tStar := gomulkiewiczHoltCrossTime p θ0
    0 < tStar ∧
    HasDerivAt N 0 tStar ∧
    StrictAntiOn N (Set.Icc 0 tStar) ∧
    StrictMonoOn N (Set.Ici tStar) ∧
    N tStar = gomulkiewiczHoltMinPop p θ0 (N 0) ∧
    (∀ t, 0 ≤ t → N tStar ≤ N t) ∧
    (∀ t, 0 ≤ t → t ≠ tStar → N tStar < N t) ∧
    N tStar < N 0 ∧
    Tendsto N atTop atTop := by
  intro tStar
  have hthresh_pos : 0 < gomulkiewiczHoltThreshold p := gomulkiewiczHoltThreshold_pos p
  have hθ0 : 0 < θ0 := lt_trans hthresh_pos hθ
  have hratio_gt : 1 < θ0 / Real.sqrt (2 * p.rMax * p.VS) :=
    (one_lt_div hthresh_pos).mpr hθ
  have htStar_pos : 0 < tStar :=
    mul_pos (div_pos p.hVS p.hVG) (Real.log_pos hratio_gt)
  have hz := eq_suddenShiftPhenotype_of_isSolution p h hz0
  have hN := eq_suddenShiftPop_of_isSolution p h hz0
  have hN_deriv : ∀ t,
      HasDerivAt N (N t * (p.rMax - θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS))) t :=
    fun t => by
      have hd := h.deriv_N t
      rw [hz t, suddenShift_perCapitaGrowth_eq] at hd
      exact hd
  have hderiv_tStar : HasDerivAt N 0 tStar := by
    convert hN_deriv tStar using 1
    rw [exp_neg_two_adapt_crossTime p hθ0]
    have hVS : p.VS ≠ 0 := p.hVS.ne'
    have hθ0ne : θ0 ≠ 0 := hθ0.ne'
    field_simp [hVS, hθ0ne]
    ring
  have hN_cont : Continuous N := continuous_iff_continuousAt.mpr fun t =>
    (h.deriv_N t).differentiableAt.continuousAt
  have ha2 : 0 < 2 * (p.VG / p.VS) := mul_pos (by norm_num) p.adaptRate_pos
  have hanti : StrictAntiOn N (Set.Icc 0 tStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 tStar) hN_cont.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hN_deriv t).deriv]
    have hexp_gt :
        Real.exp (-2 * (p.VG / p.VS) * tStar) < Real.exp (-2 * (p.VG / p.VS) * t) := by
      apply Real.exp_lt_exp.mpr
      nlinarith [ht.2, ha2]
    rw [exp_neg_two_adapt_crossTime p hθ0] at hexp_gt
    have hgrowth_neg :
        p.rMax - θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) < 0 := by
      have h1 : 2 * p.rMax * p.VS < θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) := by
        have hmul := mul_lt_mul_of_pos_left hexp_gt (sq_pos_of_pos hθ0)
        have hcancel : θ0 ^ 2 * (2 * p.rMax * p.VS / θ0 ^ 2) = 2 * p.rMax * p.VS := by
          field_simp [hθ0.ne']
        linarith
      have h2 : p.rMax < θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) := by
        rw [lt_div_iff₀ (by linarith [p.hVS])]
        linarith
      linarith
    exact mul_neg_of_pos_of_neg (h.pos_N t) hgrowth_neg
  have hmono : StrictMonoOn N (Set.Ici tStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici tStar) hN_cont.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht' : tStar < t := Set.mem_Ioi.mp ht
    rw [(hN_deriv t).deriv]
    have hexp_lt :
        Real.exp (-2 * (p.VG / p.VS) * t) < Real.exp (-2 * (p.VG / p.VS) * tStar) := by
      apply Real.exp_lt_exp.mpr
      nlinarith [ht', ha2]
    rw [exp_neg_two_adapt_crossTime p hθ0] at hexp_lt
    have hgrowth_pos :
        0 < p.rMax - θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) := by
      have h1 : θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) < 2 * p.rMax * p.VS := by
        have hmul := mul_lt_mul_of_pos_left hexp_lt (sq_pos_of_pos hθ0)
        have hcancel : θ0 ^ 2 * (2 * p.rMax * p.VS / θ0 ^ 2) = 2 * p.rMax * p.VS := by
          field_simp [hθ0.ne']
        linarith
      have h2 : θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) < p.rMax := by
        rw [div_lt_iff₀ (by linarith [p.hVS])]
        linarith
      linarith
    exact mul_pos (h.pos_N t) hgrowth_pos
  have hmin_eq : N tStar = gomulkiewiczHoltMinPop p θ0 (N 0) := by
    rw [hN tStar]
    unfold suddenShiftPop gomulkiewiczHoltMinPop
    rw [suddenShiftLogGrowth_crossTime p hθ0]
  have hstrict_min : ∀ t, 0 ≤ t → t ≠ tStar → N tStar < N t := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨ht, le_of_lt hlt⟩ ⟨le_of_lt htStar_pos, le_rfl⟩ hlt
    · exact hmono le_rfl (le_of_lt hgt) hgt
  have hle_min : ∀ t, 0 ≤ t → N tStar ≤ N t := by
    intro t ht
    by_cases hne : t = tStar
    · rw [hne]
    · exact le_of_lt (hstrict_min t ht hne)
  have hlt0 : N tStar < N 0 := hstrict_min 0 le_rfl htStar_pos.ne
  have htendsto : Tendsto N atTop atTop := by
    have hlog : Tendsto (suddenShiftLogGrowth p θ0) atTop atTop := by
      have hlin : Tendsto (fun t => p.rMax * t) atTop atTop :=
        tendsto_id.const_mul_atTop p.hrMax
      have hexp : Tendsto (fun t => Real.exp (-2 * (p.VG / p.VS) * t)) atTop (𝓝 0) := by
        have h' := tendsto_exp_neg_mul_atTop ha2
        simpa [neg_mul, mul_assoc] using h'
      have htr : Tendsto
          (fun t => -(θ0 ^ 2 / (4 * p.VG) * (1 - Real.exp (-2 * (p.VG / p.VS) * t))))
          atTop (𝓝 (-(θ0 ^ 2 / (4 * p.VG)))) := by
        have h' := ((tendsto_const_nhds (x := θ0 ^ 2 / (4 * p.VG))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)).neg
        simpa using h'
      refine (tendsto_atTop_add_nhds hlin htr).congr fun t => ?_
      unfold suddenShiftLogGrowth
      ring
    have hpop : Tendsto (suddenShiftPop p θ0 (N 0)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlog).const_mul_atTop (h.pos_N 0)
    exact hpop.congr fun t => (hN t).symm
  exact ⟨htStar_pos, hderiv_tStar, hanti, hmono, hmin_eq, hle_min, hstrict_min, hlt0, htendsto⟩

theorem gomulkiewiczHolt_no_decline_of_le_thresh (p : EcoEvoParams) {θ0 : ℝ} {z N : ℝ → ℝ}
    (h : IsCoupledEcoEvoSolution p (fun _ => θ0) z N) (hz0 : z 0 = 0)
    (hθ0 : 0 ≤ θ0) (hθ : θ0 ≤ gomulkiewiczHoltThreshold p) :
    StrictMonoOn N (Set.Ici 0) := by
  have hz := eq_suddenShiftPhenotype_of_isSolution p h hz0
  have hN_cont : Continuous N := continuous_iff_continuousAt.mpr fun t =>
    (h.deriv_N t).differentiableAt.continuousAt
  have ha2 : 0 < 2 * (p.VG / p.VS) := mul_pos (by norm_num) p.adaptRate_pos
  have hθ_sq : θ0 ^ 2 ≤ 2 * p.rMax * p.VS := by
    have hsq := mul_le_mul hθ hθ hθ0 (le_of_lt (gomulkiewiczHoltThreshold_pos p))
    rw [← sq, ← sq] at hsq
    unfold gomulkiewiczHoltThreshold at hsq
    rwa [Real.sq_sqrt (by nlinarith [p.hrMax, p.hVS])] at hsq
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hN_cont.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have hd := h.deriv_N t
  rw [hz t, suddenShift_perCapitaGrowth_eq] at hd
  rw [hd.deriv]
  have hexp_lt : Real.exp (-2 * (p.VG / p.VS) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [ht0, ha2])
  have hexp_pos : 0 < Real.exp (-2 * (p.VG / p.VS) * t) := Real.exp_pos _
  have hprod_lt : θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) < 2 * p.rMax * p.VS := by
    have h1 : θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) ≤
        (2 * p.rMax * p.VS) * Real.exp (-2 * (p.VG / p.VS) * t) :=
      mul_le_mul_of_nonneg_right hθ_sq (le_of_lt hexp_pos)
    have hpos2 : 0 < 2 * p.rMax * p.VS := by positivity [p.hrMax, p.hVS]
    have h2 : (2 * p.rMax * p.VS) * Real.exp (-2 * (p.VG / p.VS) * t) < 2 * p.rMax * p.VS := by
      nlinarith [hpos2, hexp_lt]
    linarith
  have hgrowth_pos :
      0 < p.rMax - θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) := by
    have hdiv : θ0 ^ 2 * Real.exp (-2 * (p.VG / p.VS) * t) / (2 * p.VS) < p.rMax := by
      rw [div_lt_iff₀ (by linarith [p.hVS])]
      linarith
    linarith
  exact mul_pos (h.pos_N t) hgrowth_pos

theorem gomulkiewiczHolt_critical_N0 (p : EcoEvoParams) {θ0 N0 Nc : ℝ}
    (hθ : gomulkiewiczHoltThreshold p < θ0) (_hNc : 0 < Nc) :
    0 < gomulkiewiczHoltCrossTime p θ0 ∧
      (Nc ≤ gomulkiewiczHoltMinPop p θ0 N0 ↔
        Nc * Real.exp (-suddenShiftLogGrowth p θ0 (gomulkiewiczHoltCrossTime p θ0)) ≤ N0) := by
  have hthresh_pos : 0 < gomulkiewiczHoltThreshold p := gomulkiewiczHoltThreshold_pos p
  have hθ0 : 0 < θ0 := lt_trans hthresh_pos hθ
  have hratio_gt : 1 < θ0 / Real.sqrt (2 * p.rMax * p.VS) :=
    (one_lt_div hthresh_pos).mpr hθ
  have htStar_pos : 0 < gomulkiewiczHoltCrossTime p θ0 :=
    mul_pos (div_pos p.hVS p.hVG) (Real.log_pos hratio_gt)
  refine ⟨htStar_pos, ?_⟩
  unfold gomulkiewiczHoltMinPop
  rw [← suddenShiftLogGrowth_crossTime p hθ0]
  set x : ℝ := suddenShiftLogGrowth p θ0 (gomulkiewiczHoltCrossTime p θ0)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hneg_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  constructor
  · intro hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hneg_pos)
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  · intro hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

end SuddenShift

end Rhone.Dynamics.EcoEvolutionaryFeedback
