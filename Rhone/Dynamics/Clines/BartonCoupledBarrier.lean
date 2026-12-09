/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Rhone.Dynamics.Clines.BartonTensionZone
public import Rhone.Dynamics.DobzhanskyMuller

/-!
# Coupled two-locus Barton barriers and finite-recombination Dobzhansky–Muller incompatibilities

Source: barton1979_hybrid_zones, §§2–3, pp. 342–356; bank_burger_hermisson2012, sec. 3;
burger2013_migration_selection, sec. 7. -/

@[expose] public section
noncomputable section

namespace Rhone.Dynamics.BartonCoupledBarrier

open Filter Set
open scoped Topology

section TwoDemeCoupledBarrier

/-- Source: barton1979_hybrid_zones, §2. -/
def contTwoLocusSelectedRhs (s m p : ℝ) : ℝ :=
  m - s * p

/-- Source: barton1979_hybrid_zones, §2. -/
def contTwoLocusHaplotypeRhs (s r m uC uR p y : ℝ) : ℝ :=
  m * uC - (s + r) * y + r * p * uR

/-- Source: barton1979_hybrid_zones, §2. -/
def contTwoLocusNeutralFlux (r uR p y : ℝ) : ℝ :=
  r * (y - p * uR)

/-- Source: barton1979_hybrid_zones, §2. -/
theorem contTwoLocus_equilibrium_geneFlowFactor {s r m uC uR p y : ℝ}
    (hs : s ≠ 0) (hsr : s + r ≠ 0)
    (hp : contTwoLocusSelectedRhs s m p = 0)
    (hy : contTwoLocusHaplotypeRhs s r m uC uR p y = 0) :
    p = m / s ∧
    y = (m * uC + r * (m / s) * uR) / (s + r) ∧
    contTwoLocusNeutralFlux r uR p y =
      m * BartonTensionZone.geneFlowFactor s r * (uC - uR) := by
  unfold contTwoLocusSelectedRhs at hp
  unfold contTwoLocusHaplotypeRhs at hy
  have hpEq : p = m / s := eq_div_of_mul_eq hs (by linarith)
  have hyEq : y = (m * uC + r * (m / s) * uR) / (s + r) := by
    apply eq_div_of_mul_eq hsr
    rw [← hpEq]
    linarith
  refine ⟨hpEq, hyEq, ?_⟩
  unfold contTwoLocusNeutralFlux BartonTensionZone.geneFlowFactor
  rw [hpEq, hyEq]
  field_simp [hs, hsr]
  ring

/-- Source: barton1979_hybrid_zones, §2. -/
theorem contTwoLocus_equilibrium_exists {s r m uC uR : ℝ}
    (hs : s ≠ 0) (hsr : s + r ≠ 0) :
    let p := m / s
    let y := (m * uC + r * (m / s) * uR) / (s + r)
    contTwoLocusSelectedRhs s m p = 0 ∧
    contTwoLocusHaplotypeRhs s r m uC uR p y = 0 ∧
    contTwoLocusNeutralFlux r uR p y =
      m * BartonTensionZone.geneFlowFactor s r * (uC - uR) := by
  dsimp only
  have hp : contTwoLocusSelectedRhs s m (m / s) = 0 := by
    unfold contTwoLocusSelectedRhs
    field_simp [hs]
    ring
  have hy : contTwoLocusHaplotypeRhs s r m uC uR (m / s)
      ((m * uC + r * (m / s) * uR) / (s + r)) = 0 := by
    unfold contTwoLocusHaplotypeRhs
    field_simp [hs, hsr]
    ring
  exact ⟨hp, hy, (contTwoLocus_equilibrium_geneFlowFactor hs hsr hp hy).2.2⟩

/-- Source: barton1979_hybrid_zones, §2. -/
def neutralBarrierFitVec (s : ℝ) : Fin 4 → ℝ :=
  ![0, -s, 0, -s]

/-- Source: barton1979_hybrid_zones, §2. -/
def neutralBarrierContinent (uC : ℝ) : Fin 4 → ℝ :=
  ![0, 1 - uC, 0, uC]

/-- Source: barton1979_hybrid_zones, §2. -/
def neutralBarrierRhs (s r m uC : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  let wbar := ∑ j : Fin 4, x j * neutralBarrierFitVec s j
  x i * (neutralBarrierFitVec s i - wbar) -
    DobzhanskyMuller.dmiSign i * r * DobzhanskyMuller.dmiLD x +
    m * (neutralBarrierContinent uC i - x i)

/-- Source: barton1979_hybrid_zones, §2. -/
def finiteMigEffRate (m s r : ℝ) : ℝ :=
  m * r / (s + r * (1 - m / s))

/-- Source: barton1979_hybrid_zones, §2. -/
theorem neutralBarrierRhs_exact_dynamics (s r m uC p uA uR : ℝ) :
    let x : Fin 4 → ℝ := ![(1 - p) * (1 - uR), p * (1 - uA), (1 - p) * uR, p * uA]
    (neutralBarrierRhs s r m uC x 1 + neutralBarrierRhs s r m uC x 3 =
      (1 - p) * (m - s * p)) ∧
    (neutralBarrierRhs s r m uC x 2 + neutralBarrierRhs s r m uC x 3 =
      -s * DobzhanskyMuller.dmiLD x + m * (uC - (x 2 + x 3))) ∧
    (neutralBarrierRhs s r m uC x 2 +
      uR * (neutralBarrierRhs s r m uC x 1 + neutralBarrierRhs s r m uC x 3) =
      r * p * (1 - p) * (uA - uR)) ∧
    (neutralBarrierRhs s r m uC x 3 -
      uA * (neutralBarrierRhs s r m uC x 1 + neutralBarrierRhs s r m uC x 3) =
      m * (uC - uA) - r * p * (1 - p) * (uA - uR)) := by
  dsimp only
  simp only [neutralBarrierRhs, neutralBarrierFitVec, neutralBarrierContinent,
    DobzhanskyMuller.dmiSign, DobzhanskyMuller.dmiLD, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Source: barton1979_hybrid_zones, §2. -/
theorem neutralBarrier_finiteMig_quasiEquilibrium {s r m uC uR : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hm0 : 0 < m) (hms : m < s) :
    let p := m / s
    let uA := (s * uC + r * (1 - m / s) * uR) / (s + r * (1 - m / s))
    let x : Fin 4 → ℝ := ![(1 - p) * (1 - uR), p * (1 - uA), (1 - p) * uR, p * uA]
    (neutralBarrierRhs s r m uC x 1 + neutralBarrierRhs s r m uC x 3 = 0) ∧
    (neutralBarrierRhs s r m uC x 3 -
      uA * (neutralBarrierRhs s r m uC x 1 + neutralBarrierRhs s r m uC x 3) = 0) ∧
    (neutralBarrierRhs s r m uC x 2 / (1 - p) = finiteMigEffRate m s r * (uC - uR)) := by
  dsimp only
  set p : ℝ := m / s
  have hp1 : 0 < 1 - p := by
    dsimp only [p]
    rw [sub_pos, div_lt_one hs]
    exact hms
  have hden : 0 < s + r * (1 - p) := by positivity
  set uA : ℝ := (s * uC + r * (1 - p) * uR) / (s + r * (1 - p))
  have hdyn := neutralBarrierRhs_exact_dynamics s r m uC p uA uR
  have hdp : (1 - p) * (m - s * p) = 0 := by
    dsimp only [p]
    field_simp [hs.ne']
    ring
  set d : ℝ := s + r * (1 - p)
  have hd : d ≠ 0 := hden.ne'
  have hduA : m * (uC - uA) - r * p * (1 - p) * (uA - uR) = 0 := by
    have hmul : (m * (uC - uA) - r * p * (1 - p) * (uA - uR)) * d = 0 := by
      dsimp only [uA]
      change (m * (uC - (s * uC + r * (1 - p) * uR) / d) -
        r * p * (1 - p) * ((s * uC + r * (1 - p) * uR) / d - uR)) * d = 0
      have hclear : (m * (uC - (s * uC + r * (1 - p) * uR) / d) -
          r * p * (1 - p) * ((s * uC + r * (1 - p) * uR) / d - uR)) * d =
          m * (uC * d - (s * uC + r * (1 - p) * uR)) -
            r * p * (1 - p) * ((s * uC + r * (1 - p) * uR) - uR * d) := by
        field_simp [hd]
      rw [hclear]
      dsimp only [d, p]
      field_simp [hs.ne']
      ring
    exact (mul_eq_zero.mp hmul).resolve_right hd
  refine ⟨hdyn.1.trans hdp, hdyn.2.2.2.trans hduA, ?_⟩
  have hx2 : neutralBarrierRhs s r m uC
      ![(1 - p) * (1 - uR), p * (1 - uA), (1 - p) * uR, p * uA] 2 =
      r * p * (1 - p) * (uA - uR) := by
    have h := hdyn.2.2.1
    rw [hdyn.1.trans hdp, mul_zero, add_zero] at h
    exact h
  rw [hx2]
  unfold finiteMigEffRate
  have hmul : (r * p * (1 - p) * (uA - uR) / (1 - p)) * d =
      (m * r / (s + r * (1 - m / s)) * (uC - uR)) * d := by
    have h1 : (r * p * (1 - p) * (uA - uR) / (1 - p)) * d =
        r * p * ((s * uC + r * (1 - p) * uR) - uR * d) := by
      dsimp only [uA]
      change (r * p * (1 - p) * ((s * uC + r * (1 - p) * uR) / d - uR) / (1 - p)) * d = _
      field_simp [hp1.ne', hd]
    have h2 : (m * r / (s + r * (1 - m / s)) * (uC - uR)) * d = m * r * (uC - uR) := by
      change (m * r / d * (uC - uR)) * d = m * r * (uC - uR)
      field_simp [hd]
    rw [h1, h2]
    dsimp only [d, p]
    field_simp [hs.ne']
    ring
  exact mul_right_cancel₀ hd hmul

/-- Source: barton1979_hybrid_zones, §2. -/
theorem finiteMigEffRate_tendsto_geneFlowFactor {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun m ↦ finiteMigEffRate m s r / m) (𝓝[>] 0)
      (𝓝 (BartonTensionZone.geneFlowFactor s r)) := by
  have hEq : (fun m : ℝ ↦ finiteMigEffRate m s r / m) =ᶠ[𝓝[>] 0]
      (fun m : ℝ ↦ r / (s + r * (1 - m / s))) := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    have hmne : m ≠ 0 := ne_of_gt (mem_Ioi.mp hm)
    unfold finiteMigEffRate
    field_simp [hmne]
  rw [tendsto_congr' hEq]
  have hden : ContinuousAt (fun m : ℝ ↦ s + r * (1 - m / s)) 0 := by fun_prop
  have hlim : Tendsto (fun m : ℝ ↦ r / (s + r * (1 - m / s))) (𝓝 0)
      (𝓝 (r / (s + r * (1 - 0 / s)))) :=
    tendsto_const_nhds.div hden.tendsto (by simp only [zero_div, sub_zero, mul_one]; positivity)
  have hval : r / (s + r * (1 - 0 / s)) = BartonTensionZone.geneFlowFactor s r := by
    unfold BartonTensionZone.geneFlowFactor
    simp
  rw [hval] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Source: barton1979_hybrid_zones, §2. -/
def discTwoLocusStepP (s m p : ℝ) : ℝ :=
  (1 - s) * (p + m)

/-- Source: barton1979_hybrid_zones, §2. -/
def discTwoLocusStepY (s r m uC uR p y : ℝ) : ℝ :=
  (1 - r) * ((1 - s) * (y + m * uC)) + r * ((1 - s) * (p + m)) * uR

/-- Source: barton1979_hybrid_zones, §2. -/
def discTwoLocusNeutralFlux (s r m uC uR p y : ℝ) : ℝ :=
  r * ((1 - s) * (y + m * uC) - (1 - s) * (p + m) * uR)

/-- Source: barton1979_hybrid_zones, §2. -/
theorem discTwoLocus_fixed_point_discreteGeneFlowFactor {s r m uC uR p y : ℝ}
    (hs : s ≠ 0) (hden : s + r - s * r ≠ 0)
    (hp : discTwoLocusStepP s m p = p)
    (hy : discTwoLocusStepY s r m uC uR p y = y) :
    p = (1 - s) * m / s ∧
    y = ((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / (s + r - s * r) ∧
    discTwoLocusNeutralFlux s r m uC uR p y =
      m * BartonTensionZone.discreteGeneFlowFactor s r * (uC - uR) := by
  unfold discTwoLocusStepP at hp
  unfold discTwoLocusStepY at hy
  have hpEq : p = (1 - s) * m / s := eq_div_of_mul_eq hs (by linarith)
  have hyEq : y = ((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) /
      (s + r - s * r) := by
    apply eq_div_of_mul_eq hden
    have hmul : (1 - s) * (p + m) = p := hp
    rw [hmul, hpEq] at hy
    linarith
  refine ⟨hpEq, hyEq, ?_⟩
  unfold discTwoLocusNeutralFlux BartonTensionZone.discreteGeneFlowFactor
  rw [hpEq, hyEq]
  set d : ℝ := s + r - s * r
  have hd : d ≠ 0 := hden
  have hmul : (r * ((1 - s) * (((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / d +
      m * uC) - (1 - s) * ((1 - s) * m / s + m) * uR)) * (s * d) =
      (m * ((1 - s) * r / d) * (uC - uR)) * (s * d) := by
    field_simp [hs, hd]
    dsimp only [d]
    ring
  exact mul_right_cancel₀ (mul_ne_zero hs hd) hmul

/-- Source: barton1979_hybrid_zones, §2. -/
theorem discTwoLocus_fixed_point_exists {s r m uC uR : ℝ}
    (hs : s ≠ 0) (hden : s + r - s * r ≠ 0) :
    let p := (1 - s) * m / s
    let y := ((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / (s + r - s * r)
    discTwoLocusStepP s m p = p ∧
    discTwoLocusStepY s r m uC uR p y = y ∧
    discTwoLocusNeutralFlux s r m uC uR p y =
      m * BartonTensionZone.discreteGeneFlowFactor s r * (uC - uR) := by
  dsimp only
  have hp : discTwoLocusStepP s m ((1 - s) * m / s) = (1 - s) * m / s := by
    unfold discTwoLocusStepP
    field_simp [hs]
    ring
  have hy : discTwoLocusStepY s r m uC uR ((1 - s) * m / s)
      (((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / (s + r - s * r)) =
      ((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / (s + r - s * r) := by
    unfold discTwoLocusStepY
    set d : ℝ := s + r - s * r
    have hd : d ≠ 0 := hden
    have hmul : ((1 - r) * ((1 - s) *
        (((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / d + m * uC)) +
        r * ((1 - s) * ((1 - s) * m / s + m)) * uR) * (s * d) =
        (((1 - r) * (1 - s) * m * uC + r * ((1 - s) * m / s) * uR) / d) * (s * d) := by
      field_simp [hs, hd]
      dsimp only [d]
      ring
    exact mul_right_cancel₀ (mul_ne_zero hs hd) hmul
  exact ⟨hp, hy, (discTwoLocus_fixed_point_discreteGeneFlowFactor hs hden hp hy).2.2⟩

end TwoDemeCoupledBarrier

section SpatialCoupledBarrier

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def bartonDecayRate (s r σ : ℝ) : ℝ :=
  Real.sqrt (2 * (s + r) / σ ^ 2)

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def bartonCoupledD (s r σ gInf x : ℝ) : ℝ :=
  (σ ^ 2 * bartonDecayRate s r σ / (2 * r)) * gInf *
    Real.exp (-bartonDecayRate s r σ * |x|)

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def bartonCoupledU (s r σ u₀ gInf x : ℝ) : ℝ :=
  let κ := bartonDecayRate s r σ
  if 0 ≤ x then u₀ + gInf * (x + (s / (r * κ)) * (1 - Real.exp (-κ * x)))
  else u₀ + gInf * (x - (s / (r * κ)) * (1 - Real.exp (κ * x)))

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def bartonCoupledSlope (s r σ gInf x : ℝ) : ℝ :=
  gInf * (1 + (s / r) * Real.exp (-bartonDecayRate s r σ * |x|))

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def bartonCoupledBarrier (s r σ : ℝ) : ℝ :=
  2 * s / (r * bartonDecayRate s r σ)

private lemma bartonDecayRate_pos {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ) :
    0 < bartonDecayRate s r σ :=
  Real.sqrt_pos.mpr (by positivity)

private lemma bartonDecayRate_sq {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ) :
    bartonDecayRate s r σ ^ 2 = 2 * (s + r) / σ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma hasDerivAt_bartonCoupledU_right (s r σ u₀ gInf x : ℝ)
    (hκ : bartonDecayRate s r σ ≠ 0) :
    let κ := bartonDecayRate s r σ
    HasDerivAt (fun y ↦ u₀ + gInf * (y + (s / (r * κ)) * (1 - Real.exp (-κ * y))))
      (gInf * (1 + (s / r) * Real.exp (-κ * x))) x := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hexp : HasDerivAt (fun y ↦ Real.exp (-κ * y)) (-κ * Real.exp (-κ * x)) x := by
    have h := ((hasDerivAt_id x).const_mul (-κ)).exp
    simp only [id_eq, mul_one] at h
    simpa only [mul_comm] using h
  have h1 := ((hasDerivAt_id x).add ((hexp.const_sub 1).const_mul (s / (r * κ)))).const_mul gInf
  refine (h1.const_add u₀).congr_deriv ?_
  field_simp [hκ]

private lemma hasDerivAt_bartonCoupledU_left (s r σ u₀ gInf x : ℝ)
    (hκ : bartonDecayRate s r σ ≠ 0) :
    let κ := bartonDecayRate s r σ
    HasDerivAt (fun y ↦ u₀ + gInf * (y - (s / (r * κ)) * (1 - Real.exp (κ * y))))
      (gInf * (1 + (s / r) * Real.exp (κ * x))) x := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hexp : HasDerivAt (fun y ↦ Real.exp (κ * y)) (κ * Real.exp (κ * x)) x := by
    have h := ((hasDerivAt_id x).const_mul κ).exp
    simp only [id_eq, mul_one] at h
    simpa only [mul_comm] using h
  have h1 := ((hasDerivAt_id x).sub ((hexp.const_sub 1).const_mul (s / (r * κ)))).const_mul gInf
  refine (h1.const_add u₀).congr_deriv ?_
  field_simp [hκ]
  ring

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem hasDerivAt_bartonCoupledU {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf x : ℝ) :
    HasDerivAt (bartonCoupledU s r σ u₀ gInf) (bartonCoupledSlope s r σ gInf x) x := by
  set κ := bartonDecayRate s r σ
  have hκ : κ ≠ 0 := (bartonDecayRate_pos hs hr hσ).ne'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEv : bartonCoupledU s r σ u₀ gInf =ᶠ[𝓝 x]
        fun y ↦ u₀ + gInf * (y - (s / (r * κ)) * (1 - Real.exp (κ * y))) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      unfold bartonCoupledU
      simp only [not_le.mpr hy, ↓reduceIte, κ]
    have hd := (hasDerivAt_bartonCoupledU_left s r σ u₀ gInf x hκ).congr_of_eventuallyEq hEv
    refine hd.congr_deriv ?_
    unfold bartonCoupledSlope
    rw [abs_of_neg hx, show -bartonDecayRate s r σ * -x = bartonDecayRate s r σ * x by ring]
  · have hRight : HasDerivWithinAt (bartonCoupledU s r σ u₀ gInf)
        (bartonCoupledSlope s r σ gInf 0) (Ici 0) 0 := by
      have hd := (hasDerivAt_bartonCoupledU_right s r σ u₀ gInf 0 hκ).hasDerivWithinAt
        (s := Ici 0)
      have hcongr : EqOn (bartonCoupledU s r σ u₀ gInf)
          (fun y ↦ u₀ + gInf * (y + (s / (r * κ)) * (1 - Real.exp (-κ * y)))) (Ici 0) := by
        intro y hy
        unfold bartonCoupledU
        simp only [mem_Ici.mp hy, ↓reduceIte, κ]
      refine (hd.congr hcongr (hcongr (mem_Ici.mpr le_rfl))).congr_deriv ?_
      unfold bartonCoupledSlope
      simp
    have hLeft : HasDerivWithinAt (bartonCoupledU s r σ u₀ gInf)
        (bartonCoupledSlope s r σ gInf 0) (Iic 0) 0 := by
      have hd := (hasDerivAt_bartonCoupledU_left s r σ u₀ gInf 0 hκ).hasDerivWithinAt
        (s := Iic 0)
      have hcongr : EqOn (bartonCoupledU s r σ u₀ gInf)
          (fun y ↦ u₀ + gInf * (y - (s / (r * κ)) * (1 - Real.exp (κ * y)))) (Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · unfold bartonCoupledU
          simp
        · unfold bartonCoupledU
          simp only [not_le.mpr hlt, ↓reduceIte, κ]
      refine (hd.congr hcongr (hcongr (mem_Iic.mpr le_rfl))).congr_deriv ?_
      unfold bartonCoupledSlope
      simp
    have hUnion := hLeft.union hRight
    rw [Iic_union_Ici] at hUnion
    exact hUnion.hasDerivAt Filter.univ_mem
  · have hEv : bartonCoupledU s r σ u₀ gInf =ᶠ[𝓝 x]
        fun y ↦ u₀ + gInf * (y + (s / (r * κ)) * (1 - Real.exp (-κ * y))) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold bartonCoupledU
      simp only [le_of_lt hy, ↓reduceIte, κ]
    have hd := (hasDerivAt_bartonCoupledU_right s r σ u₀ gInf x hκ).congr_of_eventuallyEq hEv
    refine hd.congr_deriv ?_
    unfold bartonCoupledSlope
    rw [abs_of_pos hx]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem deriv_bartonCoupledU {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf x : ℝ) :
    deriv (bartonCoupledU s r σ u₀ gInf) x = bartonCoupledSlope s r σ gInf x :=
  (hasDerivAt_bartonCoupledU hs hr hσ u₀ gInf x).deriv

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupled_ode_pos {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf : ℝ) {x : ℝ} (hx : 0 < x) :
    let u := bartonCoupledU s r σ u₀ gInf
    let D := bartonCoupledD s r σ gInf
    (σ ^ 2 / 2) * deriv (deriv u) x + s * D x = 0 ∧
    (σ ^ 2 / 2) * deriv (deriv D) x - (s + r) * D x = 0 := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hκsq : κ ^ 2 = 2 * (s + r) / σ ^ 2 := bartonDecayRate_sq hs hr hσ
  have hderivU : deriv (bartonCoupledU s r σ u₀ gInf) = bartonCoupledSlope s r σ gInf :=
    funext (deriv_bartonCoupledU hs hr hσ u₀ gInf)
  have hEvU' : bartonCoupledSlope s r σ gInf =ᶠ[𝓝 x]
      fun y ↦ gInf * (1 + (s / r) * Real.exp (-κ * y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold bartonCoupledSlope
    rw [abs_of_pos hy]
  have hexp : ∀ z, HasDerivAt (fun y ↦ Real.exp (-κ * y)) (-κ * Real.exp (-κ * z)) z := by
    intro z
    have h := ((hasDerivAt_id z).const_mul (-κ)).exp
    simp only [id_eq, mul_one] at h
    simpa only [mul_comm] using h
  have hdU'' : HasDerivAt (bartonCoupledSlope s r σ gInf)
      (gInf * ((s / r) * (-κ * Real.exp (-κ * x)))) x := by
    have h := (((hexp x).const_mul (s / r)).const_add 1).const_mul gInf
    exact h.congr_of_eventuallyEq hEvU'
  have hEvD : bartonCoupledD s r σ gInf =ᶠ[𝓝 x]
      fun y ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (-κ * y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold bartonCoupledD
    rw [abs_of_pos hy]
  have hdD_all : ∀ y > 0, HasDerivAt (bartonCoupledD s r σ gInf)
      ((σ ^ 2 * κ / (2 * r)) * gInf * (-κ * Real.exp (-κ * y))) y := by
    intro y hy
    have hEvy : bartonCoupledD s r σ gInf =ᶠ[𝓝 y]
        fun z ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (-κ * z) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      unfold bartonCoupledD
      rw [abs_of_pos hz]
    exact ((hexp y).const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)).congr_of_eventuallyEq hEvy
  have hEvD' : deriv (bartonCoupledD s r σ gInf) =ᶠ[𝓝 x]
      fun y ↦ (σ ^ 2 * κ / (2 * r)) * gInf * (-κ * Real.exp (-κ * y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hdD_all y hy).deriv
  have hdD'' : HasDerivAt (deriv (bartonCoupledD s r σ gInf))
      ((σ ^ 2 * κ / (2 * r)) * gInf * (-κ * (-κ * Real.exp (-κ * x)))) x := by
    have h := ((hexp x).const_mul (-κ)).const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)
    exact h.congr_of_eventuallyEq hEvD'
  constructor
  · rw [hderivU, hdU''.deriv]
    unfold bartonCoupledD
    rw [abs_of_pos hx]
    dsimp only [κ]
    field_simp [hr.ne']
    ring
  · rw [hdD''.deriv]
    unfold bartonCoupledD
    rw [abs_of_pos hx]
    have hσne : σ ≠ 0 := hσ.ne'
    have hcoeff : (σ ^ 2 / 2) * (-κ * -κ) = s + r := by
      have : -κ * -κ = κ ^ 2 := by ring
      rw [this, hκsq]
      field_simp [hσne]
    calc
      σ ^ 2 / 2 * (σ ^ 2 * κ / (2 * r) * gInf * (-κ * (-κ * Real.exp (-κ * x)))) -
          (s + r) * (σ ^ 2 * κ / (2 * r) * gInf * Real.exp (-κ * x))
          = (σ ^ 2 * κ / (2 * r) * gInf * Real.exp (-κ * x)) *
              ((σ ^ 2 / 2) * (-κ * -κ) - (s + r)) := by ring
      _ = 0 := by rw [hcoeff, sub_self, mul_zero]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupled_ode_neg {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf : ℝ) {x : ℝ} (hx : x < 0) :
    let u := bartonCoupledU s r σ u₀ gInf
    let D := bartonCoupledD s r σ gInf
    (σ ^ 2 / 2) * deriv (deriv u) x - s * D x = 0 ∧
    (σ ^ 2 / 2) * deriv (deriv D) x - (s + r) * D x = 0 := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hκsq : κ ^ 2 = 2 * (s + r) / σ ^ 2 := bartonDecayRate_sq hs hr hσ
  have hderivU : deriv (bartonCoupledU s r σ u₀ gInf) = bartonCoupledSlope s r σ gInf :=
    funext (deriv_bartonCoupledU hs hr hσ u₀ gInf)
  have hEvU' : bartonCoupledSlope s r σ gInf =ᶠ[𝓝 x]
      fun y ↦ gInf * (1 + (s / r) * Real.exp (κ * y)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    unfold bartonCoupledSlope
    rw [abs_of_neg hy, show -bartonDecayRate s r σ * -y = κ * y by dsimp only [κ]; ring]
  have hexp : ∀ z, HasDerivAt (fun y ↦ Real.exp (κ * y)) (κ * Real.exp (κ * z)) z := by
    intro z
    have h := ((hasDerivAt_id z).const_mul κ).exp
    simp only [id_eq, mul_one] at h
    simpa only [mul_comm] using h
  have hdU'' : HasDerivAt (bartonCoupledSlope s r σ gInf)
      (gInf * ((s / r) * (κ * Real.exp (κ * x)))) x := by
    have h := (((hexp x).const_mul (s / r)).const_add 1).const_mul gInf
    exact h.congr_of_eventuallyEq hEvU'
  have hdD_all : ∀ y < 0, HasDerivAt (bartonCoupledD s r σ gInf)
      ((σ ^ 2 * κ / (2 * r)) * gInf * (κ * Real.exp (κ * y))) y := by
    intro y hy
    have hEvy : bartonCoupledD s r σ gInf =ᶠ[𝓝 y]
        fun z ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (κ * z) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      unfold bartonCoupledD
      rw [abs_of_neg hz, show -bartonDecayRate s r σ * -z = κ * z by dsimp only [κ]; ring]
    exact ((hexp y).const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)).congr_of_eventuallyEq hEvy
  have hEvD' : deriv (bartonCoupledD s r σ gInf) =ᶠ[𝓝 x]
      fun y ↦ (σ ^ 2 * κ / (2 * r)) * gInf * (κ * Real.exp (κ * y)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (hdD_all y hy).deriv
  have hdD'' : HasDerivAt (deriv (bartonCoupledD s r σ gInf))
      ((σ ^ 2 * κ / (2 * r)) * gInf * (κ * (κ * Real.exp (κ * x)))) x := by
    have h := ((hexp x).const_mul κ).const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)
    exact h.congr_of_eventuallyEq hEvD'
  constructor
  · rw [hderivU, hdU''.deriv]
    unfold bartonCoupledD
    rw [abs_of_neg hx, show -κ * -x = κ * x by ring]
    field_simp [hr.ne']
    ring
  · rw [hdD''.deriv]
    unfold bartonCoupledD
    rw [abs_of_neg hx, show -κ * -x = κ * x by ring]
    have hσne : σ ≠ 0 := hσ.ne'
    have hcoeff : (σ ^ 2 / 2) * (κ * κ) = s + r := by
      have : κ * κ = κ ^ 2 := by ring
      rw [this, hκsq]
      field_simp [hσne]
    calc
      σ ^ 2 / 2 * (σ ^ 2 * κ / (2 * r) * gInf * (κ * (κ * Real.exp (κ * x)))) -
          (s + r) * (σ ^ 2 * κ / (2 * r) * gInf * Real.exp (κ * x))
          = (σ ^ 2 * κ / (2 * r) * gInf * Real.exp (κ * x)) *
              ((σ ^ 2 / 2) * (κ * κ) - (s + r)) := by ring
      _ = 0 := by rw [hcoeff, sub_self, mul_zero]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupled_matching_zero {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf : ℝ) :
    let u := bartonCoupledU s r σ u₀ gInf
    let D := bartonCoupledD s r σ gInf
    let κ := bartonDecayRate s r σ
    let dRight := -κ * D 0
    let dLeft := κ * D 0
    deriv u 0 = gInf * (BartonTensionZone.geneFlowFactor s r)⁻¹ ∧
    HasDerivWithinAt D dRight (Ici 0) 0 ∧
    HasDerivWithinAt D dLeft (Iic 0) 0 ∧
    (σ ^ 2 / 2) * (dRight - dLeft) + σ ^ 2 * deriv u 0 = 0 := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hκsq : κ ^ 2 = 2 * (s + r) / σ ^ 2 := bartonDecayRate_sq hs hr hσ
  have hdu0 : deriv (bartonCoupledU s r σ u₀ gInf) 0 =
      gInf * (BartonTensionZone.geneFlowFactor s r)⁻¹ := by
    rw [deriv_bartonCoupledU hs hr hσ]
    unfold bartonCoupledSlope BartonTensionZone.geneFlowFactor
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
    field_simp [hr.ne']
    ring
  have hRight : HasDerivWithinAt (bartonCoupledD s r σ gInf)
      (-κ * bartonCoupledD s r σ gInf 0) (Ici 0) 0 := by
    have hexp : HasDerivAt (fun y ↦ Real.exp (-κ * y)) (-κ * Real.exp (-κ * 0)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-κ)).exp
      simp only [id_eq, mul_one] at h
      simpa only [mul_comm] using h
    have hd := (hexp.const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)).hasDerivWithinAt (s := Ici 0)
    have hcongr : EqOn (bartonCoupledD s r σ gInf)
        (fun y ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (-κ * y)) (Ici 0) := by
      intro y hy
      unfold bartonCoupledD
      rw [abs_of_nonneg (mem_Ici.mp hy)]
    refine (hd.congr hcongr (hcongr (mem_Ici.mpr le_rfl))).congr_deriv ?_
    unfold bartonCoupledD
    simp
    ring
  have hLeft : HasDerivWithinAt (bartonCoupledD s r σ gInf)
      (κ * bartonCoupledD s r σ gInf 0) (Iic 0) 0 := by
    have hexp : HasDerivAt (fun y ↦ Real.exp (κ * y)) (κ * Real.exp (κ * 0)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul κ).exp
      simp only [id_eq, mul_one] at h
      simpa only [mul_comm] using h
    have hd := (hexp.const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)).hasDerivWithinAt (s := Iic 0)
    have hcongr : EqOn (bartonCoupledD s r σ gInf)
        (fun y ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (κ * y)) (Iic 0) := by
      intro y hy
      unfold bartonCoupledD
      rw [abs_of_nonpos (mem_Iic.mp hy),
        show -bartonDecayRate s r σ * -y = κ * y by dsimp only [κ]; ring]
    refine (hd.congr hcongr (hcongr (mem_Iic.mpr le_rfl))).congr_deriv ?_
    unfold bartonCoupledD
    simp
    ring
  refine ⟨hdu0, hRight, hLeft, ?_⟩
  rw [hdu0]
  unfold bartonCoupledD BartonTensionZone.geneFlowFactor
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
  have hσne : σ ≠ 0 := hσ.ne'
  have hsr : s + r ≠ 0 := by positivity
  calc
    σ ^ 2 / 2 * (-κ * (σ ^ 2 * κ / (2 * r) * gInf) - κ * (σ ^ 2 * κ / (2 * r) * gInf)) +
        σ ^ 2 * (gInf * (r / (s + r))⁻¹)
        = σ ^ 2 * gInf * ((s + r) / r - (σ ^ 2 * κ ^ 2) / (2 * r)) := by
          field_simp [hr.ne', hsr]
          ring
    _ = 0 := by
          rw [hκsq]
          field_simp [hr.ne', hσne]
          ring

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupled_asymptotics {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ)
    (u₀ gInf : ℝ) :
    let u := bartonCoupledU s r σ u₀ gInf
    let D := bartonCoupledD s r σ gInf
    let halfJump := (s / (r * bartonDecayRate s r σ)) * gInf
    Tendsto (deriv u) atTop (𝓝 gInf) ∧
    Tendsto (deriv u) atBot (𝓝 gInf) ∧
    Tendsto D atTop (𝓝 0) ∧
    Tendsto D atBot (𝓝 0) ∧
    Tendsto (fun x ↦ u x - (u₀ + gInf * x)) atTop (𝓝 halfJump) ∧
    Tendsto (fun x ↦ u x - (u₀ + gInf * x)) atBot (𝓝 (-halfJump)) := by
  dsimp only
  set κ := bartonDecayRate s r σ
  have hκpos : 0 < κ := bartonDecayRate_pos hs hr hσ
  have hexpTop : Tendsto (fun x : ℝ ↦ Real.exp (-κ * |x|)) atTop (𝓝 0) := by
    have hEv : (fun x : ℝ ↦ Real.exp (-κ * |x|)) =ᶠ[atTop] fun x ↦ Real.exp (-κ * x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [abs_of_nonneg hx]
    rw [tendsto_congr' hEv]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκpos))
  have hexpBot : Tendsto (fun x : ℝ ↦ Real.exp (-κ * |x|)) atBot (𝓝 0) := by
    have hEv : (fun x : ℝ ↦ Real.exp (-κ * |x|)) =ᶠ[atBot] fun x ↦ Real.exp (κ * x) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      rw [abs_of_nonpos hx]
      ring_nf
    rw [tendsto_congr' hEv]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκpos)
  have hderivU : deriv (bartonCoupledU s r σ u₀ gInf) = bartonCoupledSlope s r σ gInf :=
    funext (deriv_bartonCoupledU hs hr hσ u₀ gInf)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hderivU]
    change Tendsto (fun x ↦ gInf * (1 + (s / r) * Real.exp (-κ * |x|))) atTop (𝓝 gInf)
    have h := ((hexpTop.const_mul (s / r)).const_add 1).const_mul gInf
    simpa only [mul_zero, add_zero, mul_one] using h
  · rw [hderivU]
    change Tendsto (fun x ↦ gInf * (1 + (s / r) * Real.exp (-κ * |x|))) atBot (𝓝 gInf)
    have h := ((hexpBot.const_mul (s / r)).const_add 1).const_mul gInf
    simpa only [mul_zero, add_zero, mul_one] using h
  · change Tendsto (fun x ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (-κ * |x|)) atTop (𝓝 0)
    have h := hexpTop.const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)
    simpa only [mul_zero] using h
  · change Tendsto (fun x ↦ (σ ^ 2 * κ / (2 * r)) * gInf * Real.exp (-κ * |x|)) atBot (𝓝 0)
    have h := hexpBot.const_mul ((σ ^ 2 * κ / (2 * r)) * gInf)
    simpa only [mul_zero] using h
  · have hEv : (fun x ↦ bartonCoupledU s r σ u₀ gInf x - (u₀ + gInf * x)) =ᶠ[atTop]
        fun x ↦ gInf * ((s / (r * κ)) * (1 - Real.exp (-κ * |x|))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      unfold bartonCoupledU
      simp only [hx, ↓reduceIte, abs_of_nonneg hx]
      ring
    rw [tendsto_congr' hEv]
    have h := ((hexpTop.const_sub 1).const_mul (s / (r * κ))).const_mul gInf
    simpa [sub_zero, mul_one, mul_comm] using h
  · have hEv : (fun x ↦ bartonCoupledU s r σ u₀ gInf x - (u₀ + gInf * x)) =ᶠ[atBot]
        fun x ↦ -(gInf * ((s / (r * κ)) * (1 - Real.exp (-κ * |x|)))) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      unfold bartonCoupledU
      simp only [not_le.mpr hx, ↓reduceIte, abs_of_nonpos hx.le]
      have harg : -κ * -x = κ * x := by ring
      rw [harg]
      ring
    rw [tendsto_congr' hEv]
    have h := (((hexpBot.const_sub 1).const_mul (s / (r * κ))).const_mul gInf).neg
    simpa [sub_zero, mul_one, mul_comm] using h

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupledBarrier_eq_barrierStrength {s r σ gInf : ℝ} (hg : gInf ≠ 0) :
    BartonTensionZone.barrierStrength (2 * ((s / (r * bartonDecayRate s r σ)) * gInf)) gInf =
      bartonCoupledBarrier s r σ := by
  unfold BartonTensionZone.barrierStrength bartonCoupledBarrier
  field_simp [hg]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupledBarrier_closedForm {s r σ : ℝ} (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ) :
    bartonCoupledBarrier s r σ = Real.sqrt 2 * σ * s / (r * Real.sqrt (s + r)) ∧
    bartonCoupledBarrier s r σ =
      Real.sqrt (2 * σ ^ 2 / s) * BartonTensionZone.couplingRatio s r *
        Real.sqrt (1 - BartonTensionZone.geneFlowFactor s r) := by
  have h1 : bartonCoupledBarrier s r σ = Real.sqrt 2 * σ * s / (r * Real.sqrt (s + r)) := by
    unfold bartonCoupledBarrier bartonDecayRate
    have hκeq : Real.sqrt (2 * (s + r) / σ ^ 2) = Real.sqrt 2 * Real.sqrt (s + r) / σ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    rw [hκeq]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsr : 0 < Real.sqrt (s + r) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hr.ne', hσ.ne', h2pos.ne', hsr.ne']
    nlinarith [hsq2]
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold BartonTensionZone.couplingRatio BartonTensionZone.geneFlowFactor
  have hsub : 1 - r / (s + r) = s / (s + r) := by
    field_simp [(show s + r ≠ 0 by positivity)]
    ring
  rw [hsub]
  have hw : Real.sqrt (2 * σ ^ 2 / s) = Real.sqrt 2 * σ / Real.sqrt s := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
  rw [hw, Real.sqrt_div hs.le]
  have hsrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsr : 0 < Real.sqrt (s + r) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hr.ne', hsrt.ne', hsr.ne']

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupledBarrier_tight_linkage_bounds {s r σ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hσ : 0 < σ) (hrs : r ≤ s) :
    let w := Real.sqrt (2 * σ ^ 2 / s)
    1 / Real.sqrt 2 ≤ bartonCoupledBarrier s r σ / (w * (s / r)) ∧
    bartonCoupledBarrier s r σ / (w * (s / r)) ≤ 1 ∧
    σ * Real.sqrt s / r ≤ bartonCoupledBarrier s r σ ∧
    bartonCoupledBarrier s r σ ≤ Real.sqrt 2 * σ * Real.sqrt s / r := by
  dsimp only
  set w := Real.sqrt (2 * σ ^ 2 / s)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hclosed := bartonCoupledBarrier_closedForm hs hr hσ
  have hratio : bartonCoupledBarrier s r σ / (w * (s / r)) = Real.sqrt (s / (s + r)) := by
    rw [hclosed.2]
    unfold BartonTensionZone.couplingRatio BartonTensionZone.geneFlowFactor
    have hsub : 1 - r / (s + r) = s / (s + r) := by
      field_simp [(show s + r ≠ 0 by positivity)]
      ring
    rw [hsub]
    have hwsr : w * (s / r) ≠ 0 := by positivity
    dsimp only [w] at hwsr ⊢
    field_simp [hwsr]
  have hlow : 1 / 2 ≤ s / (s + r) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hhigh : s / (s + r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h1 : 1 / Real.sqrt 2 ≤ Real.sqrt (s / (s + r)) := by
    have h := Real.sqrt_le_sqrt hlow
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h
  have h2 : Real.sqrt (s / (s + r)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hhigh
    rwa [Real.sqrt_one] at h
  have hw_eq : w * (s / r) = Real.sqrt 2 * σ * Real.sqrt s / r := by
    dsimp only [w]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    have hsrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    field_simp [hr.ne', hsrt.ne']
    nlinarith [hsq]
  refine ⟨by rwa [hratio], by rwa [hratio], ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w * (s / r) by positivity)
    rw [← hratio, div_mul_cancel₀ _ (by positivity)] at hmul
    rw [hw_eq] at hmul
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsimp : 1 / Real.sqrt 2 * (Real.sqrt 2 * σ * Real.sqrt s / r) = σ * Real.sqrt s / r := by
      field_simp [h2pos.ne', hr.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ w * (s / r) by positivity)
    rw [← hratio, div_mul_cancel₀ _ (by positivity), one_mul, hw_eq] at hmul
    exact hmul

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupledBarrier_tight_linkage_tendsto {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Tendsto (fun r ↦ bartonCoupledBarrier s r σ / (Real.sqrt (2 * σ ^ 2 / s) * (s / r)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r ↦ bartonCoupledBarrier s r σ / (σ * Real.sqrt s / r))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have hEq1 :
      (fun r ↦ bartonCoupledBarrier s r σ / (Real.sqrt (2 * σ ^ 2 / s) * (s / r))) =ᶠ[𝓝[>] 0]
      (fun r ↦ Real.sqrt (s / (s + r))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hclosed := bartonCoupledBarrier_closedForm hs hrpos hσ
    rw [hclosed.2]
    unfold BartonTensionZone.couplingRatio BartonTensionZone.geneFlowFactor
    have hsub : 1 - r / (s + r) = s / (s + r) := by
      field_simp [(show s + r ≠ 0 by positivity)]
      ring
    rw [hsub]
    have hwpos : 0 < Real.sqrt (2 * σ ^ 2 / s) := Real.sqrt_pos.mpr (by positivity)
    have hne : Real.sqrt (2 * σ ^ 2 / s) * (s / r) ≠ 0 := by positivity
    field_simp [hne]
  have hLim1 : Tendsto (fun r : ℝ ↦ Real.sqrt (s / (s + r))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (s / (s + r))) 0 := by
      apply ContinuousAt.sqrt
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
    have hval : Real.sqrt (s / (s + 0)) = 1 := by
      rw [add_zero, div_self hs.ne', Real.sqrt_one]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hT1 : Tendsto (fun r ↦ bartonCoupledBarrier s r σ / (Real.sqrt (2 * σ ^ 2 / s) * (s / r)))
      (𝓝[>] 0) (𝓝 1) := hLim1.congr' hEq1.symm
  refine ⟨hT1, ?_⟩
  have hEq2 : (fun r ↦ bartonCoupledBarrier s r σ / (σ * Real.sqrt s / r)) =ᶠ[𝓝[>] 0]
      (fun r ↦ Real.sqrt 2 * Real.sqrt (s / (s + r))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hclosed := (bartonCoupledBarrier_closedForm hs hrpos hσ).1
    rw [hclosed, Real.sqrt_div hs.le]
    have hsrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsr : 0 < Real.sqrt (s + r) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    field_simp [hrpos.ne', hσ.ne', hsrt.ne', hsr.ne']
    nlinarith [hsq]
  simpa using (hLim1.const_mul (Real.sqrt 2)).congr' hEq2.symm

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem bartonCoupledBarrier_unlinked_tendsto {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Tendsto (fun r ↦ bartonCoupledBarrier s r σ) atTop (𝓝 0) := by
  have hBound : ∀ᶠ r in atTop,
      0 ≤ bartonCoupledBarrier s r σ ∧
      bartonCoupledBarrier s r σ ≤ Real.sqrt 2 * σ * Real.sqrt s / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hclosed := (bartonCoupledBarrier_closedForm hs hr hσ).1
    rw [hclosed]
    have hsr : Real.sqrt s ≤ Real.sqrt (s + r) := Real.sqrt_le_sqrt (by linarith)
    have hsrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsrp : 0 < Real.sqrt (s + r) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hr]
    have h1 : Real.sqrt 2 * σ * s * r = Real.sqrt 2 * σ * Real.sqrt s * r * Real.sqrt s := by
      calc
        Real.sqrt 2 * σ * s * r = Real.sqrt 2 * σ * (Real.sqrt s * Real.sqrt s) * r := by rw [hsq]
        _ = Real.sqrt 2 * σ * Real.sqrt s * r * Real.sqrt s := by ring
    have h2 : Real.sqrt 2 * σ * Real.sqrt s * (r * Real.sqrt (s + r)) =
        Real.sqrt 2 * σ * Real.sqrt s * r * Real.sqrt (s + r) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hsr (by positivity)
  have hZero : Tendsto (fun r : ℝ ↦ Real.sqrt 2 * σ * Real.sqrt s / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
    (hBound.mono fun _ h ↦ h.1) (hBound.mono fun _ h ↦ h.2)

end SpatialCoupledBarrier

section FiniteRecombinationDMI

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem dmiFit_sub_one_eq_dmiFitnessVec (sA sB γ : ℝ) :
    DobzhanskyMuller.dmiFit sA sB γ DobzhanskyMuller.ab - 1 =
      DobzhanskyMuller.dmiFitnessVec sA sB γ 0 ∧
    DobzhanskyMuller.dmiFit sA sB γ DobzhanskyMuller.Ab - 1 =
      DobzhanskyMuller.dmiFitnessVec sA sB γ 1 ∧
    DobzhanskyMuller.dmiFit sA sB γ DobzhanskyMuller.aB - 1 =
      DobzhanskyMuller.dmiFitnessVec sA sB γ 2 ∧
    DobzhanskyMuller.dmiFit sA sB γ DobzhanskyMuller.AB - 1 =
      DobzhanskyMuller.dmiFitnessVec sA sB γ 3 := by
  simp only [DobzhanskyMuller.dmiFit, DobzhanskyMuller.dmiFitnessVec,
    DobzhanskyMuller.ab, DobzhanskyMuller.Ab, DobzhanskyMuller.aB, DobzhanskyMuller.AB,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Source: bank_burger_hermisson2012, sec. 3; burger2013_migration_selection, sec. 7. -/
def simplexEmbed (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![v 2, v 0, 1 - v 0 - v 1 - v 2, v 1]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem simplexEmbed_sum (v : Fin 3 → ℝ) : ∑ i : Fin 4, simplexEmbed v i = 1 := by
  simp only [Fin.sum_univ_four, simplexEmbed, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Source: bank_burger_hermisson2012, sec. 3; burger2013_migration_selection, sec. 7. -/
def dmiReducedRhs (α β γ r m : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![DobzhanskyMuller.dmiRhs α β γ r m (simplexEmbed v) DobzhanskyMuller.continentAb 1,
    DobzhanskyMuller.dmiRhs α β γ r m (simplexEmbed v) DobzhanskyMuller.continentAb 3,
    DobzhanskyMuller.dmiRhs α β γ r m (simplexEmbed v) DobzhanskyMuller.continentAb 0]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiReducedJac (α β γ r m : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := v 0
  let w := v 1
  let z := v 2
  let wbar := β + (α - β) * u + (α - γ) * w - β * z
  ![![α - wbar - u * (α - β) + r * (2 * u + w + z - 1) - m,
      -u * (α - γ) + r * (u + z),
      u * β + r * (u + w)],
    ![-w * (α - β) - r * (2 * u + w + z - 1),
      α + β - γ - wbar - w * (α - γ) - r * (u + z) - m,
      w * β - r * (u + w)],
    ![-z * (α - β) - r * (2 * u + w + z - 1),
      -z * (α - γ) - r * (u + z),
      -wbar + z * β - r * (u + w) - m]]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def matrixCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 3, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem matrixCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    matrixCLM M v = M.mulVec v := by
  ext i
  simp [matrixCLM, Matrix.mulVec, dotProduct]

private lemma dmiReducedRhs_eq_poly (α β γ r m : ℝ) (v : Fin 3 → ℝ) :
    dmiReducedRhs α β γ r m v 0 =
      v 0 * (α - (β + (α - β) * v 0 + (α - γ) * v 1 - β * v 2)) +
        r * (v 2 * v 1 - v 0 * (1 - v 0 - v 1 - v 2)) + m * (1 - v 0) ∧
    dmiReducedRhs α β γ r m v 1 =
      v 1 * (α + β - γ - (β + (α - β) * v 0 + (α - γ) * v 1 - β * v 2)) -
        r * (v 2 * v 1 - v 0 * (1 - v 0 - v 1 - v 2)) - m * v 1 ∧
    dmiReducedRhs α β γ r m v 2 =
      v 2 * -(β + (α - β) * v 0 + (α - γ) * v 1 - β * v 2) -
        r * (v 2 * v 1 - v 0 * (1 - v 0 - v 1 - v 2)) - m * v 2 := by
  simp only [dmiReducedRhs, DobzhanskyMuller.dmiRhs, DobzhanskyMuller.dmiFitnessVec,
    DobzhanskyMuller.dmiMeanFit, DobzhanskyMuller.dmiSign, DobzhanskyMuller.dmiLD,
    DobzhanskyMuller.continentAb, simplexEmbed, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem hasFDerivAt_dmiReducedRhs (α β γ r m : ℝ) (v : Fin 3 → ℝ) :
    HasFDerivAt (dmiReducedRhs α β γ r m) (matrixCLM (dmiReducedJac α β γ r m v)) v := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hp0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) p0 v := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) p1 v := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) p2 v := p2.hasFDerivAt
  have hwbar : HasFDerivAt
      (fun x : Fin 3 → ℝ ↦ β + (α - β) * x 0 + (α - γ) * x 1 - β * x 2)
      ((α - β) • p0 + (α - γ) • p1 - β • p2) v := by
    have h1 := ((hp0.const_mul (α - β)).const_add β).add (hp1.const_mul (α - γ))
    exact h1.sub (hp2.const_mul β)
  have hD : HasFDerivAt
      (fun x : Fin 3 → ℝ ↦ x 2 * x 1 - x 0 * (1 - x 0 - x 1 - x 2))
      ((2 * v 0 + v 1 + v 2 - 1) • p0 + (v 0 + v 2) • p1 + (v 0 + v 1) • p2) v := by
    have hsub : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 - x 0 - x 1 - x 2)
        (-p0 - p1 - p2) v := by
      have h1 := ((hasFDerivAt_const (1 : ℝ) v).sub hp0).sub hp1
      have h2 := h1.sub hp2
      convert h2 using 1
      ext h
      simp [p0, p1, p2]
    have hprod := (hp2.mul hp1).sub (hp0.mul hsub)
    convert hprod using 1
    ext h
    simp [p0, p1, p2]
    ring
  unfold matrixCLM
  rw [hasFDerivAt_pi]
  intro i
  match i with
  | 0 =>
    have hfn : (fun x : Fin 3 → ℝ ↦ dmiReducedRhs α β γ r m x 0) =
        fun x ↦ x 0 * (α - (β + (α - β) * x 0 + (α - γ) * x 1 - β * x 2)) +
          r * (x 2 * x 1 - x 0 * (1 - x 0 - x 1 - x 2)) + m * (1 - x 0) :=
      funext fun x ↦ (dmiReducedRhs_eq_poly α β γ r m x).1
    rw [hfn]
    have hdiff := ((hp0.mul ((hasFDerivAt_const α v).sub hwbar)).add (hD.const_mul r)).add
      (((hasFDerivAt_const (1 : ℝ) v).sub hp0).const_mul m)
    convert hdiff using 1
    ext h
    simp [dmiReducedJac, Fin.sum_univ_three, p0, p1, p2]
    ring
  | 1 =>
    have hfn : (fun x : Fin 3 → ℝ ↦ dmiReducedRhs α β γ r m x 1) =
        fun x ↦ x 1 * (α + β - γ - (β + (α - β) * x 0 + (α - γ) * x 1 - β * x 2)) -
          r * (x 2 * x 1 - x 0 * (1 - x 0 - x 1 - x 2)) - m * x 1 :=
      funext fun x ↦ (dmiReducedRhs_eq_poly α β γ r m x).2.1
    rw [hfn]
    have hdiff := ((hp1.mul ((hasFDerivAt_const (α + β - γ) v).sub hwbar)).sub
      (hD.const_mul r)).sub (hp1.const_mul m)
    convert hdiff using 1
    ext h
    simp [dmiReducedJac, Fin.sum_univ_three, p0, p1, p2]
    ring
  | 2 =>
    have hfn : (fun x : Fin 3 → ℝ ↦ dmiReducedRhs α β γ r m x 2) =
        fun x ↦ x 2 * -(β + (α - β) * x 0 + (α - γ) * x 1 - β * x 2) -
          r * (x 2 * x 1 - x 0 * (1 - x 0 - x 1 - x 2)) - m * x 2 :=
      funext fun x ↦ (dmiReducedRhs_eq_poly α β γ r m x).2.2
    rw [hfn]
    have hdiff := ((hp2.mul hwbar.neg).sub (hD.const_mul r)).sub (hp2.const_mul m)
    convert hdiff using 1
    ext h
    simp [dmiReducedJac, Fin.sum_univ_three, p0, p1, p2]
    ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiReducedJac_aB_charpoly (α β γ r m lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      dmiReducedJac α β γ r m ![0, 0, 0]) =
      (lam - (α - β - r - m)) * (lam - (α - γ - m)) * (lam - (-β - m)) := by
  have hM : lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - dmiReducedJac α β γ r m ![0, 0, 0] =
      (![![lam - (α - β - r - m), 0, 0],
        ![-r, lam - (α - γ - m), 0],
        ![-r, 0, lam - (-β - m)]] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    change lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
      dmiReducedJac α β γ r m ![0, 0, 0] i j = _
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 =>
      rw [Matrix.one_apply_eq]
      simp only [dmiReducedJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      rw [Matrix.one_apply_ne (by decide)]
      simp only [dmiReducedJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  rw [Matrix.det_fin_three, hM]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiReducedJac_continentAb_charpoly (α β γ r m lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      dmiReducedJac α β γ r m ![1, 0, 0]) =
      (lam - (β - α - r - m)) * (lam - (β - γ - m)) * (lam - (-α - m)) := by
  have hM : lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - dmiReducedJac α β γ r m ![1, 0, 0] =
      (![![lam - (β - α + r - m), -(γ - α + r), -(β + r)],
        ![r, lam - (β - γ - r - m), r],
        ![r, r, lam - (-α - r - m)]] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    change lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
      dmiReducedJac α β γ r m ![1, 0, 0] i j = _
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 =>
      rw [Matrix.one_apply_eq]
      simp only [dmiReducedJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      rw [Matrix.one_apply_ne (by decide)]
      simp only [dmiReducedJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  rw [Matrix.det_fin_three, hM]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmi_continentAb_isEquilibrium (α β γ r m : ℝ) :
    dmiReducedRhs α β γ r m ![1, 0, 0] = 0 := by
  ext i
  match i with
  | 0 =>
    rw [Pi.zero_apply, (dmiReducedRhs_eq_poly α β γ r m ![1, 0, 0]).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | 1 =>
    rw [Pi.zero_apply, (dmiReducedRhs_eq_poly α β γ r m ![1, 0, 0]).2.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | 2 =>
    rw [Pi.zero_apply, (dmiReducedRhs_eq_poly α β γ r m ![1, 0, 0]).2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmi_continentAb_eigenvalues_stability_iff {α β γ r m : ℝ}
    (hα : 0 ≤ α) (hβγ : β < γ) (hm : 0 < m) :
    (β - α - r - m < 0 ∧ β - γ - m < 0 ∧ -α - m < 0) ↔ β - α - r < m := by
  constructor
  · intro h; linarith [h.1]
  · intro h; exact ⟨by linarith, by linarith, by linarith⟩

/-- Source: bank_burger_hermisson2012, sec. 3; burger2013_migration_selection, sec. 7. -/
theorem dmi_polymorphic_equilibrium_ld_neg {α β γ r m : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hαγ : α < γ) (hr : 0 < r) (hm : 0 < m)
    (hx : DobzhanskyMuller.IsSimplex4 x) (hx2 : 0 < x 2)
    (heq : ∀ i : Fin 4, DobzhanskyMuller.dmiRhs α β γ r m x DobzhanskyMuller.continentAb i = 0) :
    DobzhanskyMuller.dmiLD x < 0 := by
  by_contra hge
  push Not at hge
  set wbar := DobzhanskyMuller.dmiMeanFit α β γ x
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  simp only [DobzhanskyMuller.dmiRhs, DobzhanskyMuller.dmiFitnessVec, DobzhanskyMuller.dmiSign,
    DobzhanskyMuller.continentAb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3
  rcases eq_or_lt_of_le hge with hD0 | hDpos
  · have hDzero : DobzhanskyMuller.dmiLD x = 0 := hD0.symm
    rw [hDzero] at h0 h1 h2 h3
    have hx1_pos : 0 < x 1 := by
      rcases eq_or_lt_of_le (hx.1 1) with hzero | hpos
      · rw [← hzero] at h1
        linarith
      · exact hpos
    have hprod : x 0 * x 3 = x 1 * x 2 := by
      unfold DobzhanskyMuller.dmiLD at hDzero
      linarith
    have hx3_pos : 0 < x 3 := by
      rcases eq_or_lt_of_le (hx.1 3) with hzero | hpos
      · rw [← hzero, mul_zero] at hprod
        nlinarith [mul_pos hx1_pos hx2]
      · exact hpos
    have hw2 : wbar + m = β := by
      have : x 2 * (β - wbar - m) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hx2.ne'
      linarith
    have hw3 : wbar + m = α + β - γ := by
      have : x 3 * (α + β - γ - wbar - m) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hx3_pos.ne'
      linarith
    linarith
  · have hx0_mul : x 0 * (-wbar - m) = r * DobzhanskyMuller.dmiLD x := by linarith
    have hrD : 0 < r * DobzhanskyMuller.dmiLD x := mul_pos hr hDpos
    have hw_neg : wbar + m < 0 := by
      by_contra hnn
      push Not at hnn
      have hle : x 0 * (-wbar - m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hx.1 0) (by linarith)
      linarith
    have hx2_mul : x 2 * (β - wbar - m) = -(r * DobzhanskyMuller.dmiLD x) := by linarith
    have hpos2 : 0 < x 2 * (β - wbar - m) := mul_pos hx2 (by linarith)
    linarith

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiPolyMig (β r W : ℝ) : ℝ :=
  W * (β - W) * (r + W) / (r * β)

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiPolyEq (β γ r W : ℝ) : Fin 4 → ℝ :=
  let B := β - W
  let C := W + γ - β
  let den := r * β * γ
  ![(r - B) * B * C / den,
    B * (r * B + β * γ - B ^ 2) / den,
    (r - B) * W * C / den,
    (r - B) * W * B / den]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiPolyReducedEq (β γ r W : ℝ) : Fin 3 → ℝ :=
  ![dmiPolyEq β γ r W 1, dmiPolyEq β γ r W 3, dmiPolyEq β γ r W 0]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiPolyEq_simplex_interior {β γ r W : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hr : 0 < r)
    (hW0 : 0 < W) (hWr : β - r < W) (hWβ : W < β) :
    DobzhanskyMuller.IsSimplex4 (dmiPolyEq β γ r W) ∧
    (∀ i : Fin 4, 0 < dmiPolyEq β γ r W i) ∧
    DobzhanskyMuller.dmiLD (dmiPolyEq β γ r W) =
      -(r - (β - W)) * W * (β - W) * (W + γ - β) / (r ^ 2 * β * γ) ∧
    DobzhanskyMuller.dmiLD (dmiPolyEq β γ r W) < 0 := by
  have hγ : 0 < γ := lt_trans hβ hβγ
  have hB : 0 < β - W := sub_pos.mpr hWβ
  have hC : 0 < W + γ - β := by linarith
  have hrB : 0 < r - (β - W) := by linarith
  have hden : 0 < r * β * γ := by positivity
  have hx1_num : 0 < (β - W) * (r * (β - W) + β * γ - (β - W) ^ 2) := by
    have hmid : 0 < β * γ - (β - W) ^ 2 := by nlinarith
    have h1 : 0 < r * (β - W) := mul_pos hr hB
    exact mul_pos hB (by linarith)
  have hpos : ∀ i : Fin 4, 0 < dmiPolyEq β γ r W i := by
    intro i
    fin_cases i
    · change 0 < (r - (β - W)) * (β - W) * (W + γ - β) / (r * β * γ); positivity
    · change 0 < (β - W) * (r * (β - W) + β * γ - (β - W) ^ 2) / (r * β * γ)
      exact div_pos hx1_num hden
    · change 0 < (r - (β - W)) * W * (W + γ - β) / (r * β * γ); positivity
    · change 0 < (r - (β - W)) * W * (β - W) / (r * β * γ); positivity
  have hsum : ∑ i : Fin 4, dmiPolyEq β γ r W i = 1 := by
    simp only [Fin.sum_univ_four, dmiPolyEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hr.ne', hβ.ne', hγ.ne']
    ring
  have hLD : DobzhanskyMuller.dmiLD (dmiPolyEq β γ r W) =
      -(r - (β - W)) * W * (β - W) * (W + γ - β) / (r ^ 2 * β * γ) := by
    simp only [DobzhanskyMuller.dmiLD, dmiPolyEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hr.ne', hβ.ne', hγ.ne']
    ring
  have hLD_neg : DobzhanskyMuller.dmiLD (dmiPolyEq β γ r W) < 0 := by
    rw [hLD]
    have hnum : 0 < (r - (β - W)) * W * (β - W) * (W + γ - β) := by positivity
    have hd : 0 < r ^ 2 * β * γ := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hd
  exact ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos, hLD, hLD_neg⟩

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiPolyEq_isEquilibrium {β γ r W : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hr : r ≠ 0) :
    ∀ i : Fin 4,
      DobzhanskyMuller.dmiRhs 0 β γ r (dmiPolyMig β r W)
        (dmiPolyEq β γ r W) DobzhanskyMuller.continentAb i = 0 := by
  intro i
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [DobzhanskyMuller.dmiRhs, DobzhanskyMuller.dmiFitnessVec,
      DobzhanskyMuller.dmiMeanFit, DobzhanskyMuller.dmiSign, DobzhanskyMuller.dmiLD,
      DobzhanskyMuller.continentAb, dmiPolyEq, dmiPolyMig, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hβ, hγ, hr]
    ring

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiPolyEq_characterization {β γ r m : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hr : 0 < r) (hm : 0 < m)
    (hx : DobzhanskyMuller.IsSimplex4 x) (hx2 : 0 < x 2)
    (heq : ∀ i : Fin 4,
      DobzhanskyMuller.dmiRhs 0 β γ r m x DobzhanskyMuller.continentAb i = 0) :
    let W := DobzhanskyMuller.dmiMeanFit 0 β γ x + m
    0 < W ∧ β - r < W ∧ W < β ∧ m = dmiPolyMig β r W ∧ x = dmiPolyEq β γ r W := by
  dsimp only
  have hγ : 0 < γ := lt_trans hβ hβγ
  have hDneg : DobzhanskyMuller.dmiLD x < 0 :=
    dmi_polymorphic_equilibrium_ld_neg hβ hγ hr hm hx hx2 heq
  set W := DobzhanskyMuller.dmiMeanFit 0 β γ x + m
  set y := -r * DobzhanskyMuller.dmiLD x
  have hy_pos : 0 < y := by nlinarith
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  simp only [DobzhanskyMuller.dmiRhs, DobzhanskyMuller.dmiFitnessVec, DobzhanskyMuller.dmiSign,
    DobzhanskyMuller.continentAb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3
  have hx0W : x 0 * W = y := by dsimp only [W, y]; linarith
  have hx2B : x 2 * (β - W) = y := by dsimp only [W, y]; linarith
  have hx3C : x 3 * (W + γ - β) = y := by dsimp only [W, y]; linarith
  have hW_pos : 0 < W := by
    by_contra hle
    push Not at hle
    have : x 0 * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hx.1 0) hle
    linarith
  have hB_pos : 0 < β - W := by
    by_contra hle
    push Not at hle
    have : x 2 * (β - W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx2.le hle
    linarith
  have hC_pos : 0 < W + γ - β := by linarith
  have hx0_eq : x 0 = y / W := eq_div_of_mul_eq hW_pos.ne' hx0W
  have hx2_eq : x 2 = y / (β - W) := eq_div_of_mul_eq hB_pos.ne' hx2B
  have hx3_eq : x 3 = y / (W + γ - β) := eq_div_of_mul_eq hC_pos.ne' hx3C
  have hsum : x 0 + x 1 + x 2 + x 3 = 1 := by
    have hs := hx.2
    simp only [Fin.sum_univ_four] at hs
    exact hs
  have hx1_eq : x 1 = 1 - y / W - y / (β - W) - y / (W + γ - β) := by
    linarith [hx0_eq, hx2_eq, hx3_eq]
  have hD_rel : x 0 * x 3 - x 1 * x 2 = -y / r := by
    have : DobzhanskyMuller.dmiLD x = -y / r := by
      dsimp only [y]
      field_simp [hr.ne']
    simpa only [DobzhanskyMuller.dmiLD] using this
  rw [hx0_eq, hx1_eq, hx2_eq, hx3_eq] at hD_rel
  have hy_eq : y = (r - (β - W)) * W * (β - W) * (W + γ - β) / (r * β * γ) := by
    apply eq_div_of_mul_eq (by positivity : r * β * γ ≠ 0)
    have hmul : y * (r * β * γ) - (r - (β - W)) * W * (β - W) * (W + γ - β) = 0 := by
      have hclear : (y / W * (y / (W + γ - β)) -
          (1 - y / W - y / (β - W) - y / (W + γ - β)) * (y / (β - W)) + y / r) *
          (r * W * (β - W) * (W + γ - β)) = 0 := by
        rw [hD_rel]
        ring
      have hsimp : (y / W * (y / (W + γ - β)) -
          (1 - y / W - y / (β - W) - y / (W + γ - β)) * (y / (β - W)) + y / r) *
          (r * W * (β - W) * (W + γ - β)) =
          y * (y * (r * β * γ) - (r - (β - W)) * W * (β - W) * (W + γ - β)) / (β - W) := by
        field_simp [hr.ne', hW_pos.ne', hB_pos.ne', hC_pos.ne']
        ring
      rw [hsimp] at hclear
      have hnum : y * (y * (r * β * γ) - (r - (β - W)) * W * (β - W) * (W + γ - β)) = 0 := by
        exact (div_eq_zero_iff.mp hclear).resolve_right hB_pos.ne'
      exact (mul_eq_zero.mp hnum).resolve_left hy_pos.ne'
    linarith
  have hWr : β - r < W := by
    have hrB_pos : 0 < r - (β - W) := by
      by_contra hle
      push Not at hle
      have hprod : (r - (β - W)) * W * (β - W) * (W + γ - β) ≤ 0 := by
        have h1 : 0 ≤ W * (β - W) * (W + γ - β) := by positivity
        nlinarith
      have hy_le : y ≤ 0 := by
        rw [hy_eq]
        exact div_nonpos_of_nonpos_of_nonneg hprod (by positivity)
      linarith
    linarith
  have hm_eq : m = dmiPolyMig β r W := by
    have hm1 : m = x 1 * W + y := by dsimp only [W, y]; linarith
    rw [hm1, hx1_eq, hy_eq]
    unfold dmiPolyMig
    field_simp [hr.ne', hβ.ne', hγ.ne', hW_pos.ne', hB_pos.ne', hC_pos.ne']
    ring
  have hx_eq : x = dmiPolyEq β γ r W := by
    ext i
    match i with
    | 0 =>
      rw [hx0_eq, hy_eq]
      simp only [dmiPolyEq, Matrix.cons_val_zero]
      field_simp [hr.ne', hβ.ne', hγ.ne', hW_pos.ne']
    | 1 =>
      rw [hx1_eq, hy_eq]
      simp only [dmiPolyEq, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hr.ne', hβ.ne', hγ.ne', hW_pos.ne', hB_pos.ne', hC_pos.ne']
      ring
    | 2 =>
      rw [hx2_eq, hy_eq]
      simp only [dmiPolyEq, Matrix.cons_val]
      field_simp [hr.ne', hβ.ne', hγ.ne', hB_pos.ne']
    | 3 =>
      rw [hx3_eq, hy_eq]
      simp only [dmiPolyEq, Matrix.cons_val]
      field_simp [hr.ne', hβ.ne', hγ.ne', hC_pos.ne']
  exact ⟨hW_pos, hWr, by linarith, hm_eq, hx_eq⟩

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiPolyWStar (β r : ℝ) : ℝ :=
  ((β - r) + Real.sqrt (β ^ 2 + β * r + r ^ 2)) / 3

/-- Source: bank_burger_hermisson2012, sec. 3. -/
def dmiCritMig (β r : ℝ) : ℝ :=
  if 0 ≤ β ^ 2 - 3 * β * r + r ^ 2 ∧ r < β then β - r
  else dmiPolyMig β r (dmiPolyWStar β r)

private lemma hasDerivAt_dmiPolyMig (β r W : ℝ) :
    HasDerivAt (dmiPolyMig β r) ((-3 * W ^ 2 + 2 * (β - r) * W + β * r) / (r * β)) W := by
  have hEq : dmiPolyMig β r = fun x ↦ (-x ^ 3 + (β - r) * x ^ 2 + β * r * x) / (r * β) := by
    ext x
    unfold dmiPolyMig
    ring
  rw [hEq]
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 3)) (-(3 * W ^ 2)) W := by
    convert (hasDerivAt_pow 3 W).neg using 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (β - r) * x ^ 2) ((β - r) * (2 * W)) W := by
    convert (hasDerivAt_pow 2 W).const_mul (β - r) using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ β * r * x) (β * r) W := by
    exact ((hasDerivAt_id W).const_mul (β * r)).congr_deriv (by ring)
  refine (((h1.add h2).add h3).div_const (r * β)).congr_deriv ?_
  ring

private lemma dmiPolyWStar_props {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    0 < dmiPolyWStar β r ∧ dmiPolyWStar β r < β ∧
    -3 * dmiPolyWStar β r ^ 2 + 2 * (β - r) * dmiPolyWStar β r + β * r = 0 := by
  set s := Real.sqrt (β ^ 2 + β * r + r ^ 2)
  have hdisc : 0 < β ^ 2 + β * r + r ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = β ^ 2 + β * r + r ^ 2 := Real.sq_sqrt hdisc.le
  have h1 : 0 < dmiPolyWStar β r := by
    unfold dmiPolyWStar
    have hgt : r - β < s := by
      have : (r - β) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith [mul_pos hβ hr]
      nlinarith
    linarith
  have h2 : dmiPolyWStar β r < β := by
    unfold dmiPolyWStar
    have hlt : s < 2 * β + r := by
      have : s ^ 2 < (2 * β + r) ^ 2 := by rw [hs_sq]; nlinarith [mul_pos hβ hr]
      nlinarith
    linarith
  have h3 : -3 * dmiPolyWStar β r ^ 2 + 2 * (β - r) * dmiPolyWStar β r + β * r = 0 := by
    unfold dmiPolyWStar
    change -3 * ((β - r + s) / 3) ^ 2 + 2 * (β - r) * ((β - r + s) / 3) + β * r = 0
    linear_combination -1 / 3 * hs_sq
  exact ⟨h1, h2, h3⟩

private lemma dmiPolyWStar_gt_sub_iff {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    β - r < dmiPolyWStar β r ↔ ¬(0 ≤ β ^ 2 - 3 * β * r + r ^ 2 ∧ r < β) := by
  set s := Real.sqrt (β ^ 2 + β * r + r ^ 2)
  have hdisc : 0 < β ^ 2 + β * r + r ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = β ^ 2 + β * r + r ^ 2 := Real.sq_sqrt hdisc.le
  unfold dmiPolyWStar
  change β - r < (β - r + s) / 3 ↔ _
  constructor
  · intro hlt ⟨hquad, hrβ⟩
    have h1 : 2 * (β - r) < s := by linarith
    have h2 : (2 * (β - r)) ^ 2 < s ^ 2 := by nlinarith
    rw [hs_sq] at h2
    linarith
  · intro hnot
    rcases lt_or_ge r β with hrβ | hβr
    · have hneg : β ^ 2 - 3 * β * r + r ^ 2 < 0 := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hge, hrβ⟩
      have hsq : (2 * (β - r)) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
      have h1 : 2 * (β - r) < s := by nlinarith
      linarith
    · linarith

private lemma dmiPolyMig_le_dmiCritMig {β r W : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hW0 : 0 ≤ W) (hWr : β - r ≤ W) (hWβ : W ≤ β) :
    dmiPolyMig β r W ≤ dmiCritMig β r := by
  have hws := dmiPolyWStar_props hβ hr
  have hdiff : Differentiable ℝ (dmiPolyMig β r) :=
    fun x ↦ (hasDerivAt_dmiPolyMig β r x).differentiableAt
  have hfac : ∀ x, -3 * x ^ 2 + 2 * (β - r) * x + β * r =
      -3 * (x - dmiPolyWStar β r) * (x - ((β - r) - Real.sqrt (β ^ 2 + β * r + r ^ 2)) / 3) := by
    intro x
    unfold dmiPolyWStar
    have hsq : Real.sqrt (β ^ 2 + β * r + r ^ 2) ^ 2 = β ^ 2 + β * r + r ^ 2 :=
      Real.sq_sqrt (by positivity)
    linear_combination -1 / 3 * hsq
  have hnegRoot : ((β - r) - Real.sqrt (β ^ 2 + β * r + r ^ 2)) / 3 < 0 := by
    have hsq : Real.sqrt (β ^ 2 + β * r + r ^ 2) ^ 2 = β ^ 2 + β * r + r ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hs_pos : 0 < Real.sqrt (β ^ 2 + β * r + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hgt : β - r < Real.sqrt (β ^ 2 + β * r + r ^ 2) := by
      have : (β - r) ^ 2 < Real.sqrt (β ^ 2 + β * r + r ^ 2) ^ 2 := by
        rw [hsq]; nlinarith [mul_pos hβ hr]
      nlinarith
    linarith
  have hInc : MonotoneOn (dmiPolyMig β r) (Icc 0 (dmiPolyWStar β r)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_dmiPolyMig β r x).deriv, hfac x]
    have h1 : 0 ≤ -3 * (x - dmiPolyWStar β r) := by linarith [hx.2]
    have h2 : 0 ≤ x - ((β - r) - Real.sqrt (β ^ 2 + β * r + r ^ 2)) / 3 := by linarith [hx.1]
    exact div_nonneg (mul_nonneg h1 h2) (by positivity)
  have hDec : AntitoneOn (dmiPolyMig β r) (Icc (dmiPolyWStar β r) β) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_dmiPolyMig β r x).deriv, hfac x]
    have h1 : -3 * (x - dmiPolyWStar β r) ≤ 0 := by linarith [hx.1]
    have h2 : 0 ≤ x - ((β - r) - Real.sqrt (β ^ 2 + β * r + r ^ 2)) / 3 := by
      linarith [hx.1, hws.1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (by positivity)
  unfold dmiCritMig
  split_ifs with hcond
  · have hle : dmiPolyWStar β r ≤ β - r := by
      by_contra hgt
      push Not at hgt
      exact (dmiPolyWStar_gt_sub_iff hβ hr).mp hgt hcond
    have hEq : dmiPolyMig β r (β - r) = β - r := by
      unfold dmiPolyMig
      field_simp [hr.ne', hβ.ne']
      ring
    rw [← hEq]
    exact hDec ⟨hle, by linarith [hcond.2]⟩ ⟨hle.trans hWr, hWβ⟩ hWr
  · rcases le_total W (dmiPolyWStar β r) with hle | hge
    · exact hInc ⟨hW0, hle⟩ ⟨hws.1.le, le_rfl⟩ hle
    · exact hDec ⟨le_rfl, hws.2.1.le⟩ ⟨hge, hWβ⟩ hge

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmi_finite_r_polymorphic_exists {β γ r m : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hr : 0 < r)
    (hm0 : 0 < m) (hm1 : m < dmiCritMig β r) :
    ∃ x : Fin 4 → ℝ,
      DobzhanskyMuller.IsSimplex4 x ∧
      (∀ i : Fin 4, 0 < x i) ∧
      DobzhanskyMuller.dmiLD x < 0 ∧
      ∀ i : Fin 4, DobzhanskyMuller.dmiRhs 0 β γ r m x DobzhanskyMuller.continentAb i = 0 := by
  have hγ : 0 < γ := lt_trans hβ hβγ
  have hws := dmiPolyWStar_props hβ hr
  have hcont : Continuous (dmiPolyMig β r) := by
    unfold dmiPolyMig
    fun_prop
  have hβ0 : dmiPolyMig β r β = 0 := by
    unfold dmiPolyMig
    simp
  have hExW : ∃ W, 0 < W ∧ β - r < W ∧ W < β ∧ dmiPolyMig β r W = m := by
    by_cases hcond : 0 ≤ β ^ 2 - 3 * β * r + r ^ 2 ∧ r < β
    · have hcrit : dmiCritMig β r = β - r := by
        unfold dmiCritMig; simp only [hcond, and_self, ↓reduceIte]
      rw [hcrit] at hm1
      have hleft : dmiPolyMig β r (β - r) = β - r := by
        unfold dmiPolyMig
        field_simp [hr.ne', hβ.ne']
        ring
      have hmem : m ∈ Ioo (dmiPolyMig β r β) (dmiPolyMig β r (β - r)) := by
        rw [hβ0, hleft]
        exact ⟨hm0, hm1⟩
      have hsub := intermediate_value_Ioo' (show β - r ≤ β by linarith) hcont.continuousOn
      obtain ⟨W, hW, hWm⟩ := hsub hmem
      exact ⟨W, by linarith [hW.1, hcond.2], hW.1, hW.2, hWm⟩
    · have hcrit : dmiCritMig β r = dmiPolyMig β r (dmiPolyWStar β r) := by
        unfold dmiCritMig; simp only [hcond, ↓reduceIte]
      rw [hcrit] at hm1
      have hWgt : β - r < dmiPolyWStar β r := (dmiPolyWStar_gt_sub_iff hβ hr).mpr hcond
      have hmem : m ∈ Ioo (dmiPolyMig β r β) (dmiPolyMig β r (dmiPolyWStar β r)) := by
        rw [hβ0]
        exact ⟨hm0, hm1⟩
      have hsub := intermediate_value_Ioo' hws.2.1.le hcont.continuousOn
      obtain ⟨W, hW, hWm⟩ := hsub hmem
      exact ⟨W, lt_trans hws.1 hW.1, lt_trans hWgt hW.1, hW.2, hWm⟩
  obtain ⟨W, hW0, hWr, hWβ, hWm⟩ := hExW
  have hint := dmiPolyEq_simplex_interior hβ hβγ hr hW0 hWr hWβ
  refine ⟨dmiPolyEq β γ r W, hint.1, hint.2.1, hint.2.2.2, ?_⟩
  rw [← hWm]
  exact dmiPolyEq_isEquilibrium hβ.ne' hγ.ne' hr.ne'

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmi_finite_r_polymorphic_nonexists {β γ r m : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hr : 0 < r) (hm : dmiCritMig β r < m) :
    ¬∃ x : Fin 4 → ℝ,
      DobzhanskyMuller.IsSimplex4 x ∧
      0 < x 2 ∧
      ∀ i : Fin 4, DobzhanskyMuller.dmiRhs 0 β γ r m x DobzhanskyMuller.continentAb i = 0 := by
  rintro ⟨x, hx, hx2, heq⟩
  have hcrit_pos : 0 < dmiCritMig β r := by
    have hws := dmiPolyWStar_props hβ hr
    unfold dmiCritMig
    split_ifs with hcond
    · linarith [hcond.2]
    · unfold dmiPolyMig
      have h1 : 0 < dmiPolyWStar β r := hws.1
      have h2 : 0 < β - dmiPolyWStar β r := sub_pos.mpr hws.2.1
      have h3 : 0 < r + dmiPolyWStar β r := by positivity
      positivity
  have hm0 : 0 < m := lt_trans hcrit_pos hm
  have hchar := dmiPolyEq_characterization hβ hβγ hr hm0 hx hx2 heq
  have hle := dmiPolyMig_le_dmiCritMig hβ hr hchar.1.le hchar.2.1.le hchar.2.2.1.le
  linarith [hchar.2.2.2.1]

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiReducedJac_poly_fold_det_zero {β γ r : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hr : 0 < r) :
    let W := dmiPolyWStar β r
    Matrix.det (dmiReducedJac 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r W)) = 0 := by
  dsimp only
  have hγ : 0 < γ := lt_trans hβ hβγ
  set W := dmiPolyWStar β r
  have hws := dmiPolyWStar_props hβ hr
  have hdm : HasDerivAt (dmiPolyMig β r) 0 W := by
    have h := hasDerivAt_dmiPolyMig β r W
    rw [hws.2.2, zero_div] at h
    exact h
  have hZeroAll : ∀ x : ℝ,
      dmiReducedRhs 0 β γ r (dmiPolyMig β r x) (dmiPolyReducedEq β γ r x) = 0 := by
    intro x
    have hEmb : simplexEmbed (dmiPolyReducedEq β γ r x) = dmiPolyEq β γ r x := by
      ext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 =>
        simp only [simplexEmbed, dmiPolyReducedEq, dmiPolyEq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hβ.ne', hγ.ne', hr.ne']
        ring
      | 3 => rfl
    ext i
    match i with
    | 0 =>
      simpa only [dmiReducedRhs, hEmb, Pi.zero_apply, Matrix.cons_val_zero] using
        dmiPolyEq_isEquilibrium (W := x) hβ.ne' hγ.ne' hr.ne' 1
    | 1 =>
      simpa only [dmiReducedRhs, hEmb, Pi.zero_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero] using
        dmiPolyEq_isEquilibrium (W := x) hβ.ne' hγ.ne' hr.ne' 3
    | 2 =>
      simpa only [dmiReducedRhs, hEmb, Pi.zero_apply, Matrix.cons_val] using
        dmiPolyEq_isEquilibrium (W := x) hβ.ne' hγ.ne' hr.ne' 0
  have hvDiff : DifferentiableAt ℝ (dmiPolyReducedEq β γ r) W := by
    rw [differentiableAt_pi]
    intro i
    match i with
    | 0 =>
      change DifferentiableAt ℝ (fun x ↦ dmiPolyEq β γ r x 1) W
      unfold dmiPolyEq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
    | 1 =>
      change DifferentiableAt ℝ (fun x ↦ dmiPolyEq β γ r x 3) W
      unfold dmiPolyEq
      simp only [Matrix.cons_val]
      fun_prop
    | 2 =>
      change DifferentiableAt ℝ (fun x ↦ dmiPolyEq β γ r x 0) W
      unfold dmiPolyEq
      simp only [Matrix.cons_val_zero]
      fun_prop
  set v' : Fin 3 → ℝ := deriv (dmiPolyReducedEq β γ r) W
  have hvDeriv : HasDerivAt (dmiPolyReducedEq β γ r) v' W := hvDiff.hasDerivAt
  have hComp : HasDerivAt
      (fun x ↦ dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x))
      (matrixCLM (dmiReducedJac 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r W)) v') W :=
    (hasFDerivAt_dmiReducedRhs 0 β γ r (dmiPolyMig β r W)
      (dmiPolyReducedEq β γ r W)).comp_hasDerivAt W hvDeriv
  have hDiffM : HasDerivAt
      (fun x ↦ dmiReducedRhs 0 β γ r (dmiPolyMig β r x) (dmiPolyReducedEq β γ r x) -
        dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x))
      0 W := by
    have hEq : (fun x ↦ dmiReducedRhs 0 β γ r (dmiPolyMig β r x) (dmiPolyReducedEq β γ r x) -
        dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x)) =
        fun x ↦ (dmiPolyMig β r x - dmiPolyMig β r W) •
          ![1 - dmiPolyReducedEq β γ r x 0, -dmiPolyReducedEq β γ r x 1,
            -dmiPolyReducedEq β γ r x 2] := by
      ext x i
      match i with
      | 0 =>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          (dmiReducedRhs_eq_poly 0 β γ r _ _).1, Matrix.cons_val_zero]
        ring
      | 1 =>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          (dmiReducedRhs_eq_poly 0 β γ r _ _).2.1, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      | 2 =>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          (dmiReducedRhs_eq_poly 0 β γ r _ _).2.2, Matrix.cons_val]
        ring
    rw [hEq]
    have hg : HasDerivAt (fun x ↦ dmiPolyMig β r x - dmiPolyMig β r W) 0 W :=
      hdm.sub_const _
    have hvec : DifferentiableAt ℝ
        (fun x ↦ ![(1 : ℝ) - dmiPolyReducedEq β γ r x 0, -dmiPolyReducedEq β γ r x 1,
          -dmiPolyReducedEq β γ r x 2]) W := by
      rw [differentiableAt_pi]
      intro i
      match i with
      | 0 => exact (differentiableAt_const (1 : ℝ)).sub ((differentiableAt_pi.mp hvDiff) 0)
      | 1 => exact ((differentiableAt_pi.mp hvDiff) 1).neg
      | 2 => exact ((differentiableAt_pi.mp hvDiff) 2).neg
    have hsmul := hg.smul hvec.hasDerivAt
    convert hsmul using 1
    simp only [sub_self, zero_smul, add_zero]
  have hComp0 : HasDerivAt
      (fun x ↦ dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x))
      0 W := by
    have hsub : (fun x ↦ dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x)) =
        fun x ↦ (0 : Fin 3 → ℝ) -
          (dmiReducedRhs 0 β γ r (dmiPolyMig β r x) (dmiPolyReducedEq β γ r x) -
            dmiReducedRhs 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r x)) := by
      ext x i
      rw [hZeroAll x]
      simp
    rw [hsub]
    convert (hasDerivAt_const W (0 : Fin 3 → ℝ)).sub hDiffM using 1
    simp
  have hMulVec0 :
      (dmiReducedJac 0 β γ r (dmiPolyMig β r W) (dmiPolyReducedEq β γ r W)).mulVec v' = 0 := by
    rw [← matrixCLM_apply]
    exact hComp.unique hComp0
  have hv'_ne : v' ≠ 0 := by
    intro hv0
    have hd0 : HasDerivAt (fun x ↦ dmiPolyEq β γ r x 0) 0 W := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        2).hasFDerivAt.comp_hasDerivAt W hvDeriv
      rw [hv0, map_zero] at h
      exact h
    have hd1 : HasDerivAt (fun x ↦ dmiPolyEq β γ r x 1) 0 W := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        0).hasFDerivAt.comp_hasDerivAt W hvDeriv
      rw [hv0, map_zero] at h
      exact h
    have hd3 : HasDerivAt (fun x ↦ dmiPolyEq β γ r x 3) 0 W := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        1).hasFDerivAt.comp_hasDerivAt W hvDeriv
      rw [hv0, map_zero] at h
      exact h
    have hd2 : HasDerivAt (fun x ↦ dmiPolyEq β γ r x 2) 0 W := by
      have hEq2 : (fun x ↦ dmiPolyEq β γ r x 2) =
          fun x ↦ 1 - dmiPolyEq β γ r x 0 - dmiPolyEq β γ r x 1 - dmiPolyEq β γ r x 3 := by
        ext x
        simp only [dmiPolyEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hβ.ne', hγ.ne', hr.ne']
        ring
      rw [hEq2]
      convert (((hasDerivAt_const W (1 : ℝ)).sub hd0).sub hd1).sub hd3 using 1
      ring
    have hrel : (fun x ↦ (β - x) * dmiPolyEq β γ r x 2 - x * dmiPolyEq β γ r x 0) = fun _ ↦ 0 := by
      ext x
      simp only [dmiPolyEq, Matrix.cons_val_zero, Matrix.cons_val]
      field_simp [hβ.ne', hγ.ne', hr.ne']
      ring
    have hderivRel : HasDerivAt
        (fun x ↦ (β - x) * dmiPolyEq β γ r x 2 - x * dmiPolyEq β γ r x 0)
        (-(dmiPolyEq β γ r W 2 + dmiPolyEq β γ r W 0)) W := by
      have hL := ((hasDerivAt_id W).const_sub β).mul hd2
      have hR := (hasDerivAt_id W).mul hd0
      refine (hL.sub hR).congr_deriv ?_
      ring
    have hderiv0 : HasDerivAt
        (fun x ↦ (β - x) * dmiPolyEq β γ r x 2 - x * dmiPolyEq β γ r x 0) 0 W := by
      rw [hrel]
      exact hasDerivAt_const W 0
    have hsum0 : dmiPolyEq β γ r W 2 + dmiPolyEq β γ r W 0 = 0 := by
      linarith [hderivRel.unique hderiv0]
    have hval : dmiPolyEq β γ r W 2 + dmiPolyEq β γ r W 0 =
        (r - (β - W)) * (W + γ - β) / (r * γ) := by
      simp only [dmiPolyEq, Matrix.cons_val_zero, Matrix.cons_val]
      field_simp [hβ.ne', hγ.ne', hr.ne']
      ring
    rw [hval] at hsum0
    have hrB_ne : r - (β - W) ≠ 0 := by
      intro hzero
      have hWeq : W = β - r := by linarith
      have hdx1 : HasDerivAt (fun x ↦ dmiPolyEq β γ r x 1)
          (((-r * (β - W) - β * γ + (β - W) ^ 2) +
            (β - W) * (-r + 2 * (β - W))) / (r * β * γ)) W := by
        have hEq1 : (fun x ↦ dmiPolyEq β γ r x 1) =
            fun x ↦ ((β - x) * (r * (β - x) + β * γ - (β - x) ^ 2)) / (r * β * γ) := by
          ext x; rfl
        rw [hEq1]
        have hB : HasDerivAt (fun x ↦ β - x) (-1) W := (hasDerivAt_id W).const_sub β
        have hnum := hB.mul (((hB.const_mul r).add_const (β * γ)).sub (hB.pow 2))
        refine (hnum.div_const (r * β * γ)).congr_deriv ?_
        dsimp only [Pi.sub_apply, Pi.pow_apply]
        ring
      have hx1' := hdx1.unique hd1
      rw [hWeq] at hx1'
      have hden_ne : r * β * γ ≠ 0 := by positivity
      have hnum0 : (-r * (β - (β - r)) - β * γ + (β - (β - r)) ^ 2) +
          (β - (β - r)) * (-r + 2 * (β - (β - r))) = 0 :=
        (div_eq_zero_iff.mp hx1').resolve_right hden_ne
      have : r ^ 2 = β * γ := by linarith
      have hr_lt_β : r < β := by linarith [hws.1]
      nlinarith
    have hCpos : 0 < W + γ - β := by linarith [hws.1]
    have hnum0 : (r - (β - W)) * (W + γ - β) = 0 :=
      (div_eq_zero_iff.mp hsum0).resolve_right (by positivity)
    exact hrB_ne ((mul_eq_zero.mp hnum0).resolve_right hCpos.ne')
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v', hv'_ne, hMulVec0⟩

private lemma hasDerivAt_dmiPolyMig_WStar {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (fun x ↦ dmiPolyMig β x (dmiPolyWStar β x))
      (-(dmiPolyWStar β r ^ 2 * (β - dmiPolyWStar β r)) / (r ^ 2 * β)) r := by
  have hws := dmiPolyWStar_props hβ hr
  have hdisc : 0 < β ^ 2 + β * r + r ^ 2 := by positivity
  have hwDiff : DifferentiableAt ℝ (dmiPolyWStar β) r := by
    unfold dmiPolyWStar
    have h1 : DifferentiableAt ℝ (fun x ↦ β ^ 2 + β * x + x ^ 2) r := by fun_prop
    exact (((differentiableAt_const β).sub differentiableAt_id).add
      (h1.sqrt hdisc.ne')).div_const 3
  set w' := deriv (dmiPolyWStar β) r
  have hwDeriv : HasDerivAt (dmiPolyWStar β) w' r := hwDiff.hasDerivAt
  have hEv : (fun x ↦ dmiPolyMig β x (dmiPolyWStar β x)) =ᶠ[𝓝 r]
      fun x ↦ (dmiPolyWStar β x * (β - dmiPolyWStar β x) * (1 + dmiPolyWStar β x / x)) / β := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    unfold dmiPolyMig
    field_simp [hxne, hβ.ne']
  have hA : HasDerivAt (fun x ↦ dmiPolyWStar β x * (β - dmiPolyWStar β x))
      (w' * (β - 2 * dmiPolyWStar β r)) r := by
    refine (hwDeriv.mul (hwDeriv.const_sub β)).congr_deriv ?_
    ring
  have hB : HasDerivAt (fun x ↦ 1 + dmiPolyWStar β x / x)
      ((w' * r - dmiPolyWStar β r) / r ^ 2) r := by
    have hdiv := hwDeriv.div (hasDerivAt_id r) hr.ne'
    refine (hdiv.const_add 1).congr_deriv ?_
    simp only [id_eq, mul_one]
  refine (((hA.mul hB).div_const β).congr_of_eventuallyEq hEv).congr_deriv ?_
  have hcrit := hws.2.2
  field_simp [hr.ne', hβ.ne']
  linear_combination w' * r * hcrit

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiCritMig_strictAnti {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (dmiCritMig β) (Ioi 0) := by
  set r0 : ℝ := ((3 - Real.sqrt 5) / 2) * β
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hr0_pos : 0 < r0 := mul_pos (by linarith) hβ
  have hr0_lt_β : r0 < β := by
    dsimp only [r0]
    nlinarith
  have hcond_iff : ∀ r > 0, (0 ≤ β ^ 2 - 3 * β * r + r ^ 2 ∧ r < β) ↔ r ≤ r0 := by
    intro r hr
    have hfac : β ^ 2 - 3 * β * r + r ^ 2 =
        (r - r0) * (r - ((3 + Real.sqrt 5) / 2) * β) := by
      dsimp only [r0]
      linear_combination (1 / 4 * β ^ 2) * hsq5
    have hbig : ∀ x < β, x - ((3 + Real.sqrt 5) / 2) * β < 0 := fun x hx ↦ by nlinarith
    constructor
    · rintro ⟨hnn, hrβ⟩
      rw [hfac] at hnn
      have hneg := hbig r hrβ
      nlinarith
    · intro hle
      have hrβ : r < β := lt_of_le_of_lt hle hr0_lt_β
      refine ⟨?_, hrβ⟩
      rw [hfac]
      have h1 : r - r0 ≤ 0 := sub_nonpos.mpr hle
      have h2 : r - ((3 + Real.sqrt 5) / 2) * β < 0 := hbig r hrβ
      nlinarith
  have hAt_r0 : dmiPolyMig β r0 (dmiPolyWStar β r0) = β - r0 := by
    have hquad0 : β ^ 2 - 3 * β * r0 + r0 ^ 2 = 0 := by
      dsimp only [r0]
      linear_combination (1 / 4 * β ^ 2) * hsq5
    have hsq : Real.sqrt (β ^ 2 + β * r0 + r0 ^ 2) = 2 * (β - r0) := by
      have h : β ^ 2 + β * r0 + r0 ^ 2 = (2 * (β - r0)) ^ 2 := by linarith
      rw [h, Real.sqrt_sq (by linarith)]
    have hW0 : dmiPolyWStar β r0 = β - r0 := by
      unfold dmiPolyWStar
      rw [hsq]
      ring
    rw [hW0]
    unfold dmiPolyMig
    field_simp [hr0_pos.ne', hβ.ne']
    ring
  have hRight_anti : StrictAntiOn (fun r ↦ dmiPolyMig β r (dmiPolyWStar β r)) (Ici r0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r0)
    · intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hr0_pos (mem_Ici.mp hr)
      exact (hasDerivAt_dmiPolyMig_WStar hβ hrpos).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hrpos : 0 < r := lt_trans hr0_pos hr
      rw [(hasDerivAt_dmiPolyMig_WStar hβ hrpos).deriv]
      have hws := dmiPolyWStar_props hβ hrpos
      have hnum : 0 < dmiPolyWStar β r ^ 2 * (β - dmiPolyWStar β r) :=
        mul_pos (sq_pos_of_pos hws.1) (sub_pos.mpr hws.2.1)
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  intro r1 hr1 r2 hr2 hlt
  have hr1_pos : 0 < r1 := mem_Ioi.mp hr1
  have hr2_pos : 0 < r2 := mem_Ioi.mp hr2
  rcases le_or_gt r2 r0 with h2le | h2gt
  · have h1le : r1 ≤ r0 := hlt.le.trans h2le
    unfold dmiCritMig
    simp only [(hcond_iff r1 hr1_pos).mpr h1le, (hcond_iff r2 hr2_pos).mpr h2le, and_self,
      ↓reduceIte]
    linarith
  · rcases le_or_gt r1 r0 with h1le | h1gt
    · have h1eq : dmiCritMig β r1 = β - r1 := by
        unfold dmiCritMig; simp only [(hcond_iff r1 hr1_pos).mpr h1le, and_self, ↓reduceIte]
      have h2eq : dmiCritMig β r2 = dmiPolyMig β r2 (dmiPolyWStar β r2) := by
        unfold dmiCritMig
        simp only [mt (hcond_iff r2 hr2_pos).mp (not_le.mpr h2gt), ↓reduceIte]
      rw [h1eq, h2eq]
      have hstep : dmiPolyMig β r2 (dmiPolyWStar β r2) < dmiPolyMig β r0 (dmiPolyWStar β r0) :=
        hRight_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2gt.le) h2gt
      linarith [hAt_r0]
    · have h1eq : dmiCritMig β r1 = dmiPolyMig β r1 (dmiPolyWStar β r1) := by
        unfold dmiCritMig
        simp only [mt (hcond_iff r1 hr1_pos).mp (not_le.mpr h1gt), ↓reduceIte]
      have h2eq : dmiCritMig β r2 = dmiPolyMig β r2 (dmiPolyWStar β r2) := by
        unfold dmiCritMig
        simp only [mt (hcond_iff r2 hr2_pos).mp (not_le.mpr h2gt), ↓reduceIte]
      rw [h1eq, h2eq]
      exact hRight_anti (mem_Ici.mpr h1gt.le) (mem_Ici.mpr h2gt.le) hlt

/-- Source: bank_burger_hermisson2012, sec. 3. -/
theorem dmiCritMig_tendsto_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (dmiCritMig β) (𝓝[>] 0) (𝓝 β) := by
  set r0 : ℝ := ((3 - Real.sqrt 5) / 2) * β
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hr0_pos : 0 < r0 := mul_pos (by linarith) hβ
  have hEv : dmiCritMig β =ᶠ[𝓝[>] 0] fun r ↦ β - r := by
    filter_upwards [Ioo_mem_nhdsGT hr0_pos] with r hr
    have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    have hrβ : r < β := by
      have : r0 < β := by dsimp only [r0]; nlinarith
      exact lt_trans hr.2 this
    have hnn : 0 ≤ β ^ 2 - 3 * β * r + r ^ 2 := by
      have hfac : β ^ 2 - 3 * β * r + r ^ 2 =
          (r - r0) * (r - ((3 + Real.sqrt 5) / 2) * β) := by
        dsimp only [r0]
        linear_combination (1 / 4 * β ^ 2) * hsq5
      rw [hfac]
      have h1 : r - r0 < 0 := sub_neg.mpr hr.2
      have h2 : r - ((3 + Real.sqrt 5) / 2) * β < 0 := by nlinarith
      nlinarith
    unfold dmiCritMig
    simp only [hnn, hrβ, and_self, ↓reduceIte]
  rw [tendsto_congr' hEv]
  have h : Tendsto (fun r : ℝ ↦ β - r) (𝓝 0) (𝓝 (β - 0)) :=
    tendsto_const_nhds.sub tendsto_id
  simpa only [sub_zero] using h.mono_left nhdsWithin_le_nhds

/-- Source: bank_burger_hermisson2012, sec. 3; burger2013_migration_selection, sec. 7. -/
theorem dmiCritMig_tendsto_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (dmiCritMig β) atTop (𝓝 (β / 4)) := by
  have hEv : dmiCritMig β =ᶠ[atTop] fun r ↦ dmiPolyMig β r (dmiPolyWStar β r) := by
    filter_upwards [eventually_ge_atTop β] with r hr
    unfold dmiCritMig
    simp only [not_lt_of_ge hr, and_false, ↓reduceIte]
  rw [tendsto_congr' hEv]
  have hBound : ∀ᶠ r in atTop,
      β / 4 ≤ dmiPolyMig β r (dmiPolyWStar β r) ∧
      dmiPolyMig β r (dmiPolyWStar β r) ≤ (β / 4) * (1 + β / r) := by
    filter_upwards [eventually_gt_atTop β] with r hr
    have hrpos : 0 < r := lt_trans hβ hr
    have hws := dmiPolyWStar_props hβ hrpos
    have hlow : β / 4 ≤ dmiPolyMig β r (dmiPolyWStar β r) := by
      have hle := dmiPolyMig_le_dmiCritMig hβ hrpos (show 0 ≤ β / 2 by positivity)
        (by linarith) (by linarith)
      have hcrit : dmiCritMig β r = dmiPolyMig β r (dmiPolyWStar β r) := by
        unfold dmiCritMig
        simp only [not_lt_of_gt hr, and_false, ↓reduceIte]
      rw [hcrit] at hle
      have hhalf : dmiPolyMig β r (β / 2) = (β / 4) * (1 + β / (2 * r)) := by
        unfold dmiPolyMig
        field_simp [hrpos.ne', hβ.ne']
        ring
      have hpos : 0 < β / (2 * r) := by positivity
      nlinarith
    have hhigh : dmiPolyMig β r (dmiPolyWStar β r) ≤ (β / 4) * (1 + β / r) := by
      set W := dmiPolyWStar β r
      have hquad : W * (β - W) ≤ β ^ 2 / 4 := by
        nlinarith [sq_nonneg (W - β / 2)]
      have hmul : (r + W) / r ≤ 1 + β / r := by
        have h1 : (r + W) / r = 1 + W / r := by field_simp [hrpos.ne']
        rw [h1]
        have : W / r ≤ β / r := div_le_div_of_nonneg_right hws.2.1.le hrpos.le
        linarith
      have hEq : dmiPolyMig β r W = (W * (β - W) / β) * ((r + W) / r) := by
        unfold dmiPolyMig
        field_simp [hrpos.ne', hβ.ne']
      rw [hEq]
      have h1 : W * (β - W) / β ≤ β / 4 := by
        rw [div_le_div_iff₀ hβ (by norm_num)]
        linarith
      have hnn2 : 0 ≤ (r + W) / r := by
        have : 0 < r + W := add_pos hrpos hws.1
        positivity
      exact mul_le_mul h1 hmul hnn2 (div_nonneg hβ.le (by norm_num))
    exact ⟨hlow, hhigh⟩
  have hUpper : Tendsto (fun r : ℝ ↦ (β / 4) * (1 + β / r)) atTop (𝓝 (β / 4)) := by
    have hdiv : Tendsto (fun r : ℝ ↦ β / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hdiv.const_add 1).const_mul (β / 4)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (hBound.mono fun _ h ↦ h.1) (hBound.mono fun _ h ↦ h.2)

end FiniteRecombinationDMI

section MultiLocusExponentialBarrier

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def multiLocusEffMig : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _, m => m
  | n + 1, s, r, m =>
      multiLocusEffMig n s r m * BartonTensionZone.geneFlowFactor (s n) (r n)

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem multiLocusEffMig_eq_prod (n : ℕ) (s r : ℕ → ℝ) (m : ℝ) :
    multiLocusEffMig n s r m =
      m * ∏ k : Fin n, BartonTensionZone.geneFlowFactor (s k) (r k) := by
  induction n with
  | zero => simp [multiLocusEffMig]
  | succ n ih =>
      rw [multiLocusEffMig, ih, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem multiLocusEffMig_step_from_twoDeme (n : ℕ) {s r p y : ℕ → ℝ} {m uC uR : ℝ}
    (hs : ∀ k < n, s k ≠ 0)
    (hsr : ∀ k < n, s k + r k ≠ 0)
    (hp : ∀ k < n, contTwoLocusSelectedRhs (s k) (multiLocusEffMig k s r m) (p k) = 0)
    (hy : ∀ k < n,
      contTwoLocusHaplotypeRhs (s k) (r k) (multiLocusEffMig k s r m) uC uR (p k) (y k) = 0) :
    ∀ k < n,
      p k = multiLocusEffMig k s r m / s k ∧
      contTwoLocusNeutralFlux (r k) uR (p k) (y k) =
        multiLocusEffMig (k + 1) s r m * (uC - uR) ∧
      contTwoLocusNeutralFlux (r k) uR (p k) (y k) =
        (m * ∏ j : Fin (k + 1), BartonTensionZone.geneFlowFactor (s j) (r j)) * (uC - uR) := by
  induction n with
  | zero =>
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih
          (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hsr j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hy j (Nat.lt_succ_of_lt hj))
          k hlt
      · have hstep := contTwoLocus_equilibrium_geneFlowFactor
          (hs k (Nat.lt_succ_self k))
          (hsr k (Nat.lt_succ_self k))
          (hp k (Nat.lt_succ_self k))
          (hy k (Nat.lt_succ_self k))
        have hflux : contTwoLocusNeutralFlux (r k) uR (p k) (y k) =
            multiLocusEffMig (k + 1) s r m * (uC - uR) := by
          rw [multiLocusEffMig]
          exact hstep.2.2
        refine ⟨hstep.1, hflux, ?_⟩
        rw [hflux, multiLocusEffMig_eq_prod]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def heteroMultiLocusGeneFlowFactor {n : ℕ} (s r : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, BartonTensionZone.geneFlowFactor (s k) (r k)

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem heteroMultiLocusGeneFlowFactor_eq_prod {n : ℕ} (s r : Fin n → ℝ) :
    heteroMultiLocusGeneFlowFactor s r = ∏ k : Fin n, r k / (s k + r k) := by
  rfl

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_hetero_multilocus_geneFlow_le_exp {n : ℕ} {s r : Fin n → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hr : ∀ k, 0 < r k) :
    heteroMultiLocusGeneFlowFactor s r ≤ Real.exp (-(∑ k : Fin n, s k / (s k + r k))) := by
  rw [heteroMultiLocusGeneFlowFactor_eq_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have hsr : 0 < s k + r k := by linarith [hs k, hr k]
    exact div_nonneg (hr k).le hsr.le
  · have hsr : s k + r k ≠ 0 := by linarith [hs k, hr k]
    have hEq : r k / (s k + r k) = -(s k / (s k + r k)) + 1 := by
      field_simp [hsr]
      ring
    rw [hEq]
    exact Real.add_one_le_exp (-(s k / (s k + r k)))

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def multiLocusGeneFlowFactor (n : ℕ) (s r : ℝ) : ℝ :=
  (r / (s + r)) ^ n

/-- Source: barton1979_hybrid_zones, §§2–3. -/
def multiLocusBarrierStrength (n : ℕ) (s r : ℝ) : ℝ :=
  ((s + r) / r) ^ n

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem multiLocusGeneFlowFactor_eq_hetero (n : ℕ) (s r : ℝ) :
    multiLocusGeneFlowFactor n s r =
      heteroMultiLocusGeneFlowFactor (fun _ : Fin n ↦ s) (fun _ : Fin n ↦ r) ∧
    multiLocusGeneFlowFactor n s r =
      multiLocusEffMig n (fun _ ↦ s) (fun _ ↦ r) 1 := by
  refine ⟨?_, ?_⟩
  · simp [multiLocusGeneFlowFactor, heteroMultiLocusGeneFlowFactor,
      BartonTensionZone.geneFlowFactor, div_pow]
  · rw [multiLocusEffMig_eq_prod]
    simp [multiLocusGeneFlowFactor, BartonTensionZone.geneFlowFactor, div_pow]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem multiLocusGeneFlowFactor_mul_barrierStrength (n : ℕ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    multiLocusGeneFlowFactor n s r * multiLocusBarrierStrength n s r = 1 := by
  unfold multiLocusGeneFlowFactor multiLocusBarrierStrength
  rw [← mul_pow]
  have hsr : s + r ≠ 0 := by linarith
  have h1 : r / (s + r) * ((s + r) / r) = 1 := by
    field_simp [hr.ne', hsr]
  rw [h1, one_pow]

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_multilocus_geneFlow_le_exp (n : ℕ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    multiLocusGeneFlowFactor n s r ≤ Real.exp (-(n : ℝ) * s / (s + r)) := by
  rw [(multiLocusGeneFlowFactor_eq_hetero n s r).1]
  have h := barton_hetero_multilocus_geneFlow_le_exp (n := n) (fun _ ↦ hs) (fun _ ↦ hr)
  have hsum : -(∑ _ : Fin n, s / (s + r)) = -(n : ℝ) * s / (s + r) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rwa [hsum] at h

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_multilocus_barrierStrength_ge_exp (n : ℕ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    Real.exp ((n : ℝ) * s / (s + r)) ≤ multiLocusBarrierStrength n s r := by
  have hle := barton_multilocus_geneFlow_le_exp n hs hr
  have hgf_pos : 0 < multiLocusGeneFlowFactor n s r := by
    unfold multiLocusGeneFlowFactor
    have hsr : 0 < s + r := by linarith
    positivity
  have hinv := inv_anti₀ hgf_pos hle
  have hmul := multiLocusGeneFlowFactor_mul_barrierStrength n hs hr
  have hbar : (multiLocusGeneFlowFactor n s r)⁻¹ = multiLocusBarrierStrength n s r :=
    inv_eq_of_mul_eq_one_right hmul
  have hexp : (Real.exp (-(n : ℝ) * s / (s + r)))⁻¹ = Real.exp ((n : ℝ) * s / (s + r)) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rwa [hbar, hexp] at hinv

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_multilocus_barrierStrength_le_exp (n : ℕ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    multiLocusBarrierStrength n s r ≤ Real.exp ((n : ℝ) * s / r) := by
  unfold multiLocusBarrierStrength
  have hstep : (s + r) / r ≤ Real.exp (s / r) := by
    have hEq : (s + r) / r = s / r + 1 := by
      field_simp [hr.ne']
    rw [hEq]
    exact Real.add_one_le_exp (s / r)
  have hnn : 0 ≤ (s + r) / r := by
    have hsr : 0 < s + r := by linarith
    exact div_nonneg hsr.le hr.le
  have hpow := pow_le_pow_left₀ hnn hstep n
  rw [← Real.exp_nat_mul] at hpow
  have harg : (n : ℝ) * (s / r) = (n : ℝ) * s / r := by ring
  rwa [harg] at hpow

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_multilocus_geneFlow_ge_exp (n : ℕ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    Real.exp (-(n : ℝ) * s / r) ≤ multiLocusGeneFlowFactor n s r := by
  have hle := barton_multilocus_barrierStrength_le_exp n hs hr
  have hbar_pos : 0 < multiLocusBarrierStrength n s r := by
    unfold multiLocusBarrierStrength
    have hsr : 0 < s + r := by linarith
    positivity
  have hinv := inv_anti₀ hbar_pos hle
  have hmul := multiLocusGeneFlowFactor_mul_barrierStrength n hs hr
  have hgf : (multiLocusBarrierStrength n s r)⁻¹ = multiLocusGeneFlowFactor n s r :=
    inv_eq_of_mul_eq_one_left hmul
  have hexp : (Real.exp ((n : ℝ) * s / r))⁻¹ = Real.exp (-(n : ℝ) * s / r) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rwa [hgf, hexp] at hinv

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_continuous_genome_geneFlow_tendsto_exp {S R : ℝ}
    (hS : 0 ≤ S) (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ multiLocusGeneFlowFactor n (S / n) R) atTop (𝓝 (Real.exp (-S / R))) := by
  have hLow : ∀ᶠ n : ℕ in atTop,
      Real.exp (-S / R) ≤ multiLocusGeneFlowFactor n (S / n) R := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsn : 0 ≤ S / (n : ℝ) := div_nonneg hS (Nat.cast_nonneg n)
    have hge := barton_multilocus_geneFlow_ge_exp n hsn hR
    have harg : -(n : ℝ) * (S / (n : ℝ)) / R = -S / R := by
      field_simp [hn_ne]
    rwa [harg] at hge
  have hHigh : ∀ᶠ n : ℕ in atTop,
      multiLocusGeneFlowFactor n (S / n) R ≤ Real.exp (-S / (S / n + R)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsn : 0 ≤ S / (n : ℝ) := div_nonneg hS (Nat.cast_nonneg n)
    have hle := barton_multilocus_geneFlow_le_exp n hsn hR
    have harg : -(n : ℝ) * (S / (n : ℝ)) / (S / (n : ℝ) + R) = -S / (S / (n : ℝ) + R) := by
      field_simp [hn_ne]
    rwa [harg] at hle
  have hUpper : Tendsto (fun n : ℕ ↦ Real.exp (-S / (S / n + R))) atTop
      (𝓝 (Real.exp (-S / R))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ S / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ ↦ S / (n : ℝ) + R) atTop (𝓝 R) := by
      simpa using hdiv.add_const R
    have harg : Tendsto (fun n : ℕ ↦ -S / (S / (n : ℝ) + R)) atTop (𝓝 (-S / R)) :=
      tendsto_const_nhds.div hden hR.ne'
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hLow hHigh

/-- Source: barton1979_hybrid_zones, §§2–3. -/
theorem barton_continuous_genome_barrier_tendsto_exp {S R : ℝ}
    (hS : 0 ≤ S) (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ multiLocusBarrierStrength n (S / n) R) atTop (𝓝 (Real.exp (S / R))) := by
  have hLow : ∀ᶠ n : ℕ in atTop,
      Real.exp (S / (S / n + R)) ≤ multiLocusBarrierStrength n (S / n) R := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsn : 0 ≤ S / (n : ℝ) := div_nonneg hS (Nat.cast_nonneg n)
    have hge := barton_multilocus_barrierStrength_ge_exp n hsn hR
    have harg : (n : ℝ) * (S / (n : ℝ)) / (S / (n : ℝ) + R) = S / (S / (n : ℝ) + R) := by
      field_simp [hn_ne]
    rwa [harg] at hge
  have hHigh : ∀ᶠ n : ℕ in atTop,
      multiLocusBarrierStrength n (S / n) R ≤ Real.exp (S / R) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsn : 0 ≤ S / (n : ℝ) := div_nonneg hS (Nat.cast_nonneg n)
    have hle := barton_multilocus_barrierStrength_le_exp n hsn hR
    have harg : (n : ℝ) * (S / (n : ℝ)) / R = S / R := by
      field_simp [hn_ne]
    rwa [harg] at hle
  have hLower : Tendsto (fun n : ℕ ↦ Real.exp (S / (S / n + R))) atTop
      (𝓝 (Real.exp (S / R))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ S / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ ↦ S / (n : ℝ) + R) atTop (𝓝 R) := by
      simpa using hdiv.add_const R
    have harg : Tendsto (fun n : ℕ ↦ S / (S / (n : ℝ) + R)) atTop (𝓝 (S / R)) :=
      tendsto_const_nhds.div hden hR.ne'
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hLow hHigh

end MultiLocusExponentialBarrier

end Rhone.Dynamics.BartonCoupledBarrier
