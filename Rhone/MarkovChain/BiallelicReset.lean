module

public import Rhone.MarkovChain.Biallelic.TwoState
public import Rhone.MarkovChain.WrightFisher
public import Rhone.Dynamics.MutationModels
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Biallelic reset -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.BiallelicReset
open Finset Biallelic
open Rhone.Dynamics.MutationModels

def transition (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1-u,u], ![v,1-v]]

def equilibrium (u v : ℝ) : Fin 2 → ℝ :=
  if u+v = 0 then ![1,0] else piOf u v

theorem equilibrium_probability (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ i, 0 ≤ equilibrium u v i) ∧ ∑ i, equilibrium u v i = 1 := by
  by_cases h : u+v = 0
  · constructor
    · intro i
      fin_cases i <;> norm_num [equilibrium,h]
    · norm_num [equilibrium,h,Fin.sum_univ_two]
  · have hpos : 0 < u+v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
    constructor
    · intro i
      fin_cases i
      · exact (by simpa [equilibrium,h,piOf] using div_nonneg hv hpos.le)
      · exact (by simpa [equilibrium,h,piOf] using div_nonneg hu hpos.le)
    · simpa [equilibrium,h] using sum_piOf h

theorem rate_is_reset (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsPIM (2*(u+v)) (equilibrium u v) (rate2 u v) := by
  by_cases h : u+v = 0
  · have hu' : u=0 := by linarith
    have hv' : v=0 := by linarith
    subst u
    subst v
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [rate2,pimGen]
  · simpa [equilibrium,h,thetaOf] using biallelic_is_pim (F := ℝ) (by norm_num) h

theorem transition_eq_reset (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    transition u v = pimTransition (u+v) (equilibrium u v) := by
  ext i j
  have hh := congrFun (congrFun (rate_is_reset u v hu hv) i) j
  simp only [pimGen] at hh
  fin_cases i <;> fin_cases j <;>
    simp [transition,rate2,pimTransition] at hh ⊢ <;> linarith

theorem transition_has_redraw_iff (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ r : Set.Icc (0:ℝ) 1, ∃ π : Fin 2 → ℝ, (∀ j, 0 ≤ π j) ∧
      (∑ j, π j = 1) ∧ transition u v = pimTransition r π) ↔ u+v ≤ 1 := by
  constructor
  · rintro ⟨r,π,_,hπ,H⟩
    have h01 := congrFun (congrFun H 0) 1
    have h10 := congrFun (congrFun H 1) 0
    simp [transition,pimTransition] at h01 h10
    rw [Fin.sum_univ_two] at hπ
    have hsum : u+v = (r:ℝ) := by nlinarith
    exact hsum ▸ r.2.2
  · intro h
    exact ⟨⟨u+v,add_nonneg hu hv,h⟩,equilibrium u v,
      (equilibrium_probability u v hu hv).1,(equilibrium_probability u v hu hv).2,
      transition_eq_reset u v hu hv⟩

theorem transition_has_finite_poisson_redraw_iff (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ rate : ℝ, 0 ≤ rate ∧ ∃ π : Fin 2 → ℝ, (∀ j, 0 ≤ π j) ∧
      (∑ j, π j = 1) ∧ transition u v = pimTransition (1-Real.exp (-rate)) π) ↔ u+v < 1 := by
  constructor
  · rintro ⟨r,_,π,_,hπ,H⟩
    have h01 := congrFun (congrFun H 0) 1
    have h10 := congrFun (congrFun H 1) 0
    simp [transition,pimTransition] at h01 h10
    rw [Fin.sum_univ_two] at hπ
    have hsum : u+v = 1-Real.exp (-r) := by nlinarith
    linarith [Real.exp_pos (-r)]
  · intro h
    have hs : 0 < 1-(u+v) := by linarith
    have hl : 1-(u+v) ≤ 1 := by linarith
    refine ⟨-Real.log (1-(u+v)),neg_nonneg.mpr (Real.log_nonpos hs.le hl),equilibrium u v,
      (equilibrium_probability u v hu hv).1,(equilibrium_probability u v hu hv).2,?_⟩
    rw [neg_neg, Real.exp_log hs, sub_sub_cancel]
    exact transition_eq_reset u v hu hv

def redrawMatrix (r : ℝ) (π : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pimTransition r π

theorem pim_composition (π : Fin 2 → ℝ) (hπ : ∑ i, π i = 1) (a b : ℝ) :
    redrawMatrix (1-a) π * redrawMatrix (1-b) π = redrawMatrix (1-a*b) π := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [redrawMatrix]
  have h (k : Fin 2) : pimTransition (1-a) π i k =
      a*(if i=k then 1 else 0)+(1-a)*π k := by simp [pimTransition]
  simp only [h, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  have hd : (∑ k, (if i=k then 1 else 0) * pimTransition (1-b) π k j) =
      pimTransition (1-b) π i j := by simp [ite_mul]
  rw [hd,pim_stationary _ π hπ]
  by_cases hij : i=j
  · simp [pimTransition,hij]; ring
  · simp [pimTransition,hij]; ring

theorem poisson_redraw_semigroup (rate : ℝ) (π : Fin 2 → ℝ) (hπ : ∑ j, π j = 1) (s t : ℝ) :
    redrawMatrix (1-Real.exp (-rate*s)) π * redrawMatrix (1-Real.exp (-rate*t)) π =
      redrawMatrix (1-Real.exp (-rate*(s+t))) π := by
  rw [pim_composition π hπ, mul_add, Real.exp_add]

theorem poisson_redraw_stochastic (rate t : ℝ) (hr : 0 ≤ rate) (ht : 0 ≤ t)
    (π : Fin 2 → ℝ) (hπ0 : ∀ j, 0 ≤ π j) (hπ : ∑ j, π j = 1) :
    (∀ i j, 0 ≤ pimTransition (1-Real.exp (-rate*t)) π i j) ∧
      (∀ i, ∑ j, pimTransition (1-Real.exp (-rate*t)) π i j = 1) := by
  have harg : -rate*t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
  have he : Real.exp (-rate*t) ≤ 1 := Real.exp_le_one_iff.mpr harg
  exact pim_markov _ π hπ0 hπ (sub_nonneg.mpr he) (by linarith [Real.exp_pos (-rate*t)])

theorem poisson_redraw_generator (rate : ℝ) (π : Fin 2 → ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => pimTransition (1-Real.exp (-rate*t)) π i j)
      (pimGen (2*rate) π i j) 0 := by
  have hj : HasDerivAt (fun t : ℝ => -rate*t) (-rate) 0 :=
    (hasDerivAt_id (0:ℝ)).const_mul (-rate) |>.congr_deriv (by ring)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-rate*t)) (-rate) 0 := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul] using
      (Real.hasDerivAt_exp (-rate*0)).comp 0 hj
  have hd := (he.mul_const (if i=j then (1:ℝ) else 0)).add
    ((he.const_sub 1).mul_const (π j))
  have hf : (fun t : ℝ => pimTransition (1-Real.exp (-rate*t)) π i j) =
      fun t => Real.exp (-rate*t)*(if i=j then (1:ℝ) else 0) +
        (1-Real.exp (-rate*t))*π j := by
    funext t
    unfold pimTransition
    ring
  rw [hf]
  convert hd using 1
  unfold pimGen
  ring

def wfMutationRow (copies : ℕ) (p u v : ℝ) (j : ℕ) : ℝ :=
  binomRow copies (p*transition u v 0 0+(1-p)*transition u v 1 0) j

theorem wfMutationRow_eq_redraw (copies : ℕ) (p u v : ℝ) (j : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wfMutationRow copies p u v j =
      binomRow copies ((1-(u+v))*p+(u+v)*equilibrium u v 0) j := by
  unfold wfMutationRow
  rw [transition_eq_reset u v hu hv]
  congr 1
  simp [pimTransition]
  ring

theorem diploidMutationRow_eq_redraw (adults : ℕ) (p u v : ℝ) (j : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wfMutationRow (2*adults) p u v j =
      binomRow (2*adults) ((1-(u+v))*p+(u+v)*equilibrium u v 0) j :=
  wfMutationRow_eq_redraw (2*adults) p u v j hu hv

end Rhone.MarkovChain.BiallelicReset
