/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.NeutralInformation
public import Rhone.MarkovChain.WrightFisher.WeakPathDomination

/-! # Information about diffusion-scaled fitness in exact generation histories -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.MarkovChain Rhone.Probability.Fisher Filter Topology Finset MeasureTheory Set
open scoped ENNReal

theorem wfWeak_pathFisher_rescaling {N : ℕ} (σ : ℝ) (m : ℕ) (i : Fin (N+1)) :
    FinChain.pathFisherInformation (fun t => wfSelectedChain N (t/N)) σ m i =
      FinChain.pathFisherInformation (wfSelectedChain N) (σ/N) m i / (N:ℝ)^2 := by
  unfold FinChain.pathFisherInformation fisherScore
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  let f s := (wfSelectedChain N s).finitePathMass m i ω
  have hd := FinChain.finitePathMass_differentiableAt (wfSelectedChain N) (σ/N)
    (fun a b => (hasDerivAt_wfSelectedRow N (σ/N) a b).differentiableAt) m i ω
  have h := hd.hasDerivAt.comp σ ((hasDerivAt_id σ).div_const (N:ℝ))
  have he : deriv (fun t : ℝ => f (t/N)) σ = deriv f (σ/N)*(1/N) := h.deriv
  change deriv (fun t => f (t/N)) σ ^ 2 / f (σ/N) = (deriv f (σ/N)^2/f (σ/N))/(N:ℝ)^2
  rw [he]
  ring

theorem wfWeak_pathFisher_le_clock {N : ℕ} (hN : 0 < N) (σ : ℝ) (m : ℕ) (i : Fin (N+1)) :
    FinChain.pathFisherInformation (fun t => wfSelectedChain N (t/N)) σ m i ≤ m/(4*(N:ℝ)) := by
  rw [wfWeak_pathFisher_rescaling,wf_pathFisherInformation]
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    _ ≤ ∑ _k ∈ range m, (N:ℝ)/4 := by
      apply sum_le_sum
      intro k _
      have h := (wfSelectedChain N (σ/N)).expectN_mono k
        (g := fun _ => (N:ℝ)/4)
        (f := fun j : Fin (N+1) => N*wfSelectedFrequency (σ/N) ((j:ℝ)/N)*(1-wfSelectedFrequency (σ/N) ((j:ℝ)/N)))
        (fun j => by
          have hs := sq_nonneg (wfSelectedFrequency (σ/N) ((j:ℝ)/N)-1/2)
          nlinarith only [mul_nonneg hn.le hs]) i
      simpa only [FinChain.expectN_const] using h
    _ = _ := by simp; field_simp

theorem wfWeak_pathFisher_zero_exact {N : ℕ} (hN : 0<N) (m : ℕ) (i : Fin (N+1)) :
    FinChain.pathFisherInformation (fun t => wfSelectedChain N (t/N)) 0 m i =
      (((i:ℕ):ℝ)/N)*(1-((i:ℕ):ℝ)/N)*(1-(1-1/(N:ℝ))^m) := by
  rw [wfWeak_pathFisher_rescaling,zero_div,wf_pathFisherInformation_zero_closedForm]
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

theorem wfWeak_lifetimeFisher_at_zero {N : ℕ} (hN : 0 < N) (i : Fin (N+1)) :
    Tendsto (fun m => FinChain.pathFisherInformation (fun t => wfSelectedChain N (t/N)) 0 m i)
      atTop (𝓝 ((((i:ℕ):ℝ)/N)*(1-((i:ℕ):ℝ)/N))) := by
  have h := (tendsto_wf_pathFisherInformation_zero N i).div_const ((N:ℝ)^2)
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : (i:ℝ)*(N-(i:ℝ))/(N:ℝ)^2 = (((i:ℕ):ℝ)/N)*(1-((i:ℕ):ℝ)/N) := by field_simp
  rw [he] at h
  exact h.congr (fun m => by rw [wfWeak_pathFisher_rescaling,zero_div])

private theorem selected_variance_bound (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    wfSelectedFrequency s x * (1-wfSelectedFrequency s x) ≤ Real.exp |s| * (x*(1-x)) := by
  let Z := wfSelectionNormalizer s x
  have hz : 0 < Z := wfSelectionNormalizer_pos s hx
  have hp : (1-wfSelectedFrequency s x)=(1-x)/Z := by
    unfold wfSelectedFrequency
    change 1-Real.exp s*x/Z=(1-x)/Z
    field_simp
    dsimp [Z,wfSelectionNormalizer]
    ring
  rw [hp]
  change (Real.exp s*x/Z)*((1-x)/Z) ≤ _
  rw [div_mul_div_comm]
  apply (div_le_iff₀ (mul_pos hz hz)).mpr
  have hw : Real.exp s ≤ Real.exp |s| *(Z*Z) := by
    rcases le_total 0 s with hs|hs
    · have he := Real.one_le_exp hs
      have hz1 : 1 ≤ Z := by dsimp [Z,wfSelectionNormalizer]; nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr he)]
      rw [abs_of_nonneg hs]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hz1 hz1)
    · have he := Real.exp_le_one_iff.mpr hs
      have hz1 : Real.exp s ≤ Z := by
        dsimp [Z,wfSelectionNormalizer]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr he)]
      rw [abs_of_nonpos hs,Real.exp_neg,← div_eq_inv_mul]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      exact mul_self_le_mul_self (Real.exp_pos _).le hz1
  calc
    _ = Real.exp s * (x*(1-x)) := by ring
    _ ≤ (Real.exp |s| *(Z*Z)) * (x*(1-x)) := mul_le_mul_of_nonneg_right hw (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
private theorem expectN_path_domination {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C D : FinChain S) (i : S) (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : C.pathLaw i ≤ ENNReal.ofReal c • D.pathLaw i)
    (V : S → ℝ) (hV : ∀ j, 0 ≤ V j) : C.expectN k V i ≤ c*D.expectN k V i := by
  have hi : Integrable (fun ω : ℕ → S => V (ω k)) (ENNReal.ofReal c • D.pathLaw i) :=
    (D.integrable_eval V k i).smul_measure ENNReal.ofReal_ne_top
  have hpos : 0 ≤ᵐ[ENNReal.ofReal c • D.pathLaw i] (fun ω : ℕ → S => V (ω k)) :=
    ae_of_all _ fun ω => hV (ω k)
  have h' : (∫ ω, V (ω k) ∂C.pathLaw i) ≤ ∫ ω, V (ω k) ∂(ENNReal.ofReal c • D.pathLaw i) :=
    integral_mono_measure h hpos hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul] at h'
  exact (C.integral_eval k V i).symm.le.trans (h'.trans_eq (congrArg (c*·) (D.integral_eval k V i)))

theorem wfWeak_pathFisher_lifetime_bound {N : ℕ} (hN : 0<N) (σ : ℝ) (m : ℕ) (i : Fin (N+1)) :
    FinChain.pathFisherInformation (fun t => wfSelectedChain N (t/N)) σ m i ≤
      Real.exp (max σ 0-σ*wfGridShare i) * Real.exp |σ/N| *
      (wfGridShare i*(1-wfGridShare i)) := by
  let s := σ/(N:ℝ)
  let c := Real.exp (max σ 0-σ*wfGridShare i)
  let d := Real.exp |s|
  let V (j : Fin (N+1)) := (N:ℝ)*wfGridShare j*(1-wfGridShare j)
  let W (j : Fin (N+1)) := (N:ℝ)*wfSelectedFrequency s (wfGridShare j)*(1-wfSelectedFrequency s (wfGridShare j))
  let C := wfSelectedChain N s
  let D := wfChain N
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hV (j) : 0 ≤ V j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wfGridShare_mem hN j).1)
    (sub_nonneg.mpr (wfGridShare_mem hN j).2)
  have hstep (k : ℕ) : C.expectN k W i ≤ (c*d)*D.expectN k V i := by
    have h1 : C.expectN k W i ≤ C.expectN k (d • V) i := by
      apply C.expectN_mono
      intro j
      have h := mul_le_mul_of_nonneg_left (selected_variance_bound s (wfGridShare_mem hN j)) (Nat.cast_nonneg N)
      change (N:ℝ)*wfSelectedFrequency s (wfGridShare j)*(1-wfSelectedFrequency s (wfGridShare j)) ≤ d*V j
      dsimp [V,d]
      linarith only [h]
    rw [FinChain.expectN_smul] at h1
    have h2 : C.expectN k V i ≤ c*D.expectN k V i :=
      expectN_path_domination C D i k hc (wfWeak_pathLaw_le_from_start hN σ i) V hV
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hd).trans_eq (by ring))
  have hzero : wfSelectedChain N 0 = D := by
    unfold D wfSelectedChain wfChain CountKernel.toFinChain
    congr 1
    funext x y
    exact wfSelectedRow_zero N x y
  have hmass : (∑ k ∈ range m, D.expectN k V i) ≤ (i:ℝ)*(N-(i:ℝ)) := by
    have h := wf_pathFisherInformation_zero_le N m i
    rw [wf_pathFisherInformation,hzero] at h
    simpa [V,wfGridShare,wfSelectedFrequency,wfSelectionNormalizer] using h
  rw [wfWeak_pathFisher_rescaling,wf_pathFisherInformation]
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  change (∑ k ∈ range m, C.expectN k W i) ≤ (c*d*(wfGridShare i*(1-wfGridShare i)))*(N:ℝ)^2
  calc
    _ ≤ ∑ k ∈ range m, (c*d)*D.expectN k V i := sum_le_sum (fun k _ => hstep k)
    _ = (c*d)*∑ k ∈ range m, D.expectN k V i := (mul_sum ..).symm
    _ ≤ (c*d)*((i:ℝ)*(N-(i:ℝ))) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hc hd)
    _ = _ := by unfold wfGridShare; field_simp

end Rhone.Statistics
