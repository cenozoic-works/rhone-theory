/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMTypedContinuation
public import Rhone.Coalescent.ARG.TwoLocusArgExposureTransport

/-! # The exposure potential solves the typed contrast before either MRCA -/

@[expose] public section
namespace Rhone.MarkovChain.RateChain

open Finset MeasureTheory Filter
open scoped ENNReal

theorem laplace_congr_on_closed {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : RateChain S) {c d : S → ℝ} (hc : ∀ y, 0 ≤ c y) (hd : ∀ y, 0 ≤ d y)
    {Z : Finset S} (hZ : C.jumpChain.IsClosedSet Z) (he : ∀ y ∈ Z, c y = d y)
    {x : S} (hx : x ∈ Z) :
    C.laplace c x = C.laplace d x := by
  let V (e : S → ℝ) n y :=
    ∫⁻ ω, ∏ k ∈ range n, ENNReal.ofReal (C.holdFactor e (ω k)) ∂C.jumpChain.pathLaw y
  have hs (n : ℕ) : ∀ y ∈ Z, V c n y = V d n y := by
    induction n with
    | zero => intro y _; simp [V]
    | succ n ih =>
      intro y hy
      unfold V
      rw [C.jumpChain.lintegral_prod_succ (fun z => ENNReal.ofReal (C.holdFactor c z)) y n,
        C.jumpChain.lintegral_prod_succ (fun z => ENNReal.ofReal (C.holdFactor d z)) y n]
      have hf : C.holdFactor c y = C.holdFactor d y := by simp [holdFactor, he y hy]
      rw [hf]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ Z
      · exact congrArg (ENNReal.ofReal (C.jumpChain.P y z) * ·) (ih z hz)
      · rw [hZ y hy z hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
  have h1 := C.tendsto_lintegral_discountUpTo c x
  have h2 := C.tendsto_lintegral_discountUpTo d x
  simp only [C.lintegral_discountUpTo hc x] at h1
  simp only [C.lintegral_discountUpTo hd x] at h2
  change Tendsto (fun n => (V c n x).toReal) atTop _ at h1
  change Tendsto (fun n => (V d n x).toReal) atTop _ at h2
  have ht : (fun n => (V c n x).toReal) = fun n => (V d n x).toReal :=
    funext fun n => congrArg ENNReal.toReal (hs n x hx)
  rw [ht] at h1
  exact tendsto_nhds_unique h1 h2

end Rhone.MarkovChain.RateChain

namespace Rhone.Coalescent.IntervalCounts

open Finset MarkovChain

theorem branchExposurePotential_after_left_MRCA (ρ : ℝ) (hρ : 0 ≤ ρ)
    {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 < θB) (x : CountBox 3)
    (ha : (boxVal x).1 + (boxVal x).2.2 ≤ 1)
    (hb : (boxVal x).2.1 + (boxVal x).2.2 ≤ 3) :
    branchExposurePotential ρ hρ 3 θA θB (boxVal x) =
      marginalContrastContinuation θB ((boxVal x).2.1 + (boxVal x).2.2) := by
  classical
  let C := countChain ρ hρ 3
  let Z := univ.filter (fun k : CountBox 3 => countCost 1 0 (boxVal k) = 0)
  have hZ : C.jumpChain.IsClosedSet Z :=
    countChain_isClosedSet_cost ρ hρ zero_le_one le_rfl
  have hx : x ∈ Z := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp [countCost, show ¬ 2 ≤ (boxVal x).1 + (boxVal x).2.2 by omega]
  let d := fun k : CountBox 3 => marginalContrastCost θB ((boxVal k).2.1 + (boxVal k).2.2)
  have hd : ∀ k, 0 ≤ d k := by
    intro k
    unfold d marginalContrastCost
    split_ifs <;> positivity
  have he (k : CountBox 3) (hk : k ∈ Z) : branchExposureCost θA θB (boxVal k) = d k := by
    simp only [Z, mem_filter, mem_univ, true_and, countCost, ite_self, add_zero] at hk
    have hleft : ¬ 2 ≤ (boxVal k).1 + (boxVal k).2.2 := by
      intro h
      simp [h] at hk
    simp [branchExposureCost, d, marginalContrastCost, hleft]
  rw [branchExposurePotential, boxExt_boxVal,
    C.laplace_congr_on_closed (fun k => branchExposureCost_nonneg hθA hθB.le _) hd hZ he hx]
  exact countChain_laplace_marginalB_contrast ρ hρ hθB x (by omega) hb hb

end Rhone.Coalescent.IntervalCounts

namespace Rhone.Coalescent.TypedAncestralChain

open TwoLocusGenealogy IntervalCounts

theorem triplePIMContrast_active_eq_countPotential {θA θB ρ : ℝ} (hρ : 0 ≤ ρ)
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) {L : Finset (Lin 3)} (hL : WF L)
    (hA : 2 ≤ na L) (hB : 2 ≤ nb L) (x : CountBox 3) (hx : boxVal x = astCounts L)
    (ha : na L ≤ 3) (hb : nb L ≤ 3) :
    let ψ := branchExposurePotential ρ hρ 3 θA θB
    triplePIMContrastStep θA θB ρ (fun M => ψ (astCounts M)) L =
      dtot θA θB ρ L * ψ (astCounts L) := by
  intro ψ
  have ha' : (boxVal x).1 + (boxVal x).2.2 ≤ 3 := by rwa [hx, ← na_eq_astCounts]
  have hb' : (boxVal x).2.1 + (boxVal x).2.2 ≤ 3 := by rwa [hx, ← nb_eq_astCounts]
  have he := branchExposurePotential_equation ρ hρ hθA hθB x ha' hb'
  rw [hx, branchExposureCost, ← na_eq_astCounts, ← nb_eq_astCounts, marginalContrastCost,
    marginalContrastCost, ite_eq_left hA, ite_eq_left hB] at he
  have hs := triplePIMContrast_firstEvent_eq_ARG (θA := θA) (θB := θB) hρ ψ hL hA hB
  rw [show countGen ρ ψ (astCounts L) =
      (θA * (na L : ℝ) / 2 + θB * (nb L : ℝ) / 2) * ψ (astCounts L) from he,
    sub_self] at hs
  linarith

theorem triplePIMContrast_after_left_MRCA_eq_countPotential {θA θB ρ : ℝ}
    (hρ : 0 ≤ ρ) (hθA : 0 ≤ θA) (hθB : 0 < θB) {L : Finset (Lin 3)} (hL : WF L)
    (hA : ∀ p ∈ carA L, p.1 = Finset.univ) (hB : coverB L = Finset.univ ∨ carB L = ∅)
    (x : CountBox 3) (hx : boxVal x = astCounts L) (ha : na L ≤ 1) (hb : nb L ≤ 3) :
    triplePIMContrastStep θA θB ρ (fun M => marginalContrastContinuation θB (nb M)) L =
      dtot θA θB ρ L * branchExposurePotential ρ hρ 3 θA θB (astCounts L) := by
  have ha' : (boxVal x).1 + (boxVal x).2.2 ≤ 1 := by rwa [hx, ← na_eq_astCounts]
  have hb' : (boxVal x).2.1 + (boxVal x).2.2 ≤ 3 := by rwa [hx, ← nb_eq_astCounts]
  rw [← hx, branchExposurePotential_after_left_MRCA ρ hρ hθA hθB x ha' hb', hx, ← nb_eq_astCounts]
  exact triplePIMContrast_after_left_MRCA hρ hθB.le hL hA hB hb

theorem triplePIMContrast_fullState_eq_countPotential {θA θB ρ : ℝ} (hρ : 0 ≤ ρ)
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) :
    let ψ := branchExposurePotential ρ hρ 3 θA θB
    triplePIMContrastStep θA θB ρ (fun M => ψ (astCounts M)) (fullState 3) =
      dtot θA θB ρ (fullState 3) * ψ (0,0,3) := by
  intro ψ
  have he : astCounts (fullState 3) = (0,0,3) := by decide
  have hs := triplePIMContrast_active_eq_countPotential hρ hθA hθB fullState_wf
    (by decide) (by decide) (0,0,3) (by decide) (by decide) (by decide)
  rw [he] at hs
  exact hs

end Rhone.Coalescent.TypedAncestralChain
