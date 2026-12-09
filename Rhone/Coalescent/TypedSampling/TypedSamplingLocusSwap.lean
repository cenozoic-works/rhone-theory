/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMLocusExchange
public import Rhone.Coalescent.TypedAncestralChain.Link
public import Rhone.Coalescent.TwoLocusSampling

/-! # Exchanging the loci in the finite typed sampling recursion -/

@[expose] public section

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

variable {n KA KB : ℕ}
variable {a b ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}

private def swapTyped (s : TSt n KA KB) : TSt n KB KA :=
  (swapLoci s.1, s.2.2, s.2.1)

private theorem dtot_swap (s : TSt n KA KB) :
    dtot b a ρ (swapTyped s).1 = dtot a b ρ s.1 := by
  unfold dtot na nb tt swapTyped
  rw [carA_swapLoci, carB_swapLoci, carC_swapLoci]
  simp only [swapLoci, Finset.card_map]
  ring

private theorem stepT_swap (s : TSt n KA KB) (g : TSt n KB KA → ℝ) :
    stepT b a ρ πB πA g (swapTyped s) =
      stepT a b ρ πA πB (fun t => g (swapTyped t)) s := by
  classical
  unfold stepT swapTyped
  simp only [carA_swapLoci, carB_swapLoci, carC_swapLoci]
  simp only [swapLoci, Finset.sum_map]
  simp only [← Finset.map_erase, Finset.sum_map]
  simp only [swapLin, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  have hc (p q : Lin n) := swapLoci_coal s.1 p q
  have ha (p : Lin n) := swapLoci_mutA s.1 p
  have hb (p : Lin n) := swapLoci_mutB s.1 p
  have hr (p : Lin n) := swapLoci_rec s.1 p
  simp only [swapLoci, swapLin] at hc ha hb hr
  simp only [hc, ha, hb, hr, Prod.swap]
  ac_rfl

private theorem hitNT_swap (σA : Fin n → Fin KA) (σB : Fin n → Fin KB)
    (N : ℕ) (s : TSt n KA KB) :
    hitNT σB σA b a ρ πB πA N (swapTyped s) = hitNT σA σB a b ρ πA πB N s := by
  classical
  have hEmpty (s : TSt n KA KB) : (swapTyped s).1 = ∅ ↔ s.1 = ∅ := by
    simp [swapTyped, swapLoci]
  have hFits (s : TSt n KA KB) : Fits σB σA (swapTyped s) ↔ Fits σA σB s := by
    simp [Fits, swapTyped, and_comm]
  induction N generalizing s with
  | zero =>
    simp only [hitNT_zero, hEmpty, hFits]
  | succ k ih =>
    simp only [hitNT, dtot_swap, hEmpty, hFits]
    have he : (fun t => hitNT σB σA b a ρ πB πA k (swapTyped t)) =
        hitNT σA σB a b ρ πA πB k := funext ih
    rw [stepT_swap, he]

theorem qProb_cSample_swap (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (σA : Fin n → Fin KA) (σB : Fin n → Fin KB) :
    qProb a b ρ πA πB (cSample σA σB) = qProb b a ρ πB πA (cSample σB σA) := by
  have hInit : swapTyped (initT n KA KB) = initT n KB KA := by
    have he : swapLoci (fullState n) = fullState n := by
      ext p
      cases p
      simp [swapLoci, swapLin, mem_fullState, Prod.swap, and_comm]
    simp [swapTyped, initT, he]
  have hfit (N : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
      {K L : ℕ} (θ : Fin K → ℝ) (φ : Fin L → ℝ)
      (σ : Fin n → Fin K) (τ : Fin n → Fin L) :
      fitN c d ρ θ φ N (cSample σ τ) = hitNT σ τ c d ρ θ φ N (initT n K L) := by
    rw [hitNT_eq hc hd hρ N initT_wft, ite_eq_left initT_fits]
    change _ = hitN σ τ c d ρ θ φ N (fullState n)
    rw [hitN_eq_fitN N fullState_wf fullState_clean, cfg_fullState]
  unfold qProb
  simp only [hfit _ a b ha hb, hfit _ b a hb ha]
  congr 1
  funext N
  rw [← hInit, hitNT_swap]

end Rhone.Coalescent.TypedAncestralChain
