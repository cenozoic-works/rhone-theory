/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.MarkovChain.Trajectory

/-! # Founder-label identity through the neutral Cannings count history -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.EffectiveSize

open Finset MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.EffectiveSize

variable {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

def founderLabelChain (M : CanningsModel N Ω) : FinChain (Fin N → A) where
  P g h := ∑ ω, if M.offspringLabel g ω = h then M.w ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by
    split_ifs
    · exact M.w_nonneg ω
    · exact le_rfl
  row_sum g := by
    rw [sum_comm]
    simpa using M.sum_w

theorem founderLabelChain_expect (M : CanningsModel N Ω) (f : (Fin N → A) → ℝ) (g : Fin N → A) :
    (founderLabelChain M).expect f g = ∑ ω, M.w ω * f (M.offspringLabel g ω) := by
  rw [FinChain.expect_apply]
  simp only [founderLabelChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem founderLabelChain_expect_ibd (M : CanningsModel N Ω) (hN : 2 ≤ N) (g : Fin N → A) :
    (founderLabelChain M).expect (distinctCopyIbd N) g =
      M.pairCoalProb + (1 - M.pairCoalProb) * distinctCopyIbd N g := by
  rw [founderLabelChain_expect]
  exact M.offspringDistinctIbd_eq_pairCoalProb hN g

theorem founderLabelChain_expectN_nonidentity (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (t : ℕ) (g : Fin N → A) :
    (founderLabelChain M).expectN t (fun h => 1 - distinctCopyIbd N h) g =
      (1 - M.pairCoalProb) ^ t * (1 - distinctCopyIbd N g) := by
  let C : FinChain (Fin N → A) := founderLabelChain M
  let f : (Fin N → A) → ℝ := fun h => 1 - distinctCopyIbd N h
  have he : C.expect f = (1 - M.pairCoalProb) • f := by
    funext h
    change C.expect ((fun _ => 1) - distinctCopyIbd N) h = (1 - M.pairCoalProb) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const,
      founderLabelChain_expect_ibd M hN]
    unfold f
    ring
  change C.expectN t f g = _
  induction t with
  | zero => simp [f]
  | succ t ih =>
    rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply,
      smul_eq_mul, ih, pow_succ']
    ring

theorem founderLabelChain_expectN_ibd (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (t : ℕ) (g : Fin N → A) :
    (founderLabelChain M).expectN t (distinctCopyIbd N) g =
      1 - (1 - M.pairCoalProb) ^ t * (1 - distinctCopyIbd N g) := by
  have h := founderLabelChain_expectN_nonidentity M hN t g
  change (founderLabelChain M).expectN t ((fun _ => 1) - distinctCopyIbd N) g = _ at h
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at h
  linarith

theorem founderLabelChain_integral_ibd [MeasurableSpace (Fin N → A)]
    [DiscreteMeasurableSpace (Fin N → A)] (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (t : ℕ) (g : Fin N → A) :
    ∫ ω, distinctCopyIbd N (ω t) ∂(founderLabelChain M).pathLaw g =
      1 - (1 - M.pairCoalProb) ^ t * (1 - distinctCopyIbd N g) := by
  rw [FinChain.integral_eval, founderLabelChain_expectN_ibd M hN]

end Rhone.Coalescent.EffectiveSize
