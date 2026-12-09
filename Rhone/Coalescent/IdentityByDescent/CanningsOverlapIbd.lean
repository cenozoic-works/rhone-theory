/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IdentityByDescent.CanningsPartialReplacementIbd
public import Rhone.MarkovChain.Trajectory

/-! # Founder identity recursion for overlapping Cannings generations -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsOverlapIbd

open Finset MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.EffectiveSize
open Rhone.MarkovChain.GlobalPartialReplacement

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem overlap_ibd_one_step {M B : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (hB : B ≤ M) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) hB).expect (distinctCopyIbd M) g =
      EffectiveSpectrum.prC M B + (1 - EffectiveSpectrum.prC M B) * distinctCopyIbd M g :=
  physicalFounderChain_expect_ibd hM hB g

theorem overlap_ibd_expectN_nonidentity {M B : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (hB : B ≤ M) (t : ℕ) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) hB).expectN t
        (fun h => 1 - distinctCopyIbd M h) g =
      (1 - EffectiveSpectrum.prC M B) ^ t * (1 - distinctCopyIbd M g) := by
  let C : FinChain (Fin M → A) := physicalFounderChain (by omega : 0 < M) hB
  let f : (Fin M → A) → ℝ := fun h => 1 - distinctCopyIbd M h
  have he : C.expect f = (1 - EffectiveSpectrum.prC M B) • f := by
    funext h
    change C.expect ((fun _ => 1) - distinctCopyIbd M) h =
      (1 - EffectiveSpectrum.prC M B) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const,
      physicalFounderChain_expect_ibd hM hB h]
    dsimp only [f]
    ring
  change C.expectN t f g = _
  induction t with
  | zero => simp [f]
  | succ t ih =>
    rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply, smul_eq_mul,
      ih, pow_succ']
    ring

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem overlap_ibd_expectN {M B : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (hB : B ≤ M) (t : ℕ) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) hB).expectN t (distinctCopyIbd M) g =
      1 - (1 - EffectiveSpectrum.prC M B) ^ t * (1 - distinctCopyIbd M g) := by
  have h := overlap_ibd_expectN_nonidentity hM hB t g
  change (physicalFounderChain (by omega : 0 < M) hB).expectN t
    ((fun _ => 1) - distinctCopyIbd M) g = _ at h
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at h
  linarith

theorem overlap_ibd_from_distinct_founders {M B : ℕ} (hM : 2 ≤ M) (hB : B ≤ M) (t : ℕ) :
    (physicalFounderChain (A := Fin M) (by omega : 0 < M) hB).expectN t
        (distinctCopyIbd M) id =
      1 - (1 - EffectiveSpectrum.prC M B) ^ t := by
  have hid : distinctCopyIbd M (id : Fin M → Fin M) = 0 := by
    unfold distinctCopyIbd
    apply sum_eq_zero
    intro ab _
    by_cases h : ab.1 = ab.2 <;> simp [h]
  rw [overlap_ibd_expectN hM hB t id, hid]
  ring

theorem overlap_ibd_integral {M B : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace (Fin M → A)] [DiscreteMeasurableSpace (Fin M → A)]
    (hM : 2 ≤ M) (hB : B ≤ M) (t : ℕ) (g : Fin M → A) :
    ∫ ω, distinctCopyIbd M (ω t)
        ∂(physicalFounderChain (by omega : 0 < M) hB).pathLaw g =
      1 - (1 - EffectiveSpectrum.prC M B) ^ t * (1 - distinctCopyIbd M g) := by
  rw [FinChain.integral_eval, overlap_ibd_expectN hM hB t g]

theorem overlap_ibd_wf_endpoint {M : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) (le_refl M)).expect (distinctCopyIbd M) g =
      1 / (M : ℝ) + (1 - 1 / (M : ℝ)) * distinctCopyIbd M g := by
  rw [overlap_ibd_one_step hM (le_refl M) g, ← pair_clock hM (le_refl M),
    (partialReplacement_pairClock_endpoints hM).1]

theorem overlap_ibd_moran_endpoint {M : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) (show 1 ≤ M by omega)).expect
        (distinctCopyIbd M) g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * distinctCopyIbd M g := by
  rw [overlap_ibd_one_step hM (show 1 ≤ M by omega) g,
    ← pair_clock hM (show 1 ≤ M by omega),
    (partialReplacement_pairClock_endpoints hM).2]

theorem overlap_trajectory_M4_B2 :
    EffectiveSpectrum.prC 4 2 = 5 / 24 ∧
      (physicalFounderChain (A := Fin 4) (by decide) (by decide : 2 ≤ 4)).expectN 1
          (distinctCopyIbd 4) id = 5 / 24 ∧
      (physicalFounderChain (A := Fin 4) (by decide) (by decide : 2 ≤ 4)).expectN 2
          (distinctCopyIbd 4) id = 215 / 576 ∧
      (physicalFounderChain (A := Fin 4) (by decide) (by decide : 2 ≤ 4)).expectN 3
          (distinctCopyIbd 4) id = 6965 / 13824 := by
  have hc : EffectiveSpectrum.prC 4 2 = 5 / 24 := by
    unfold EffectiveSpectrum.prC
    norm_num
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [overlap_ibd_from_distinct_founders (by decide) (by decide) 1, hc]
    norm_num
  · rw [overlap_ibd_from_distinct_founders (by decide) (by decide) 2, hc]
    norm_num
  · rw [overlap_ibd_from_distinct_founders (by decide) (by decide) 3, hc]
    norm_num

end Rhone.Coalescent.CanningsOverlapIbd
