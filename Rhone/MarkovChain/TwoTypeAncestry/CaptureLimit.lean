/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CaptureDraws

/-! # Limits for conditional joint mergers on a fixed positive count word -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeCapture

open Filter Finset MeasureTheory
open scoped Topology

variable {m b : ℕ} {h : Fin (m + 1) → ℕ} (hh : ∀ t, 0 < h t)
  (N : ℕ → ℕ) (l : ℕ → Fin (m + 1) → ℕ)
  (hN : ∀ k, 0 < N k) (hl : ∀ k t, 0 < l k t)
  (pL pH : ℕ → Fin (m + 1) → unitInterval)

theorem tendsto_choiceLaw_exactMerger (hFounder : h (Fin.last m) = 1)
    (hNtop : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hltop : ∀ t, Tendsto (fun k => (l k t : ℝ)) atTop atTop)
    (p : Fin (m + 1) → ℝ)
    (hLow : ∀ t, Tendsto (fun k => (pL k t : ℝ)) atTop (𝓝 (p t)))
    (hHigh : ∀ t, 0 < t.val → Tendsto (fun k => (pH k t : ℝ)) atTop (𝓝 1))
    (S : Finset (Fin b)) {a d : Fin b} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    Tendsto (fun k => (choiceLaw (b := b) (hN k) (hl k) hh (pL k) (pH k)).real
      {ω | ∀ i j, (finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
          (quietTable ω) i = finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
          (quietTable ω) j) ↔ i = j ∨ (i ∈ S ∧ j ∈ S)}) atTop
      (𝓝 (∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 - p t) else ∏ t, (1 - p t))) := by
  classical
  let f (k : ℕ) := (choiceLaw (b := b) (hN k) (hl k) hh (pL k) (pH k)).real
    {ω | ∀ i j, (finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
        (quietTable ω) i = finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
        (quietTable ω) j) ↔ i = j ∨ (i ∈ S ∧ j ∈ S)}
  let g (k : ℕ) := ∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 - (pL k t : ℝ))
    else ∏ t, (1 - (pL k t : ℝ))
  let E (k : ℕ) := (∑ t : Fin (m + 1), (b : ℝ) ^ 2 * (l k t : ℝ)⁻¹) +
    (∑ t : Fin (m + 1), if t.val = 0 then 0 else (b : ℝ) * (1 - (pH k t : ℝ))) +
    (b : ℝ) ^ 2 * (N k : ℝ)⁻¹
  have hE : Tendsto E atTop (𝓝 0) := by
    have hleft : Tendsto (fun k => ∑ t : Fin (m + 1), (b : ℝ) ^ 2 * (l k t : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum univ (fun (t : Fin (m + 1)) _ =>
        ((hltop t).inv_tendsto_atTop).const_mul ((b : ℝ) ^ 2))
    have hmiddle (t : Fin (m + 1)) :
        Tendsto (fun k => if t.val = 0 then 0 else (b : ℝ) * (1 - (pH k t : ℝ)))
          atTop (𝓝 0) := by
      by_cases ht : t.val = 0
      · simp [ht]
      · have he := (tendsto_const_nhds (x := (1 : ℝ))).sub (hHigh t (Nat.pos_of_ne_zero ht))
        simpa only [ite_eq_right ht, sub_self, mul_zero] using he.const_mul (b : ℝ)
    have hmid : Tendsto (fun k => ∑ t : Fin (m + 1),
        if t.val = 0 then 0 else (b : ℝ) * (1 - (pH k t : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum univ (fun t _ => hmiddle t)
    simpa [E] using (hleft.add hmid).add (hNtop.inv_tendsto_atTop.const_mul ((b : ℝ) ^ 2))
  have hsurvive : Tendsto (fun k => ∏ t, (1 - (pL k t : ℝ))) atTop
      (𝓝 (∏ t, (1 - p t))) :=
    tendsto_finsetProd univ fun t _ => (tendsto_const_nhds (x := (1 : ℝ))).sub (hLow t)
  have hg : Tendsto g atTop
      (𝓝 (∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 - p t) else ∏ t, (1 - p t))) := by
    unfold g
    refine tendsto_finsetProd univ fun i _ => ?_
    by_cases hi : i ∈ S
    · simpa only [ite_eq_left hi] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurvive
    · simpa only [ite_eq_right hi] using hsurvive
  have herr : Tendsto (fun k => |f k - g k|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun k => choiceLaw_exactMerger_diff_le
        (hN k) (hl k) hh (pL k) (pH k) hFounder S ha hd had) hE
  have hdiff : Tendsto (fun k => f k - g k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using herr)
  simpa only [zero_add, sub_add_cancel, f] using hdiff.add hg

end Rhone.MarkovChain.TwoTypeCapture
