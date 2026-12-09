/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CaptureLimit
public import Rhone.MarkovChain.TwoTypeAncestry.ParentCapture

/-! # The fixed-path joint merger at the selected two-type model parameters -/

@[expose] public section

namespace Rhone.MarkovChain

private theorem div_add_mem_unitInterval {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (x + y) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg hx (add_nonneg hx hy), ?_⟩
  rcases (add_nonneg hx hy).eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_one hp).2 (le_add_of_nonneg_right hy)

theorem highParentGivenLow_mem_unitInterval {N j : ℕ} {w ρ ε : ℝ}
    (hj : j ≤ N) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    highParentGivenLow N w ρ ε j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := highParentFraction_mem_Icc hj hw
  unfold highParentGivenLow
  exact div_add_mem_unitInterval (mul_nonneg h₀ (sub_nonneg.2 hρ.2))
    (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hε.2))

theorem highParentGivenHigh_mem_unitInterval {N j : ℕ} {w ρ ε : ℝ}
    (hj : j ≤ N) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    highParentGivenHigh N w ρ ε j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := highParentFraction_mem_Icc hj hw
  unfold highParentGivenHigh highChildProb
  exact div_add_mem_unitInterval (mul_nonneg h₀ hρ.1) (mul_nonneg (sub_nonneg.2 h₁) hε.1)

namespace TwoTypeCapture

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def fixedWordChoiceLaw {m b : ℕ} (N : ℕ) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin (m + 1) → ℕ) (hpos : ∀ t, 0 < j t) (hvalid : ∀ t, j t < N) :
    Measure (Fin b → ExcursionColumn (fun t => N - j t) j N) :=
  choiceLaw (Nat.zero_lt_of_lt (hvalid (Fin.last m))) (fun t => Nat.sub_pos_of_lt (hvalid t)) hpos
    (fun t => ⟨highParentGivenLow N w ρ ε (j t),
      highParentGivenLow_mem_unitInterval (hvalid t).le hw hρ hε⟩)
    (fun t => ⟨highParentGivenHigh N w ρ ε (j t),
      highParentGivenHigh_mem_unitInterval (hvalid t).le hw hρ hε⟩)

def fixedWordMergerEvent {m b N : ℕ} {j : Fin (m + 1) → ℕ} (S : Finset (Fin b)) :
    Set (Fin b → ExcursionColumn (fun t => N - j t) j N) :=
  {ω | ∀ i k, (finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
      (quietTable ω) i = finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
      (quietTable ω) k) ↔ i = k ∨ (i ∈ S ∧ k ∈ S)}

theorem tendsto_twoType_fixedWord_merger
    {m b B : ℕ} (j : Fin (m + 1) → ℕ) (hpos : ∀ t, 0 < j t)
    (hvalid : ∀ t, j t < B) (hFounder : j (Fin.last m) = 1)
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    {φ r : ℝ} (hφ : 0 < φ) (hretain : 0 < r ∨ m = 0)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (S : Finset (Fin b)) {a d : Fin b} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    Tendsto (fun k : ℕ => (fixedWordChoiceLaw (k + B) (w (k + B)) (ρ (k + B)) (ε (k + B))
      (hw (k + B)) (hρ (k + B)) (hε (k + B)) j hpos
      (fun t => (hvalid t).trans_le (Nat.le_add_left B k))).real (fixedWordMergerEvent S))
      atTop (𝓝 (∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 + (j t : ℝ) * φ)⁻¹
        else ∏ t, (1 + (j t : ℝ) * φ)⁻¹)) := by
  classical
  let N (k : ℕ) := k + B
  let l (k : ℕ) (t : Fin (m + 1)) := N k - j t
  have hstep (k : ℕ) (t : Fin (m + 1)) : j t < N k := (hvalid t).trans_le (Nat.le_add_left B k)
  let pL (k : ℕ) (t : Fin (m + 1)) : unitInterval :=
    ⟨highParentGivenLow (N k) (w (N k)) (ρ (N k)) (ε (N k)) (j t),
      highParentGivenLow_mem_unitInterval (hstep k t).le (hw (N k)) (hρ (N k)) (hε (N k))⟩
  let pH (k : ℕ) (t : Fin (m + 1)) : unitInterval :=
    ⟨highParentGivenHigh (N k) (w (N k)) (ρ (N k)) (ε (N k)) (j t),
      highParentGivenHigh_mem_unitInterval (hstep k t).le (hw (N k)) (hρ (N k)) (hε (N k))⟩
  have hNt : Tendsto N atTop atTop := tendsto_add_atTop_nat B
  have hNtop : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNt
  have hltop (t : Fin (m + 1)) : Tendsto (fun k => (l k t : ℝ)) atTop atTop := by
    have hlNat : Tendsto (fun k => l k t) atTop atTop := by
      refine tendsto_atTop_mono (f := id) (fun k => ?_) tendsto_id
      have hh := hvalid t
      change k ≤ k + B - j t
      omega
    exact tendsto_natCast_atTop_atTop.comp hlNat
  have hLow (t : Fin (m + 1)) :
      Tendsto (fun k => (pL k t : ℝ)) atTop (𝓝 (j t * φ / (1 + j t * φ))) :=
    (tendsto_highParentGivenLow hφ hwlim hρlim hεlim (j t)).comp hNt
  have hHigh (t : Fin (m + 1)) (ht : 0 < t.val) :
      Tendsto (fun k => (pH k t : ℝ)) atTop (𝓝 1) := by
    rcases hretain with hr | hm
    · exact (tendsto_highParentGivenHigh hφ hr hwlim hρlim hεlim (hpos t)).comp hNt
    · have hlt := t.isLt
      omega
  have hout := tendsto_choiceLaw_exactMerger hpos N l
    (fun k => Nat.zero_lt_of_lt (hstep k (Fin.last m))) (fun k t => Nat.sub_pos_of_lt (hstep k t))
    pL pH hFounder hNtop hltop (fun t => j t * φ / (1 + j t * φ)) hLow hHigh S ha hd had
  have he (t : Fin (m + 1)) : 1 - j t * φ / (1 + j t * φ) = (1 + j t * φ)⁻¹ := by
    have hden : 0 < 1 + (j t : ℝ) * φ := by positivity
    field_simp
    ring
  simpa only [he, fixedWordMergerEvent, fixedWordChoiceLaw] using hout

end TwoTypeCapture

end Rhone.MarkovChain
