/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.FixationTransfer
public import Rhone.MarkovChain.FixationTrajectory

/-! # Eventual fixation under nonpositive Wright–Fisher log fitness -/

@[expose] public section

namespace Rhone.MarkovChain.ClassicalBranching

open Filter MeasureTheory
open scoped Topology

theorem wfSelectedFrequency_le_of_nonpos {s x : ℝ} (hs : s ≤ 0) (hx : x ∈ Set.Icc 0 1) :
    wfSelectedFrequency s x ≤ x := by
  apply (div_le_iff₀ (wfSelectionNormalizer_pos s hx)).2
  have he := Real.exp_le_one_iff.mpr hs
  unfold wfSelectionNormalizer
  have h := mul_nonneg hx.1 (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr he))
  nlinarith only [h]

theorem wfSelectedChain_count_superharmonic {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s ≤ 0) (i : Fin (N + 1)) :
    (wfSelectedChain N s).expect (fun j => (j : ℝ)) i ≤ (i : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : (i : ℝ) / N ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hNr).2 (by exact_mod_cast Fin.is_le i)⟩
  change (∑ j : Fin (N + 1), binomRow N (wfSelectedFrequency s ((i : ℝ) / N)) j * (j : ℝ)) ≤ _
  rw [Fin.sum_univ_eq_sum_range (f := fun j => binomRow N (wfSelectedFrequency s ((i : ℝ) / N)) j * (j : ℝ)), sum_binomRow_mul]
  calc
    _ ≤ (N : ℝ) * ((i : ℝ) / N) :=
      mul_le_mul_of_nonneg_left (wfSelectedFrequency_le_of_nonpos hs hx) hNr.le
    _ = (i : ℝ) := by field_simp

theorem wfSelectedChain_path_eventualFixation_upper {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s ≤ 0) (i : Fin (N + 1)) :
    ((wfSelectedChain N s).pathLaw i).real {ω | ∃ n, ω n = Fin.last N} ≤ (i : ℝ) / N := by
  let C := wfSelectedChain N s
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [FinChain.pathLaw_hit_eq_absorbProb ((wfSelectedChain_boundary hN s).1 _ (by simp [fixationBoundary]))]
  apply ciSup_le
  intro n
  have hiter (m : ℕ) : C.expectN m (fun j => (j : ℝ)) i ≤ (i : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [FinChain.expectN_succ']
      exact (C.expectN_mono m (wfSelectedChain_count_superharmonic hN hs) i).trans ih
  have hpoint (j : Fin (N+1)) :
      (if j = Fin.last N then (N : ℝ) else 0) ≤ (j : ℝ) := by
    split
    · next h => simp [h]
    · positivity
  have hh := (C.expectN_mono n hpoint i).trans (hiter n)
  have heval : C.expectN n (fun j => if j = Fin.last N then (N : ℝ) else 0) i =
      C.stepN n i (Fin.last N) * N := by
    rw [FinChain.expectN_apply, Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [heval] at hh
  exact (le_div_iff₀ hNr).2 hh

theorem selectedFixation_le_of_nonpos {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s ≤ 0) (x : ℕ) :
    selectedFixation N s x ≤ ((min x N : ℕ) : ℝ) / N :=
  wfSelectedChain_path_eventualFixation_upper hN hs (clampCount N x)

theorem selectedFixation_zero {N : ℕ} (hN : 0 < N) (x : ℕ) :
    selectedFixation N 0 x = ((min x N : ℕ) : ℝ) / N := by
  have hchain : wfSelectedChain N 0 = wfChain N := by
    have hrows : (wfSelectedChain N 0).P = (wfChain N).P :=
      funext fun i => funext fun j => wfSelectedRow_zero N i j
    cases hS : wfSelectedChain N 0
    cases hW : wfChain N
    rw [hS, hW] at hrows
    congr
  unfold selectedFixation
  rw [hchain]
  exact wf_fixation_real hN (clampCount N x)

theorem tendsto_selectedFixation_of_nonpos {s : ℝ} (hs : s ≤ 0) (x : ℕ) :
    Tendsto (fun N => selectedFixation N s x) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun N : ℕ => (x : ℝ) / N) ?_ ?_ ?_
  · exact Eventually.of_forall fun N => by unfold selectedFixation Measure.real; positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (selectedFixation_le_of_nonpos hN hs x).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left x N)
        (by positivity))
  · exact tendsto_const_div_atTop_nhds_zero_nat (x : ℝ)

end Rhone.MarkovChain.ClassicalBranching
