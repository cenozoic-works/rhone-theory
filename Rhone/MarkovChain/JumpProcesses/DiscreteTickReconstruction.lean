/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.DiscreteRunProduct
public import Rhone.MarkovChain.JumpProcesses.GeometricTickClock

/-! # Discrete paths reconstructed from supported integer holds -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

private theorem tick_cast_le {a b : ℕ} : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b :=
  WithTop.coe_le_coe

private theorem tick_cast_lt {a b : ℕ} : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b :=
  WithTop.coe_lt_coe

private theorem tick_cast_add (a b : ℕ) :
    (↑(a + b) : WithTop ℕ) = (a : WithTop ℕ) + (b : WithTop ℕ) :=
  WithTop.coe_add a b

private theorem tick_untop (a : ℕ) : (a : WithTop ℕ).untopD 0 = a := rfl

private theorem tickArrival_mono (d : ℕ → WithTop ℕ) : Monotone (tickArrival d) :=
  monotone_nat_of_le_succ fun _ => le_add_of_nonneg_right zero_le

private theorem tickArrival_ge_index {d : ℕ → WithTop ℕ} (hd : ∀ i, 0 < d i) (i : ℕ) :
    (i : WithTop ℕ) ≤ tickArrival d i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h : (1 : WithTop ℕ) ≤ d i := by
      by_cases ht : d i = ⊤
      · rw [ht]
        exact le_top
      · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← hm]
        have hp := hd i
        rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hp)
    rw [tickArrival, tick_cast_add]
    exact add_le_add ih h

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def tickRank (d : ℕ → WithTop ℕ) (t : ℕ) : ℕ :=
  ((range (t + 1)).filter fun i => tickArrival d i ≤ (t : WithTop ℕ)).max'
    (by
      refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
      exact zero_le)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def tickPath {S : Type*} (d : ℕ → WithTop ℕ) (z : ℕ → S) (t : ℕ) : S :=
  z (tickRank d t)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tickRank_le_arrival (d : ℕ → WithTop ℕ) (t : ℕ) :
    tickArrival d (tickRank d t) ≤ (t : WithTop ℕ) := by
  let A := (range (t + 1)).filter fun i => tickArrival d i ≤ (t : WithTop ℕ)
  have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), zero_le⟩⟩
  exact (mem_filter.mp (max'_mem A hA)).2

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem lt_tickArrival_succ_tickRank {d : ℕ → WithTop ℕ} (hd : ∀ i, 0 < d i) (t : ℕ) :
    (t : WithTop ℕ) < tickArrival d (tickRank d t + 1) := by
  by_contra! ht
  have hi : tickRank d t + 1 ≤ t :=
    WithTop.coe_le_coe.mp ((tickArrival_ge_index hd _).trans ht)
  have hmem : tickRank d t + 1 ∈ (range (t + 1)).filter
      (fun i => tickArrival d i ≤ (t : WithTop ℕ)) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hi), ht⟩
  exact Nat.not_succ_le_self _ (le_max' _ _ hmem)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tickArrival_le_iff_le_tickRank {d : ℕ → WithTop ℕ} (hd : ∀ i, 0 < d i) (j t : ℕ) :
    tickArrival d j ≤ (t : WithTop ℕ) ↔ j ≤ tickRank d t := by
  constructor
  · intro h
    have hj : j ≤ t := WithTop.coe_le_coe.mp ((tickArrival_ge_index hd j).trans h)
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hj), h⟩)
  · intro h
    exact ((tickArrival_mono d) h).trans (tickRank_le_arrival d t)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tickRank_eq_of_interval {d : ℕ → WithTop ℕ} (hd : ∀ i, 0 < d i) {j t : ℕ}
    (hlo : tickArrival d j ≤ (t : WithTop ℕ)) (hhi : (t : WithTop ℕ) < tickArrival d (j + 1)) :
    tickRank d t = j := by
  apply le_antisymm
  · by_contra! h
    exact hhi.not_ge ((tickArrival_le_iff_le_tickRank hd _ _).mpr (Nat.succ_le_of_lt h))
  · exact (tickArrival_le_iff_le_tickRank hd _ _).mp hlo

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tickRank_eq_iff {d : ℕ → WithTop ℕ} (hd : ∀ i, 0 < d i) {j t : ℕ} :
    tickRank d t = j ↔
      tickArrival d j ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < tickArrival d (j + 1) := by
  constructor
  · rintro rfl
    exact ⟨tickRank_le_arrival d t, lt_tickArrival_succ_tickRank hd t⟩
  · exact fun h => tickRank_eq_of_interval hd h.1 h.2

private theorem tickArrival_eq_runStart {d : ℕ → WithTop ℕ} (h : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ i < k, d i = (↑(h i + 1) : WithTop ℕ)) :
    ∀ i ≤ k, tickArrival d i = (runStart h i : WithTop ℕ) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [tickArrival, runStart, ih (Nat.le_of_succ_le hi), hstep i (Nat.lt_of_succ_le hi)]
    exact (tick_cast_add _ _).symm

private theorem tickPath_of_runs {S : Type*} {d : ℕ → WithTop ℕ} {z : ℕ → S}
    (hd : ∀ i, 0 < d i) (h : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ i < k, d i = (↑(h i + 1) : WithTop ℕ))
    (hstay : (↑(h k) : WithTop ℕ) < d k) :
    ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → tickPath d z t = z i := by
  have hstart := tickArrival_eq_runStart h k hstep
  intro i hi t hlo hhi
  have hless : (↑(h i) : WithTop ℕ) < d i := by
    rcases lt_or_eq_of_le hi with hi' | he
    · rw [hstep i hi', tick_cast_lt]
      exact Nat.lt_succ_self _
    · subst i
      exact hstay
  have hlt : (↑(runStart h i + h i) : WithTop ℕ) < tickArrival d (i + 1) := by
    rw [tickArrival, hstart i hi]
    by_cases htop : d i = ⊤
    · rw [htop, WithTop.add_top]
      exact WithTop.coe_lt_top _
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have hm' : (m : WithTop ℕ) = d i := hm
      rw [← hm', tick_cast_lt] at hless
      rw [← hm', ← tick_cast_add, tick_cast_lt]
      omega
  unfold tickPath
  rw [tickRank_eq_of_interval hd (by rw [hstart i hi, tick_cast_le]; exact hlo)
    ((WithTop.coe_le_coe.mpr hhi).trans_lt hlt)]

private theorem tickPath_run_certificate {S : Type*} {d : ℕ → WithTop ℕ} {z : ℕ → S}
    (hd : ∀ i, 0 < d i) (N : ℕ) :
    ∃ h : ℕ → ℕ, let k := tickRank d N
      runStart h k + h k = N ∧
      (∀ i < k, d i = (↑(h i + 1) : WithTop ℕ)) ∧
      (↑(h k) : WithTop ℕ) < d k ∧
      ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → tickPath d z t = z i := by
  let k := tickRank d N
  have hk := tickRank_le_arrival d N
  have hfinite (i : ℕ) (hi : i < k) : d i ≠ ⊤ := by
    intro ht
    have hp := ((tickArrival_mono d) (Nat.succ_le_of_lt hi)).trans hk
    rw [tickArrival, ht, WithTop.add_top] at hp
    exact (WithTop.coe_lt_top _).not_ge hp
  let h (i : ℕ) := if i < k then (d i).untopD 0 - 1 else N - (tickArrival d k).untopD 0
  have hstep (i : ℕ) (hi : i < k) : d i = (↑(h i + 1) : WithTop ℕ) := by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hfinite i hi)
    have hp := hd i
    rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
    have hsub : m - 1 + 1 = m := by omega
    have hm' : (m : WithTop ℕ) = d i := hm
    rw [show h i = (d i).untopD 0 - 1 from ite_eq_left hi, ← hm', tick_untop, hsub]
  have hstart := tickArrival_eq_runStart h k hstep
  have hkle : runStart h k ≤ N := by
    change tickArrival d k ≤ (N : WithTop ℕ) at hk
    rw [hstart k le_rfl, tick_cast_le] at hk
    exact hk
  have hEnd : runStart h k + h k = N := by
    have hh : h k = N - (tickArrival d k).untopD 0 := ite_eq_right (Nat.lt_irrefl _)
    rw [hh, hstart k le_rfl, tick_untop]
    omega
  have hstay : (↑(h k) : WithTop ℕ) < d k := by
    have hnext := lt_tickArrival_succ_tickRank hd N
    change (N : WithTop ℕ) < tickArrival d (k + 1) at hnext
    by_cases ht : d k = ⊤
    · rw [ht]
      exact WithTop.coe_lt_top _
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ht
      have hm' : (m : WithTop ℕ) = d k := hm
      rw [tickArrival, hstart k le_rfl, ← hm', ← tick_cast_add, tick_cast_lt] at hnext
      rw [← hm', tick_cast_lt]
      omega
  exact ⟨h, hEnd, hstep, hstay, tickPath_of_runs hd h k hstep hstay⟩

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tickPath_prefix_iff_certified_runs {S : Type*} {d : ℕ → WithTop ℕ}
    (hd : ∀ i, 0 < d i) (v w z : ℕ → S)
    (hv : ∀ i, d i ≠ ⊤ → v i ≠ v (i + 1)) (h : ℕ → ℕ) {k N : ℕ}
    (hEnd : runStart h k + h k = N) (hz : ∀ i < k, z i ≠ z (i + 1))
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i) :
    (∀ t ≤ N, tickPath d v t = w t) ↔
      (∀ i ≤ k, v i = z i) ∧
      (∀ i < k, d i = (↑(h i + 1) : WithTop ℕ)) ∧
      (↑(h k) : WithTop ℕ) < d k := by
  constructor
  · intro hobs
    obtain ⟨g, hg, hstep, hstay, hrun⟩ := tickPath_run_certificate (z := v) hd N
    let l := tickRank d N
    have hrun' : ∀ i ≤ l, ∀ t, runStart g i ≤ t → t ≤ runStart g i + g i → w t = v i := by
      intro i hi t hlo hhi
      have hN : t ≤ N := hhi.trans ((runEnd_strictMono g).monotone hi |>.trans hg.le)
      rw [← hobs t hN]
      exact hrun i hi t hlo hhi
    have hv' (i : ℕ) (hi : i < l) : v i ≠ v (i + 1) := by
      apply hv i
      rw [hstep i hi]
      exact (WithTop.coe_lt_top (g i + 1)).ne
    obtain ⟨he, heq⟩ := certified_runs_unique w z v h g hEnd hg hw hrun' hz hv'
    change k = l at he
    refine ⟨fun i hi => (heq i hi).1.symm, fun i hi => ?_, ?_⟩
    · rw [(heq i hi.le).2]
      have hil : i < l := by rwa [← he]
      exact hstep i hil
    · rw [(heq k le_rfl).2, he]
      exact hstay
  · rintro ⟨hmarks, hstep, hstay⟩ t ht
    have hbound : t ≤ runStart h k + h k := by rwa [hEnd]
    obtain ⟨i, hi, hlo, hhi⟩ := exists_runStart_interval h hbound
    rw [tickPath_of_runs hd h k hstep hstay i hi t hlo hhi, hmarks i hi, hw i hi t hlo hhi]

end Rhone.MarkovChain
