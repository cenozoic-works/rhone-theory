/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.HeterozygoteAdvantageConvergence
public import Mathlib.Dynamics.FixedPoints.Topology

/-! # Dominance, invasion and deterministic fixation

The genotype fitnesses are 1+s, 1+hs, 1 with s>0 and 0≤h≤1.
A trajectory from a positive initial frequency tends to one for every h.
The first-step ordering by h changes sign at 1-2p-sp²=0. -/

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.DominanceInvasion
open Filter Topology Set

def step (s h p : ℝ) : ℝ := selStep (1+s) (1+h*s) 1 p

theorem rare_multiplier (s h : ℝ) :
    Tendsto (fun p : ℝ => step s h p / p) (𝓝[>] 0) (𝓝 (1+h*s)) := by
  let f (p : ℝ) := (p*(1+s)+(1-p)*(1+h*s)) / meanFit (1+s) (1+h*s) 1 p
  have hf : ContinuousAt f 0 := by
    unfold f meanFit
    fun_prop (disch := norm_num)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (1+h*s)) := by
    simpa [f, meanFit] using hf.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0)] with p hp
  have hn : p ≠ 0 := (show 0 < p from hp).ne'
  unfold f step selStep
  by_cases hw : meanFit (1+s) (1+h*s) 1 p = 0
  · simp [hw]
  · field_simp

private theorem fit_pos {s h p : ℝ} (hs : 0 < s) (hh : 0 ≤ h) (hp : p ∈ Icc 0 1) :
    0 < meanFit (1+s) (1+h*s) 1 p :=
  meanFit_pos (by positivity) (by positivity) one_pos hp.1 hp.2

theorem strict_growth {s h p : ℝ} (hs : 0 < s) (hh : h ∈ Icc 0 1)
    (hp : p ∈ Ioo 0 1) : p < step s h p := by
  have hq := sub_pos.mpr hp.2
  have hp' := hp.1
  have hb : 0 < selBracket (1+s) (1+h*s) 1 p := by
    have e : selBracket (1+s) (1+h*s) 1 p = s*(p*(1-h)+(1-p)*h) := by
      unfold selBracket; ring
    rw [e]
    apply mul_pos hs
    by_cases hzero : h = 0
    · simpa [hzero] using hp'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp'.le (sub_nonneg.mpr hh.2))
        (mul_pos hq (lt_of_le_of_ne hh.1 (Ne.symm hzero)))
  have hw := fit_pos hs hh.1 ⟨hp.1.le,hp.2.le⟩
  have delta := selStep_sub (1+s) (1+h*s) 1 p hw.ne'
  change p < selStep (1+s) (1+h*s) 1 p
  rw [← sub_pos, delta]
  positivity

/-- Every positive initial frequency tends to fixation, including for a fully
recessive beneficial allele. The positive homozygote advantage is fixed. -/
theorem tendsto_one {s h p : ℝ} (hs : 0 < s) (hh : h ∈ Icc 0 1)
    (hp : p ∈ Ioo 0 1) : Tendsto (fun n : ℕ => (step s h)^[n] p) atTop (𝓝 1) := by
  let u (n : ℕ) := (step s h)^[n] p
  have hhet : 0 < 1+h*s := by nlinarith [mul_nonneg hh.1 hs.le]
  have interior (n : ℕ) : u n ∈ Ioo 0 1 :=
    selOrbit_mem_Ioo (by positivity) zero_le_one hhet hp.1 hp.2 n
  have mono : Monotone u := monotone_nat_of_le_succ fun n => by
    change (step s h)^[n] p ≤ (step s h)^[n+1] p
    rw [Function.iterate_succ_apply']
    exact (strict_growth hs hh (interior n)).le
  let L := ⨆ n : ℕ, u n
  have bound : BddAbove (range u) := ⟨1, by rintro x ⟨n,rfl⟩; exact (interior n).2.le⟩
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup mono bound
  have hL0 : 0 < L := (interior 0).1.trans_le (le_ciSup bound 0)
  have hL1 : L ≤ 1 := ciSup_le fun n => (interior n).2.le
  have hden := (fit_pos hs hh.1 ⟨hL0.le,hL1⟩).ne'
  have hc : ContinuousAt (step s h) L := by
    unfold step selStep meanFit
    fun_prop (disch := exact hden)
  have fixed : step s h L = L := isFixedPt_of_tendsto_iterate hlim hc
  have eq : L = 1 := by
    by_contra hn
    exact (strict_growth hs hh ⟨hL0,lt_of_le_of_ne hL1 hn⟩).ne fixed.symm
  simpa only [eq] using hlim

/-- For any common distribution of interior starting frequencies these same
sets determine the probability of limit fixation or finite-time attainment. -/
theorem fixation_events {s h : ℝ} (hs : 0 < s) (hh : h ∈ Icc 0 1) :
    {p : ℝ | p ∈ Ioo 0 1 ∧ Tendsto (fun n : ℕ => (step s h)^[n] p) atTop (𝓝 1)} = Ioo 0 1 ∧
    {p : ℝ | p ∈ Ioo 0 1 ∧ ∃ n : ℕ, (step s h)^[n] p = 1} = ∅ := by
  constructor
  · ext p
    exact ⟨And.left, fun hp => ⟨hp,tendsto_one hs hh hp⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp,n,hn⟩
    have hhet : 0 < 1+h*s := by nlinarith [mul_nonneg hh.1 hs.le]
    exact (selOrbit_mem_Ioo (w11 := 1+s) (by positivity) zero_le_one hhet hp.1 hp.2 n).2.ne hn

/-- Among alleles with the same homozygote advantage, increasing heterozygote
fitness increases the next generation's frequency exactly below this threshold. -/
theorem step_dominance_order {s h k p : ℝ} (hs : 0 < s) (hh : 0 ≤ h)
    (hk : h < k) (hp : p ∈ Ioo 0 1) :
    step s h p < step s k p ↔ 0 < 1-2*p-s*p^2 := by
  have ip : p ∈ Icc 0 1 := ⟨hp.1.le,hp.2.le⟩
  have hw := fit_pos hs hh ip
  have hv := fit_pos hs (hh.trans hk.le) ip
  unfold step selStep
  rw [div_lt_div_iff₀ hw hv, ← sub_pos]
  have factor : (p^2*(1+s)+p*(1-p)*(1+k*s))*meanFit (1+s) (1+h*s) 1 p -
      (p^2*(1+s)+p*(1-p)*(1+h*s))*meanFit (1+s) (1+k*s) 1 p =
      ((k-h)*s*p*(1-p))*(1-2*p-s*p^2) := by
    unfold meanFit; ring
  rw [factor, mul_pos_iff_of_pos_left (mul_pos (mul_pos (mul_pos (sub_pos.mpr hk) hs) hp.1)
    (sub_pos.mpr hp.2))]

end Rhone.Dynamics.DominanceInvasion
