/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochCorrection
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Distinct sampled clock rates identify bounded positive epoch histories -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory Set
open scoped NNReal

private theorem hasDerivAt_finite_exp_sum (s : Finset ℝ) (p c : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (fun t => ∑ b ∈ s, c b * Real.exp (p b * t))
      (∑ b ∈ s, c b * p b * Real.exp (p b * x)) x := by
  apply HasDerivAt.fun_sum
  intro b _
  convert (((hasDerivAt_id x).const_mul (p b)).exp.const_mul (c b)) using 1 <;>
    simp [id, mul_comm, mul_left_comm, mul_assoc]

private theorem finite_exp_sum_coeff_eq_zero_of_ordered_samples (s : Finset ℝ) :
    ∀ (q : ℕ → ℝ) (c : ℝ → ℝ), StrictMonoOn q (Set.Iio s.card) →
      (∀ i < s.card, ∑ b ∈ s, c b * Real.exp (b * q i) = 0) →
      ∀ b ∈ s, c b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro q c hq hzero b hb
    rw [card_insert_of_notMem ha] at hq hzero
    let f (x : ℝ) := c a + ∑ b ∈ s, c b * Real.exp ((b - a) * x)
    let df (x : ℝ) := ∑ b ∈ s, (c b * (b - a)) * Real.exp ((b - a) * x)
    have hf (x : ℝ) : HasDerivAt f (df x) x :=
      (hasDerivAt_finite_exp_sum s (fun b => b - a) c x).const_add _
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have he (v x : ℝ) : Real.exp ((v - a) * x) = Real.exp (-a * x) * Real.exp (v * x) := by
      rw [show (v - a) * x = -a * x + v * x by ring, Real.exp_add]
    have hfactor (x : ℝ) :
        f x = Real.exp (-a * x) * ∑ v ∈ insert a s, c v * Real.exp (v * x) := by
      unfold f
      rw [sum_insert ha, mul_add, mul_sum]
      simp_rw [he]
      congr 1
      · rw [← mul_assoc, mul_comm (Real.exp (-a * x)) (c a), mul_assoc, ← Real.exp_add,
          show -a * x + a * x = 0 by ring, Real.exp_zero, mul_one]
      · apply sum_congr rfl
        intro v _
        ring
    have hfzero (i : ℕ) (hi : i < s.card + 1) : f (q i) = 0 := by
      rw [hfactor, hzero i hi, mul_zero]
    have hstep (i : ℕ) (hi : i < s.card) : ∃ t ∈ Set.Ioo (q i) (q (i + 1)), df t = 0 := by
      have hlt := hq (show i < s.card + 1 by omega) (show i + 1 < s.card + 1 by omega)
        (Nat.lt_succ_self i)
      exact exists_hasDerivAt_eq_zero hlt hcont.continuousOn
        ((hfzero i (by omega)).trans (hfzero (i + 1) (by omega)).symm) (fun t _ => hf t)
    choose t ht htzero using hstep
    let q' (i : ℕ) := if hi : i < s.card then t i hi else 0
    have hq' (i : ℕ) (hi : i < s.card) : q' i = t i hi := dite_eq_left hi
    have hmono : StrictMonoOn q' (Set.Iio s.card) := by
      intro i hi j hj hij
      change i < s.card at hi
      change j < s.card at hj
      rw [hq' i hi, hq' j hj]
      have hm := hq.monotoneOn (show i + 1 < s.card + 1 by omega)
        (show j < s.card + 1 by omega) (show i + 1 ≤ j by omega)
      exact ((ht i hi).2.trans_le hm).trans (ht j hj).1
    have hdzero (i : ℕ) (hi : i < s.card) :
        ∑ v ∈ s, (c v * (v - a)) * Real.exp (v * q' i) = 0 := by
      have h := htzero i hi
      rw [← hq' i hi] at h
      have hdf : df (q' i) = Real.exp (-a * q' i) *
          ∑ v ∈ s, (c v * (v - a)) * Real.exp (v * q' i) := by
        unfold df
        rw [mul_sum]
        simp_rw [he]
        apply sum_congr rfl
        intro v _
        ring
      rw [hdf] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
    have hin (v : ℝ) (hv : v ∈ s) : c v = 0 := by
      have h := ih q' (fun v => c v * (v - a)) hmono hdzero v hv
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (fun heq => ha (heq ▸ hv)))
    rw [Finset.mem_insert] at hb
    rcases hb with hab | hb
    · subst b
      have h := hfzero 0 (by omega)
      have hz : (∑ v ∈ s, c v * Real.exp ((v - a) * q 0)) = 0 :=
        sum_eq_zero fun v hv => by rw [hin v hv, zero_mul]
      simpa only [f, hz, add_zero] using h
    · exact hin b hb

/-- Source: bhaskar_song2014. -/
theorem finite_exp_sum_coeff_eq_zero_of_card (s q : Finset ℝ) (c : ℝ → ℝ)
    (hc : s.card ≤ q.card)
    (hz : ∀ x ∈ q, ∑ b ∈ s, c b * Real.exp (b * x) = 0) : ∀ b ∈ s, c b = 0 := by
  let P := q.orderEmbOfFin rfl
  let r (i : ℕ) := if hi : i < q.card then P ⟨i, hi⟩ else 0
  have hval (i : ℕ) (hi : i < s.card) : r i = P ⟨i, hi.trans_le hc⟩ :=
    dite_eq_left (hi.trans_le hc)
  apply finite_exp_sum_coeff_eq_zero_of_ordered_samples s r c
  · intro i hi j hj hij
    change i < s.card at hi
    change j < s.card at hj
    rw [hval i hi, hval j hj]
    exact P.strictMono (show (⟨i, hi.trans_le hc⟩ : Fin q.card) < ⟨j, hj.trans_le hc⟩ from hij)
  · intro i hi
    rw [hval i hi]
    exact hz _ (q.orderEmbOfFin_mem rfl _)

/-- Source: bhaskar_song2014. -/
noncomputable def epochJumpFunctional (K : ℕ) (c a : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  a 0 * f 0 + ∑ j ∈ range K, (a (j + 1) - a j) * f (-epochIntensity c a (j + 1))

private theorem sum_jump_telescoping (a f : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ range K, a j * (f j - f (j + 1))) + a K * f K =
      a 0 * f 0 + ∑ j ∈ range K, (a (j + 1) - a j) * f (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

/-- Source: bhaskar_song2014. -/
theorem mul_clockLaplace_eq_epoch_jump_functional {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {r : ℝ} (hr : 0 < r) :
    r * clockLaplace (piecewiseSize K c a) r =
      epochJumpFunctional K c a (fun x => Real.exp (x * r)) := by
  let f (e : ℕ) := Real.exp (-(r * epochIntensity c a e))
  have hweight : ∑ e ∈ range (K + 1), a e * epochWeight K (epochIntensity c a) r e =
      (∑ e ∈ range K, a e * (f e - f (e + 1))) + a K * f K := by
    rw [sum_range_succ]
    have hK : epochWeight K (epochIntensity c a) r K = f K :=
      ite_eq_right (lt_irrefl K)
    rw [hK]
    congr 1
    apply sum_congr rfl
    intro e he
    have hlt := mem_range.mp he
    rw [epochWeight, ite_eq_left hlt]
  rw [clockLaplace_piecewiseSize h hr, ← mul_assoc, mul_one_div_cancel hr.ne', one_mul,
    hweight, sum_jump_telescoping]
  have h0 : f 0 = 1 := by simp [f, epochIntensity]
  unfold epochJumpFunctional
  simp only [h0, zero_mul, Real.exp_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold f
  rw [show -(r * epochIntensity c a (j + 1)) = (-epochIntensity c a (j + 1)) * r by ring]

private noncomputable def epochJumpCoefficient (K : ℕ) (c a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (if x = 0 then a 0 else 0) +
    ∑ j ∈ range K, if -epochIntensity c a (j + 1) = x then a (j + 1) - a j else 0

private theorem sum_epochJumpCoefficient {K : ℕ} {c a : ℕ → ℝ} (S : Finset ℝ)
    (h0 : 0 ∈ S) (hS : ∀ e ∈ range K, -epochIntensity c a (e + 1) ∈ S) (f : ℝ → ℝ) :
    (∑ x ∈ S, epochJumpCoefficient K c a x * f x) = epochJumpFunctional K c a f := by
  classical
  unfold epochJumpCoefficient epochJumpFunctional
  simp_rw [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  congr 1
  · rw [sum_ite_eq', ite_eq_left h0]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_ite_eq, ite_eq_left (hS j hj)]

/-- Source: bhaskar_song2014. -/
theorem epochJumpFunctional_eq_of_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r) :
    epochJumpFunctional K c a = epochJumpFunctional L d b := by
  classical
  let S₁ := (range K).image (fun e => -epochIntensity c a (e + 1))
  let S₂ := (range L).image (fun e => -epochIntensity d b (e + 1))
  let S : Finset ℝ := insert 0 (S₁ ∪ S₂)
  have h₀ : 0 ∈ S := mem_insert_self ..
  have hS₁ (j : ℕ) (hj : j ∈ range K) : -epochIntensity c a (j + 1) ∈ S :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj))
  have hS₂ (j : ℕ) (hj : j ∈ range L) : -epochIntensity d b (j + 1) ∈ S :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hj))
  have hcard : S.card ≤ R.card := by
    have hc₁ : S₁.card ≤ K := card_image_le.trans_eq (card_range K)
    have hc₂ : S₂.card ≤ L := card_image_le.trans_eq (card_range L)
    have hu := card_union_le S₁ S₂
    have hs := card_insert_le 0 (S₁ ∪ S₂)
    change S.card ≤ (S₁ ∪ S₂).card + 1 at hs
    omega
  let C (x : ℝ) := epochJumpCoefficient K c a x - epochJumpCoefficient L d b x
  have hFunction (f : ℝ → ℝ) :
      (∑ x ∈ S, C x * f x) = epochJumpFunctional K c a f - epochJumpFunctional L d b f := by
    simp only [C, sub_mul, sum_sub_distrib, sum_epochJumpCoefficient S h₀ hS₁,
      sum_epochJumpCoefficient S h₀ hS₂]
  have hz : ∀ r ∈ R, ∑ x ∈ S, C x * Real.exp (x * r) = 0 := by
    intro r hr
    rw [hFunction (fun x => Real.exp (x * r)),
      ← mul_clockLaplace_eq_epoch_jump_functional h₁ (hpos r hr),
      ← mul_clockLaplace_eq_epoch_jump_functional h₂ (hpos r hr), hm r hr, sub_self]
  have hn := finite_exp_sum_coeff_eq_zero_of_card S R C hcard hz
  funext f
  apply sub_eq_zero.mp
  rw [← hFunction]
  exact sum_eq_zero fun x hx => by rw [hn x hx, zero_mul]

/-- Source: bhaskar_song2014. -/
theorem clockLaplace_eq_of_epoch_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r)
    {r : ℝ} (hr : 0 < r) :
    clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r := by
  apply mul_left_cancel₀ hr.ne'
  rw [mul_clockLaplace_eq_epoch_jump_functional h₁ hr,
    mul_clockLaplace_eq_epoch_jump_functional h₂ hr,
    epochJumpFunctional_eq_of_clock_samples h₁ h₂ R hR hpos hm]

private theorem epoch_index_of_pos (c : ℕ → ℝ) (h₀ : c 0 = 0) {t : ℝ} (ht : 0 < t)
    (K : ℕ) : ∃ e ≤ K, c e < t ∧ (e < K → t ≤ c (e + 1)) := by
  induction K with
  | zero => exact ⟨0, le_rfl, h₀ ▸ ht, by omega⟩
  | succ K ih =>
    by_cases htail : c (K + 1) < t
    · exact ⟨K + 1, le_rfl, htail, by omega⟩
    · obtain ⟨e, he, hlt, hprev⟩ := ih
      refine ⟨e, by omega, hlt, fun _ => ?_⟩
      by_cases heq : e = K
      · simpa only [heq] using le_of_not_gt htail
      · exact hprev (by omega)

private theorem hinge_prefix_eq {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a)
    (x : ℝ) {e : ℕ} (he : e ≤ K) :
    a 0 * x + (∑ j ∈ range e, (a (j + 1) - a j) * (x - epochIntensity c a (j + 1))) =
      c e + a e * (x - epochIntensity c a e) := by
  induction e with
  | zero => simp [h.start, epochIntensity]
  | succ e ih =>
    have hshift := gridChangePoint_succ (epochIntensity c a) a e
    rw [gridChangePoint_epochIntensity h he,
      gridChangePoint_epochIntensity h (by omega)] at hshift
    rw [sum_range_succ, ← add_assoc, ih (by omega)]
    linear_combination -hshift

private theorem epochJumpFunctional_hinge_cumIntensity {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {t : ℝ} (ht : 0 ≤ t) :
    epochJumpFunctional K c a (fun u => max 0 (cumIntensity (piecewiseSize K c a) t + u)) = t := by
  let ν := piecewiseSize K c a
  let x := cumIntensity ν t
  change epochJumpFunctional K c a (fun u => max 0 (x + u)) = t
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  have hx : 0 ≤ x := hν.cumIntensity_nonneg ht
  unfold epochJumpFunctional
  simp only [add_zero, max_eq_right hx]
  by_cases ht₀ : t = 0
  · have hx₀ : x = 0 := by unfold x; rw [ht₀, cumIntensity_zero]
    rw [hx₀, ht₀, mul_zero, zero_add]
    apply sum_eq_zero
    intro j hj
    have hj' : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
    have hnon := hν.cumIntensity_nonneg (h.nonneg hj')
    change 0 ≤ cumIntensity (piecewiseSize K c a) (c (j + 1)) at hnon
    rw [cumIntensity_piecewiseSize_changePoint h hj'] at hnon
    simp only [zero_add, max_eq_left (neg_nonpos.mpr hnon), mul_zero]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht₀)
  obtain ⟨e, he, het, hte⟩ := epoch_index_of_pos c h.start ht' K
  have hterm (j : ℕ) (hj : j ∈ range K) :
      (a (j + 1) - a j) * max 0 (x + -epochIntensity c a (j + 1)) =
        if j < e then (a (j + 1) - a j) * (x - epochIntensity c a (j + 1)) else 0 := by
    have hj' : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
    by_cases hje : j < e
    · have hcj := (h.mono (Nat.succ_le_of_lt hje) he).trans_lt het
      have hm := hν.strictMonoOn (h.nonneg hj') ht hcj
      change cumIntensity (piecewiseSize K c a) (c (j + 1)) < x at hm
      rw [cumIntensity_piecewiseSize_changePoint h hj'] at hm
      rw [ite_eq_left hje, ← sub_eq_add_neg, max_eq_right (sub_nonneg.mpr hm.le)]
    · have hcj := (hte (by have := mem_range.mp hj; omega)).trans
        (h.mono (by omega : e + 1 ≤ j + 1) hj')
      have hm := hν.strictMonoOn.monotoneOn ht (h.nonneg hj') hcj
      change x ≤ cumIntensity (piecewiseSize K c a) (c (j + 1)) at hm
      rw [cumIntensity_piecewiseSize_changePoint h hj'] at hm
      rw [ite_eq_right hje, ← sub_eq_add_neg, max_eq_left (sub_nonpos.mpr hm), mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfilter : (range K).filter (fun j => j < e) = range e := by
    ext j
    simp only [mem_filter, Finset.mem_range]
    omega
  rw [hfilter, hinge_prefix_eq h x he]
  have hxt : x = epochIntensity c a e + (t - c e) / a e := by
    by_cases heK : e < K
    · exact cumIntensity_piecewiseSize_of_mem_Icc h heK ⟨het.le, hte heK⟩
    · have heq : e = K := by omega
      subst e
      exact cumIntensity_piecewiseSize_of_le h het.le
  rw [hxt]
  field_simp [(h.size_pos e he).ne']
  ring

/-- Source: bhaskar_song2014. -/
theorem cumIntensityInv_eq_of_epoch_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r) :
    Set.EqOn (cumIntensityInv (piecewiseSize K c a))
      (cumIntensityInv (piecewiseSize L d b)) (Set.Ici 0) := by
  have hJump := epochJumpFunctional_eq_of_clock_samples h₁ h₂ R hR hpos hm
  intro x hx
  have hleft := epochJumpFunctional_hinge_cumIntensity h₁
    (cumIntensityInv_nonneg (piecewiseSize K c a) x)
  have hright := epochJumpFunctional_hinge_cumIntensity h₂
    (cumIntensityInv_nonneg (piecewiseSize L d b) x)
  rw [(isSizeFunction_piecewiseSize h₁).cumIntensity_cumIntensityInv hx] at hleft
  rw [(isSizeFunction_piecewiseSize h₂).cumIntensity_cumIntensityInv hx] at hright
  rw [← hleft, ← hright, hJump]

/-- Source: bhaskar_song2014. -/
theorem cumIntensity_eq_of_epoch_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r) :
    Set.EqOn (cumIntensity (piecewiseSize K c a))
      (cumIntensity (piecewiseSize L d b)) (Set.Ici 0) := by
  let ν₁ := piecewiseSize K c a
  let ν₂ := piecewiseSize L d b
  have hν₁ : IsSizeFunction ν₁ := isSizeFunction_piecewiseSize h₁
  have hν₂ : IsSizeFunction ν₂ := isSizeFunction_piecewiseSize h₂
  have hInv := cumIntensityInv_eq_of_epoch_clock_samples h₁ h₂ R hR hpos hm
  intro t ht
  have ht₀ : 0 ≤ t := ht
  let x := cumIntensity ν₁ t
  have hx : 0 ≤ x := hν₁.cumIntensity_nonneg ht₀
  have h : cumIntensityInv ν₂ x = t :=
    (hInv (show x ∈ Set.Ici 0 from hx)).symm.trans (hν₁.cumIntensityInv_cumIntensity ht₀)
  change x = cumIntensity ν₂ t
  rw [← h, hν₂.cumIntensity_cumIntensityInv hx]

private theorem epochJumpFunctional_initial {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) :
    epochJumpFunctional K c a (fun u => if u = 0 then 1 else 0) = a 0 := by
  have hν := isSizeFunction_piecewiseSize h
  unfold epochJumpFunctional
  have hsum : ∑ j ∈ range K, (a (j + 1) - a j) *
      (if -epochIntensity c a (j + 1) = 0 then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hcj : 0 < c (j + 1) := (h.nonneg hjK.le).trans_lt (h.lt_succ j hjK)
    have hp := hν.strictMonoOn (Set.mem_Ici.mpr le_rfl) hcj.le hcj
    rw [cumIntensity_zero, cumIntensity_piecewiseSize_changePoint h (Nat.succ_le_of_lt hjK)] at hp
    rw [ite_eq_right (neg_ne_zero.mpr hp.ne'), mul_zero]
  rw [hsum]
  simp

private theorem piecewiseSize_initial_of_nonpos {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {t : ℝ} (ht : t ≤ 0) : piecewiseSize K c a t = a 0 := by
  have hEmpty : ((range K).filter (fun e => c (e + 1) < t)) = ∅ := by
    apply filter_false_of_mem
    intro e he
    exact not_lt_of_ge (ht.trans (h.nonneg (Nat.succ_le_of_lt (Finset.mem_range.mp he))))
  rw [piecewiseSize, hEmpty, Finset.card_empty]

private theorem left_epoch_window {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a)
    {t : ℝ} (ht : 0 < t) :
    ∃ l : ℝ, 0 ≤ l ∧ l < t ∧ ∀ s : ℝ, l ≤ s → s ≤ t →
      (∫ u in s..t, (piecewiseSize K c a u)⁻¹) = (t - s) / piecewiseSize K c a t := by
  obtain ⟨e, he, hleft, hright⟩ := epoch_index_of_pos c h.start ht K
  refine ⟨c e, h.nonneg he, hleft, fun s hs hst => ?_⟩
  by_cases heK : e < K
  · have hte := hright heK
    rw [piecewiseSize_of_mem_Ioc h heK ⟨hleft, hte⟩]
    exact integral_inv_piecewiseSize_epoch h heK hs hst hte
  · have heq : e = K := by omega
    subst e
    rw [piecewiseSize_of_lt h hleft]
    exact integral_inv_piecewiseSize_tail h hs hst

/-- Source: bhaskar_song2014. -/
theorem piecewiseSize_eq_of_epoch_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r) :
    piecewiseSize K c a = piecewiseSize L d b := by
  have hclock := cumIntensity_eq_of_epoch_clock_samples h₁ h₂ R hR hpos hm
  funext t
  by_cases ht : t ≤ 0
  · have hJump := epochJumpFunctional_eq_of_clock_samples h₁ h₂ R hR hpos hm
    rw [piecewiseSize_initial_of_nonpos h₁ ht, piecewiseSize_initial_of_nonpos h₂ ht,
      ← epochJumpFunctional_initial h₁, ← epochJumpFunctional_initial h₂, hJump]
  have ht' := lt_of_not_ge ht
  obtain ⟨l₁, hl₁, hl₁t, hwindow₁⟩ := left_epoch_window h₁ ht'
  obtain ⟨l₂, hl₂, hl₂t, hwindow₂⟩ := left_epoch_window h₂ ht'
  let s := max l₁ l₂
  have hst : s < t := max_lt hl₁t hl₂t
  have hs : 0 ≤ s := hl₁.trans (le_max_left ..)
  have hsub₁ := (isSizeFunction_piecewiseSize h₁).cumIntensity_sub hs ht'.le
  have hsub₂ := (isSizeFunction_piecewiseSize h₂).cumIntensity_sub hs ht'.le
  rw [hclock ht'.le, hclock hs, hwindow₁ s (le_max_left ..) hst.le] at hsub₁
  rw [hwindow₂ s (le_max_right ..) hst.le] at hsub₂
  have hEq := hsub₂.symm.trans hsub₁
  field_simp [(piecewiseSize_pos h₁ t).ne', (piecewiseSize_pos h₂ t).ne'] at hEq
  exact mul_left_cancel₀ (sub_pos.mpr hst).ne' hEq

private theorem shifted_coalRate_strictMono :
    StrictMono fun j : ℕ => (coalRate (j + 2) : ℝ) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [coalRate_cast_eq_choose, coalRate_cast_eq_choose]
  have h : (j + 1 + 2).choose 2 = (j + 2).choose 1 + (j + 2).choose 2 := by
    rw [show j + 1 + 2 = j + 2 + 1 by omega, Nat.choose_succ_succ]
  exact_mod_cast (show (j + 2).choose 2 < (j + 1 + 2).choose 2 by
    rw [h, Nat.choose_one_right]
    omega)

/-- Source: bhaskar_song2014. -/
theorem piecewiseSize_eq_of_epoch_mean_sfs {K L n : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b) (hn : K + L + 2 ≤ n)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0)
    (hm : ∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) =
        ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize L d b) θ) :
    piecewiseSize K c a = piecewiseSize L d b := by
  let ν₁ := piecewiseSize K c a
  let ν₂ := piecewiseSize L d b
  have hI₁ : IntegrableOn (fun t => Real.exp (-cumIntensity ν₁ t)) (Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize h₁ (one_pos : (0 : ℝ) < 1)).1
  have hI₂ : IntegrableOn (fun t => Real.exp (-cumIntensity ν₂ t)) (Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize h₂ (one_pos : (0 : ℝ) < 1)).1
  let m := n - 1
  have hm' : kingmanMeanSfs m ν₁ θ = kingmanMeanSfs m ν₂ θ := by
    funext i
    have hi := i.isLt
    have hn' : m + 1 = n := by unfold m; omega
    unfold kingmanMeanSfs
    rw [hn']
    exact hm (m - (i : ℕ)) (by omega) (by omega)
  have hc : kingmanClockMoments m ν₁ = kingmanClockMoments m ν₂ := by
    rw [← kingmanClockToSfsEquiv_symm_mean (isSizeFunction_piecewiseSize h₁) hI₁ m θ hθ,
      ← kingmanClockToSfsEquiv_symm_mean (isSizeFunction_piecewiseSize h₂) hI₂ m θ hθ,
      hm']
  classical
  let r (i : Fin m) : ℝ := (coalRate ((i : ℕ) + 2) : ℝ)
  let R : Finset ℝ := univ.image r
  have hr : Function.Injective r := fun _ _ he =>
    Fin.ext (shifted_coalRate_strictMono.injective he)
  have hR : R.card = m := by
    unfold R
    rw [Finset.card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  apply piecewiseSize_eq_of_epoch_clock_samples h₁ h₂ R (by rw [hR]; unfold m; omega)
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    unfold r
    exact_mod_cast (coalRate_pos (by omega : 2 ≤ (i : ℕ) + 2))
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact congrFun hc i

end Rhone.Statistics.Identifiability
