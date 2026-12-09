/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathPathLaw
public import Rhone.MarkovChain.JumpProcesses.AbsorbingDetailedBalance

/-! # Zero-truncated Poisson equilibrium for the mutation-free degree process -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

noncomputable def wfDegreeInvariantMass (b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((2 * b) ^ n / n.factorial) / (Real.exp (2 * b) - 1)

variable (b : ℝ) (hb : 0 < b)

@[simp]
theorem wfDegreeInvariantMass_zero : wfDegreeInvariantMass b 0 = 0 := by
  simp [wfDegreeInvariantMass]

include hb in
theorem wfDegreeInvariantMass_pos {n : ℕ} (hn : 0 < n) :
    0 < wfDegreeInvariantMass b n := by
  rw [wfDegreeInvariantMass, ite_eq_right hn.ne']
  have hb2 : 0 < 2 * b := by positivity
  exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb2))

include hb in
theorem wfDegreeInvariantMass_nonneg (n : ℕ) : 0 ≤ wfDegreeInvariantMass b n := by
  cases n with
  | zero => simp
  | succ n => exact (wfDegreeInvariantMass_pos b hb n.succ_pos).le

include hb in
theorem hasSum_wfDegreeInvariantMass : HasSum (wfDegreeInvariantMass b) 1 := by
  have hE := NormedSpace.expSeries_div_hasSum_exp (2 * b)
  rw [← Real.exp_eq_exp_ℝ] at hE
  have h := hE.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have hB : Real.exp (2 * b) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hS := h.div_const (Real.exp (2 * b) - 1)
  rw [div_self hB] at hS
  refine hS.congr_fun fun n => ?_
  cases n with
  | zero => simp [wfDegreeInvariantMass]
  | succ n => simp [wfDegreeInvariantMass]

include hb in
theorem wfDegreeInvariantMass_detailedBalance_succ (n : ℕ) :
    wfDegreeInvariantMass b n * (b * (n : ℝ)) =
      wfDegreeInvariantMass b (n + 1) * wfMomentRate (n + 1) := by
  cases n with
  | zero => simp [wfMomentRate]
  | succ n =>
    simp only [wfDegreeInvariantMass, Nat.succ_ne_zero, ite_false, wfMomentRate, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hF := Nat.factorial_ne_zero n
    have hB : Real.exp (2 * b) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
    field_simp
    ring

private theorem wfTruncatedDualMatrix_noMutation_live (K : ℕ) (i j : Fin (K + 1)) :
    wfTruncatedDualMatrix b 0 0 K (some i) (some j) =
      wfMomentRate i.val * ((if j.val = i.val - 1 then 1 else 0) - (if j = i then 1 else 0)) +
      b * (i.val : ℝ) * ((if j.val = i.val + 1 then 1 else 0) - (if j = i then 1 else 0)) := by
  have hDown : some j = wfTruncatedDualDown i ↔ j.val = i.val - 1 := by
    simp [wfTruncatedDualDown, Fin.ext_iff]
  have hUp : some j = wfTruncatedDualUp i ↔ j.val = i.val + 1 := by
    unfold wfTruncatedDualUp
    split
    · simp [Fin.ext_iff]
    · simp only [Option.some_ne_none, false_iff]
      omega
  simp [wfTruncatedDualMatrix, hDown, hUp]

include hb in
theorem wfTruncatedDualMatrix_noMutation_live_detailedBalance (K : ℕ) (i j : Fin (K + 1)) :
    wfDegreeInvariantMass b i.val * wfTruncatedDualMatrix b 0 0 K (some i) (some j) =
      wfDegreeInvariantMass b j.val * wfTruncatedDualMatrix b 0 0 K (some j) (some i) := by
  by_cases hEq : i = j
  · subst j; rfl
  have hVal : i.val ≠ j.val := fun h => hEq (Fin.ext h)
  rw [wfTruncatedDualMatrix_noMutation_live, wfTruncatedDualMatrix_noMutation_live]
  simp only [hEq, Ne.symm hEq, ite_false, sub_zero]
  by_cases hUp : j.val = i.val + 1
  · have hD : i.val = j.val - 1 := by omega
    have hN : j.val ≠ i.val - 1 := by omega
    have hN' : i.val ≠ j.val + 1 := by omega
    rw [ite_eq_right hN, ite_eq_left hUp, ite_eq_left hD, ite_eq_right hN']
    simp only [mul_zero, mul_one, zero_add, add_zero]
    rw [hUp]
    exact wfDegreeInvariantMass_detailedBalance_succ b hb i.val
  · by_cases hDown : i.val = j.val + 1
    · have hD : j.val = i.val - 1 := by omega
      have hN : i.val ≠ j.val - 1 := by omega
      rw [ite_eq_left hD, ite_eq_right hUp, ite_eq_right hN, ite_eq_left hDown]
      simp only [mul_zero, mul_one, zero_add, add_zero]
      rw [hDown]
      exact (wfDegreeInvariantMass_detailedBalance_succ b hb j.val).symm
    · have h₁ : j.val ≠ i.val - 1 := by omega
      have h₂ : i.val ≠ j.val - 1 := by omega
      simp only [hUp, hDown, h₁, h₂, ite_false, mul_zero, add_zero]

theorem wfUnboundedTransition_noMutation_detailedBalance (x y : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfDegreeInvariantMass b x * wfUnboundedTransition b 0 hb.le le_rfl t x y =
      wfDegreeInvariantMass b y * wfUnboundedTransition b 0 hb.le le_rfl t y x := by
  have h₁ := (tendsto_wfDualCapRateChain_semigroup b 0 hb le_rfl x y ht).const_mul
    (wfDegreeInvariantMass b x)
  have h₂ := (tendsto_wfDualCapRateChain_semigroup b 0 hb le_rfl y x ht).const_mul
    (wfDegreeInvariantMass b y)
  apply tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop y] with K hx hy
  let R := wfTruncatedDualChain b 0 0 hb.le le_rfl le_rfl K
  let e := wfDualCapEquiv K
  let i : Fin (K + 1) := ⟨x, by omega⟩
  let j : Fin (K + 1) := ⟨y, by omega⟩
  have he (m : ℕ) (hm : m ≤ K) :
      e (wfDualCapStart K m) = some ⟨m, by omega⟩ := by
    simpa only [e, wfDualCapStart, min_eq_left hm] using
      wfDualCapEquiv_apply_of_le (wfDualCapStart K m) (min_le_right m K)
  have hR (x y : ℕ) (hx : x ≤ K) (hy : y ≤ K) :
      (R.relabel e).semigroup t (wfDualCapStart K x) (wfDualCapStart K y) =
        R.semigroup t (some ⟨x, by omega⟩) (some ⟨y, by omega⟩) := by
    rw [(R.relabel_lumps e).semigroup_apply_of_injective e.injective, he x hx, he y hy]
  change wfDegreeInvariantMass b y *
      (R.relabel e).semigroup t (wfDualCapStart K y) (wfDualCapStart K x) =
    wfDegreeInvariantMass b x *
      (R.relabel e).semigroup t (wfDualCapStart K x) (wfDualCapStart K y)
  rw [hR x y hx hy, hR y x hy hx]
  exact (R.semigroup_live_detailedBalance (fun k => wfDegreeInvariantMass b k.val)
    (fun _ => rfl) (wfTruncatedDualMatrix_noMutation_live_detailedBalance b hb K) t i j).symm

theorem hasSum_wfDegreeInvariantMass_transition (y : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun x => wfDegreeInvariantMass b x * wfUnboundedTransition b 0 hb.le le_rfl t x y)
      (wfDegreeInvariantMass b y) := by
  have h := (hasSum_wfUnboundedTransition b 0 hb.le le_rfl y ht).mul_left
    (wfDegreeInvariantMass b y)
  rw [mul_one] at h
  exact h.congr_fun fun x => wfUnboundedTransition_noMutation_detailedBalance b hb x y ht

theorem wfUnboundedTransition_noMutation_positive_closed (x : ℕ) (hx : 0 < x)
    {t : ℝ} (ht : 0 ≤ t) : wfUnboundedTransition b 0 hb.le le_rfl t x 0 = 0 := by
  have h := wfUnboundedTransition_noMutation_detailedBalance b hb x 0 ht
  rw [wfDegreeInvariantMass_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (wfDegreeInvariantMass_pos b hb hx).ne'

end Rhone.Diffusion
