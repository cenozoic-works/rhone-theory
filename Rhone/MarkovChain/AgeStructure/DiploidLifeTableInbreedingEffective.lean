/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.AgeStructure.DiploidAgeRenewalLimit
public import Rhone.MarkovChain.AgeStructure.DiploidLifeTableInbreeding
public import Rhone.MarkovChain.AgeStructure.DiploidTwoAgeCohorts

/-!
# Inbreeding effective size for diploid overlapping-generation life tables

Fixes the left-Perron phase-weighted scalar inbreeding observable on `diploidLifeTable`, proves
its exact finite-year scalar recursion and equality with the spectral effective size, and derives
Felsenstein's (1971) Eq. (10) generation-time inbreeding effective-size limit for aperiodic
diploid life tables (`gcd = 1`), alongside the sharp periodic-phase obstruction.

Source: felsenstein1971, pp. 582–586 and 595–596, constant life table and Eq. (10). -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Filter Matrix
open scoped Topology

/-- Left-Perron phase-weighted scalar inbreeding observable across diploid age pairs. -/
def weightedIdentity {L : ℕ} (v F : Phase L → ℝ) : ℝ :=
  ∑ x, v x * F x

/-- Relative survivorship `l_j = c_j / c_0` of cohort age `j` in a constant life table. -/
noncomputable def survivorship {L : ℕ} (c : Age L → ℕ) (j : Age L) : ℝ :=
  (c j : ℝ) / (c 0 : ℝ)

/-- Integer cohort census schedule `N_j(n) = (n + 1) * c_j`. -/
def scaledCohort {L : ℕ} (c : Age L → ℕ) (n : ℕ) (j : Age L) : ℕ :=
  (n + 1) * c j

/-- Felsenstein's (1971) Eq. (10) ratio `N_e / N_0` in terms of generation length `T`,
survivorship `l_j`, and reproductive tail mass `v_j = tailMass p j`. -/
noncomputable def felsensteinRatio {L : ℕ} (p : Age L → ℝ) (c : Age L → ℕ) : ℝ :=
  generationLength p /
    (1 + ∑ j : Fin L,
      (1 / survivorship c j.succ - 1 / survivorship c j.castSucc) * (tailMass p j.succ) ^ 2)

theorem survivorship_zero {L : ℕ} {c : Age L → ℕ} (h0 : 0 < c 0) :
    survivorship c 0 = 1 := by
  unfold survivorship
  have hc0 : (c 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  exact div_self hc0

theorem survivorship_pos {L : ℕ} {c : Age L → ℕ} (hc : ∀ j, 0 < c j) (j : Age L) :
    0 < survivorship c j := by
  unfold survivorship
  have hj : (0 : ℝ) < c j := by exact_mod_cast hc j
  have h0 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
  exact div_pos hj h0

theorem scaledCohort_pos {L : ℕ} {c : Age L → ℕ} (hc : ∀ j, 0 < c j) (n : ℕ) (j : Age L) :
    0 < scaledCohort c n j :=
  Nat.mul_pos (Nat.succ_pos n) (hc j)

theorem scaledCohort_antitone {L : ℕ} {c : Age L → ℕ} (hAnti : Antitone c) (n : ℕ) :
    Antitone (scaledCohort c n) := by
  intro i j hij
  exact Nat.mul_le_mul_left (n + 1) (hAnti hij)

theorem diploidCollision_scaledCohort {L : ℕ} {c : Age L → ℕ} (hc : ∀ j, 0 < c j)
    (n : ℕ) (j : Age L) :
    diploidCollision (scaledCohort c n) j =
      (1 / (2 * ((scaledCohort c n 0 : ℕ) : ℝ))) * (1 / survivorship c j) := by
  unfold diploidCollision scaledCohort survivorship
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h0 : (c 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc 0).ne'
  have hj : (c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc j).ne'
  push_cast
  field_simp

/-- Under a left Perron eigenlaw `v ᵥ* K = r • v` with `∑ v = 1`, one annual diploid life-table
step multiplies the phase-weighted nonidentity `1 - weightedIdentity v F` by `r`. -/
theorem weightedIdentity_nonidentity_step {L : ℕ} (p q : Age L → ℝ) (hs : ∑ i, p i = 1)
    (v F0 F1 : Phase L → ℝ) (r : ℝ)
    (hv1 : ∑ x, v x = 1)
    (heig : ∀ y, ∑ x, v x * killedStep p q x y = r * v y)
    (hstep : ∀ x, F1 x = deathProb p q x + ∑ y, killedStep p q x y * F0 y) :
    1 - weightedIdentity v F1 = r * (1 - weightedIdentity v F0) := by
  have hpoint (x : Phase L) : 1 - F1 x = ∑ y, killedStep p q x y * (1 - F0 y) := by
    rw [hstep x]
    simp_rw [mul_sub, mul_one, sum_sub_distrib, killed_row_sum p hs q x]
    ring
  have hsum1 (F : Phase L → ℝ) : 1 - weightedIdentity v F = ∑ x, v x * (1 - F x) := by
    unfold weightedIdentity
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hv1]
  have hre (y : Phase L) :
      (∑ x, v x * killedStep p q x y * (1 - F0 y)) = r * (v y * (1 - F0 y)) := by
    rw [← sum_mul, heig y]
    ring
  calc
    1 - weightedIdentity v F1
      = ∑ x, v x * (1 - F1 x) := hsum1 F1
    _ = ∑ x, ∑ y, v x * killedStep p q x y * (1 - F0 y) := by
        apply sum_congr rfl
        intro x _
        rw [hpoint x, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ x, v x * killedStep p q x y * (1 - F0 y) := sum_comm
    _ = ∑ y, r * (v y * (1 - F0 y)) := sum_congr rfl fun y _ => hre y
    _ = r * ∑ y, v y * (1 - F0 y) := (mul_sum _ _ _).symm
    _ = r * (1 - weightedIdentity v F0) := by rw [hsum1 F0]

/-- Exact scalar annual inbreeding recursion for the left-Perron weighted observable. -/
theorem weightedIdentity_recursion {L : ℕ} (p q : Age L → ℝ) (hs : ∑ i, p i = 1)
    (v F0 F1 : Phase L → ℝ) (r : ℝ)
    (hv1 : ∑ x, v x = 1)
    (heig : ∀ y, ∑ x, v x * killedStep p q x y = r * v y)
    (hstep : ∀ x, F1 x = deathProb p q x + ∑ y, killedStep p q x y * F0 y) :
    weightedIdentity v F1 = (1 - r) + r * weightedIdentity v F0 := by
  have h := weightedIdentity_nonidentity_step p q hs v F0 F1 r hv1 heig hstep
  linarith

/-- Iterated horizon identity for `weightedIdentity` along `diploidLifeTable`. -/
theorem weightedIdentity_horizon {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (v : Phase L → ℝ) (r : ℝ)
    (hv1 : ∑ x, v x = 1)
    (heig : ∀ y, ∑ x, v x * killedStep p (diploidCollision N) x y = r * v y)
    (f : Phase L → ℝ) (F : ℕ → Phase L → ℝ) (hzero : F 0 = f)
    (hstep : ∀ t x, F (t + 1) x =
      (diploidLifeTable p hp hs N hN hSurvival).expect (founderIdentity (F t)) (some x))
    (t : ℕ) :
    1 - weightedIdentity v (F t) = r ^ t * (1 - weightedIdentity v f) := by
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    have hrec : ∀ x, F (t + 1) x = deathProb p (diploidCollision N) x +
        ∑ y, killedStep p (diploidCollision N) x y * F t y := fun x =>
      (hstep t x).trans (diploid_annual_identity p hp hs N hN hSurvival (F t) x)
    rw [weightedIdentity_nonidentity_step p (diploidCollision N) hs v (F t) (F (t + 1)) r
      hv1 heig hrec, ih, pow_succ']
    ring

/-- The annual diploid inbreeding effective size of the left-Perron weighted observable
equals `EffectiveSize.eigenvalueEffective r`. -/
theorem weightedIdentity_inbreedingEffective {L : ℕ} (p q : Age L → ℝ) (hs : ∑ i, p i = 1)
    (v F0 F1 : Phase L → ℝ) (r : ℝ)
    (hv1 : ∑ x, v x = 1)
    (heig : ∀ y, ∑ x, v x * killedStep p q x y = r * v y)
    (hstep : ∀ x, F1 x = deathProb p q x + ∑ y, killedStep p q x y * F0 y)
    (hF0 : weightedIdentity v F0 ≠ 1) (hr : r ≠ 1) :
    EffectiveSize.inbreedingEffective (weightedIdentity v F0) (weightedIdentity v F1) =
      EffectiveSize.eigenvalueEffective r := by
  have hrec := weightedIdentity_recursion p q hs v F0 F1 r hv1 heig hstep
  have hrec' : weightedIdentity v F1 = (1 - r) + (1 - (1 - r)) * weightedIdentity v F0 := by
    linarith
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  exact EffectiveSize.inbreeding_effective_recursion hF0 h1r hrec'

theorem inbreedingEffective_zero_one_sub (r : ℝ) :
    EffectiveSize.inbreedingEffective 0 (1 - r) = EffectiveSize.eigenvalueEffective r := by
  unfold EffectiveSize.inbreedingEffective EffectiveSize.eigenvalueEffective
  simp

/-- Felsenstein's (1971) Eq. (10) generation-time diploid inbreeding effective-size limit for a
constant finite diploid life table with aperiodic reproduction (`gcd = 1`) and integer cohort
scaling `N_j(n) = (n + 1) * c_j`. Source: felsenstein1971, pp. 582–586 and 595–596, Eq. (10). -/
theorem felsenstein_generation_inbreeding_effective_limit {L : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1)
    (c : Age L → ℕ) (hc : ∀ j, 0 < c j) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (diploidCollision (scaledCohort c n))) (r n)) ∧
      Tendsto
        (fun n => EffectiveSize.inbreedingEffective 0 (1 - (r n) ^ (generationLength p)) /
          ((scaledCohort c n 0 : ℕ) : ℝ))
        atTop (𝓝 (felsensteinRatio p c)) := by
  let κ : Age L → ℝ := fun j => 1 / survivorship c j
  have hκ : ∀ j, 0 < κ j := fun j => one_div_pos.mpr (survivorship_pos hc j)
  let ε : ℕ → ℝ := fun n => 1 / (2 * ((scaledCohort c n 0 : ℕ) : ℝ))
  have heps : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    have hpos : (0 : ℝ) < (scaledCohort c n 0 : ℕ) := by
      exact_mod_cast scaledCohort_pos hc n 0
    positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (1 / (2 * (c 0 : ℝ))) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 / (2 * (c 0 : ℝ)))).comp
        (tendsto_add_atTop_nat 1)
    refine hbase.congr fun n => ?_
    dsimp [ε, scaledCohort]
    rw [div_div]
    congr 1
    push_cast
    ring
  have hscale : ∀ n j, ε n * κ j < 1 := by
    intro n j
    have hcol := diploidCollision_scaledCohort hc n j
    change ε n * κ j < 1
    rw [← hcol]
    unfold diploidCollision
    have hge : (1 : ℝ) ≤ (scaledCohort c n j : ℕ) := by
      exact_mod_cast scaledCohort_pos hc n j
    have hpos : (0 : ℝ) < 2 * ((scaledCohort c n j : ℕ) : ℝ) := by linarith
    exact (div_lt_one hpos).mpr (by linarith)
  obtain ⟨u, r, hu0, hu1, huS, hP, hlim⟩ :=
    generation_effective_limit_of_gcd_one p κ hp hs hκ hLast hg ε hε heps hscale
  have hcol_fn (n : ℕ) : (fun j => ε n * κ j) = diploidCollision (scaledCohort c n) := by
    funext j
    exact (diploidCollision_scaledCohort hc n j).symm
  refine ⟨u, r, hu0, hu1, huS, fun n => ?_, ?_⟩
  · simpa only [hcol_fn n] using hP n
  · have hfel := felsenstein_coefficient p u κ hp hs hu1 huS
    have hκ0 : κ 0 = 1 := by
      dsimp [κ]
      rw [survivorship_zero (hc 0), div_one]
    have htarget :
        (generationLength p * ∑ j, κ j * ((u j) ^ 2 - (survivorMass p u j) ^ 2))⁻¹ =
          felsensteinRatio p c := by
      rw [hfel, hκ0, inv_div]
      rfl
    rw [htarget] at hlim
    refine hlim.congr fun n => ?_
    rw [inbreedingEffective_zero_one_sub]
    dsimp [ε]
    rw [one_div, _root_.mul_inv_rev, div_eq_mul_inv]
    calc
      2 * ((((scaledCohort c n 0 : ℕ) : ℝ))⁻¹ * 2⁻¹) *
          EffectiveSize.eigenvalueEffective ((r n) ^ generationLength p)
        = (2 * 2⁻¹) * (EffectiveSize.eigenvalueEffective ((r n) ^ generationLength p) *
            (((scaledCohort c n 0 : ℕ) : ℝ))⁻¹) := by ring
      _ = EffectiveSize.eigenvalueEffective ((r n) ^ generationLength p) *
            (((scaledCohort c n 0 : ℕ) : ℝ))⁻¹ := by
          rw [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

/-- Sharpness of the aperiodicity condition (`gcd = 1`): when all reproductive lengths share a
common divisor `d`, any phase-mismatched pair survives forever with probability `1`. -/
theorem periodic_phase_obstruction {L d : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) (t : ℕ) (x : Phase L)
    (hx : ¬ Nat.ModEq d x.1.val x.2.val) :
    (diploidLifeTable p hp hs N hN hSurvival).expectN t pairAlive (some x) = 1 :=
  phase_mismatch_survives p (diploidCollision N) hp hs
    (fun j => by unfold diploidCollision; positivity)
    (fun j => by
      have h : (1 : ℝ) ≤ N j := by exact_mod_cast hN j
      unfold diploidCollision
      exact (div_le_one (by positivity)).mpr (by linarith))
    hd t x hx

end Rhone.MarkovChain.DiploidAgePhases
