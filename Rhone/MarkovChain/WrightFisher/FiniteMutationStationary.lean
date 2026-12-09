/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.CoreBridge
public import Rhone.MarkovChain.BiallelicReset
public import Rhone.MarkovChain.StationaryLaw
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exact stationary mutation moments on the finite Wright–Fisher grid -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.WrightFisherFiniteMutation

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {N : ℕ}

def frequency (i : Fin (N + 1)) : ℝ := (i.val : ℝ) / N

def offspringProbability (u v x : ℝ) : ℝ := u * (1 - x) + (1 - v) * x

theorem frequency_mem (hN : 0 < N) (i : Fin (N + 1)) : frequency i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).2 (by exact_mod_cast Fin.is_le i)⟩

theorem offspringProbability_pos_lt_one {u v x : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < offspringProbability u v x ∧ offspringProbability u v x < 1 := by
  have ha (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * (1 - x) + b * x := by
    by_cases h : x = 1
    · simpa [h] using hb
    exact add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hx.2 h)))
      (mul_nonneg hb.le hx.1)
  exact ⟨ha u (1-v) hu (by linarith), by
    have h := ha (1-u) v (by linarith) hv
    unfold offspringProbability
    linarith⟩

def chain (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    FinChain (Fin (N + 1)) where
  P i j := binomRow N (offspringProbability u v (frequency i)) j.val
  nonneg i j := by
    obtain ⟨h0,h1⟩ := offspringProbability_pos_lt_one hu hu' hv hv' (frequency_mem hN i)
    exact binomRow_nonneg h0.le h1.le _
  row_sum i := by
    rw [Fin.sum_univ_eq_sum_range (f := binomRow N (offspringProbability u v (frequency i)))]
    exact sum_binomRow N _

theorem chain_P_eq_mutationRow (hN : 0 < N) (u v : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) (i j : Fin (N + 1)) :
    (chain hN u v hu hu' hv hv').P i j =
      BiallelicReset.wfMutationRow N (frequency i) v u j.val := by
  change binomRow N (offspringProbability u v (frequency i)) j.val = _
  unfold BiallelicReset.wfMutationRow offspringProbability
  congr 1
  simp [BiallelicReset.transition]
  ring

theorem chain_P_pos (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (i j : Fin (N + 1)) :
    0 < (chain hN u v hu hu' hv hv').P i j := by
  obtain ⟨h0,h1⟩ := offspringProbability_pos_lt_one hu hu' hv hv' (frequency_mem hN i)
  change 0 < binomRow N (offspringProbability u v (frequency i)) j.val
  unfold binomRow
  have hc : (0 : ℝ) < N.choose j.val := by exact_mod_cast Nat.choose_pos (Fin.is_le j)
  positivity

theorem chain_first_second (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (i : Fin (N + 1)) :
    let C := chain hN u v hu hu' hv hv'
    let p := offspringProbability u v (frequency i)
    C.expect frequency i = p ∧
      C.expect (fun j => (frequency j) ^ 2) i = p / N + (1 - 1 / (N : ℝ)) * p ^ 2 := by
  intro C p
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · change (∑ j : Fin (N + 1), binomRow N p j.val * ((j.val : ℝ) / N)) = p
    simp only [← mul_div_assoc]
    rw [← sum_div]
    rw [Fin.sum_univ_eq_sum_range (f := fun j => binomRow N p j * (j : ℝ)), sum_binomRow_mul]
    field_simp
  · change (∑ j : Fin (N + 1), binomRow N p j.val * ((j.val : ℝ) / N) ^ 2) = _
    simp only [div_pow, ← mul_div_assoc]
    rw [← sum_div]
    simp only [pow_two]
    rw [Fin.sum_univ_eq_sum_range (f := fun j => binomRow N p j * ((j : ℝ) * j)),
      show (∑ j ∈ range (N+1), binomRow N p j * ((j : ℝ) * j)) = _ from
        (by simpa only [mul_assoc] using sum_binomRow_mul_mul N p)]
    field_simp
    ring

theorem expectation_stationary {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (π f : S → ℝ) (h : π ᵥ* C.P = π) :
    (∑ i, π i * C.expect f i) = ∑ j, π j * f j := by
  simp only [FinChain.expect_apply, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  exact congrArg (· * f j) (congrFun h j)

theorem chain_stationary (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) :
    let C := chain hN u v hu hu' hv hv'
    ∃! π : Fin (N + 1) → ℝ, (∀ j, 0 < π j) ∧ ∑ j, π j = 1 ∧ π ᵥ* C.P = π := by
  intro C
  obtain ⟨π, hπ, hs, he⟩ := C.exists_stationary_probability
  have hP := chain_P_pos hN u v hu hu' hv hv'
  have helper (r : Fin (N + 1) → ℝ) (hr : ∀ j, 0 ≤ r j) (hsr : ∑ j, r j = 1)
      (her : r ᵥ* C.P = r) : IsPositiveMatrixEigenlaw C.P 1 r := by
    apply isPositiveMatrixEigenlaw_of_nonneg hP hr hsr
    intro j
    simpa only [vecMul,dotProduct,one_mul] using congrFun her j
  have heπ := helper π hπ hs he
  exact ⟨π, ⟨heπ.2.1,hs,he⟩,fun q hq =>
    (isPositiveMatrixEigenlaw_unique hP (helper q (fun j => (hq.1 j).le) hq.2.1 hq.2.2) heπ).2⟩

private theorem weighted_scalar (π f : Fin (N + 1) → ℝ) (a : ℝ) :
    (∑ i, π i * (a * f i)) = a * ∑ i, π i * f i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem weighted_constant (π : Fin (N + 1) → ℝ) (hπ : ∑ i, π i = 1) (a : ℝ) :
    (∑ i, π i * a) = a := by rw [← sum_mul, hπ, one_mul]

theorem chain_stationary_mean (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (π : Fin (N + 1) → ℝ) (hs : ∑ j, π j = 1)
    (he : π ᵥ* (chain hN u v hu hu' hv hv').P = π) :
    (∑ i, π i * frequency i) = u / (u + v) := by
  have h := expectation_stationary _ π frequency he
  simp_rw [(chain_first_second hN u v hu hu' hv hv' _).1] at h
  have hφ (x : ℝ) : offspringProbability u v x = u + (1 - u - v) * x := by
    unfold offspringProbability
    ring
  simp only [hφ, mul_add, sum_add_distrib, weighted_constant π hs,
    weighted_scalar π frequency] at h
  apply (eq_div_iff (show u + v ≠ 0 by positivity)).2
  linear_combination -h

theorem chain_stationary_variance (hN : 0 < N) (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (π : Fin (N + 1) → ℝ) (hs : ∑ j, π j = 1)
    (he : π ᵥ* (chain hN u v hu hu' hv hv').P = π) :
    let m := u / (u + v)
    (∑ i, π i * (frequency i - m) ^ 2) =
      m * (1 - m) / ((N : ℝ) - ((N : ℝ) - 1) * (1 - u - v) ^ 2) := by
  intro m
  let r := 1 - u - v
  let p (i : Fin (N + 1)) := offspringProbability u v (frequency i)
  let q := ∑ i, π i * (frequency i) ^ 2
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm : (∑ i, π i * frequency i) = m := chain_stationary_mean hN u v hu hu' hv hv' π hs he
  have hm' : u + r * m = m := by
    dsimp [m, r]
    field_simp [show u + v ≠ 0 by positivity]
    ring
  have hp (i : Fin (N + 1)) : p i = u + r * frequency i := by
    dsimp [p, r, offspringProbability]
    ring
  have hmean : ∑ i, π i * p i = m := by
    simp only [hp, mul_add, sum_add_distrib, weighted_constant π hs,
      weighted_scalar π frequency, hm, hm']
  have hsq : (∑ i, π i * (p i) ^ 2) = u ^ 2 + (2 * u * r) * m + r ^ 2 * q := by
    have ha (i : Fin (N + 1)) :
        (p i) ^ 2 = u ^ 2 + (2 * u * r) * frequency i + r ^ 2 * (frequency i) ^ 2 := by
      rw [hp]
      ring
    simp only [ha, mul_add, sum_add_distrib, weighted_constant π hs,
      weighted_scalar π frequency, weighted_scalar π (fun i => (frequency i) ^ 2), hm, q]
  have he2 : q = m / N + (1 - 1 / (N : ℝ)) *
      (u ^ 2 + (2 * u * r) * m + r ^ 2 * q) := by
    have h := expectation_stationary _ π (fun j => (frequency j) ^ 2) he
    simp_rw [(chain_first_second hN u v hu hu' hv hv' _).2] at h
    change (∑ i, π i * (p i / N + (1 - 1 / (N : ℝ)) * (p i) ^ 2)) = q at h
    rw [show (∑ i, π i * (p i / N + (1 - 1 / (N : ℝ)) * (p i) ^ 2)) =
        m / N + (1 - 1 / (N : ℝ)) * ∑ i, π i * (p i) ^ 2 by
      simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, hmean,
        weighted_scalar π (fun i => (p i) ^ 2)]] at h
    rw [hsq] at h
    exact h.symm
  have hm2 : u ^ 2 + (2 * u * r) * m + r ^ 2 * m ^ 2 = m ^ 2 := by
    calc _ = (u + r * m) ^ 2 := by ring
      _ = _ := by rw [hm']
  have hcentered : (∑ i, π i * (frequency i - m) ^ 2) = q - m ^ 2 := by
    have hpoint (i : Fin (N + 1)) :
        (frequency i - m) ^ 2 = (frequency i) ^ 2 + (-2 * m) * frequency i + m ^ 2 := by ring
    simp only [hpoint, mul_add, sum_add_distrib, weighted_constant π hs,
      weighted_scalar π frequency, hm, q]
    ring
  have hvar : (1 - (1 - 1 / (N : ℝ)) * r ^ 2) * (q - m ^ 2) = m * (1 - m) / N := by
    linear_combination he2 + (1 - 1 / (N : ℝ)) * hm2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr1 : 0 ≤ 1 - r := by dsimp [r]; linarith
  have hr2 : 0 ≤ 1 + r := by dsimp [r]; linarith
  have hsquare : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr1 hr2]
  have hpositive : 0 < (N : ℝ) - ((N : ℝ) - 1) * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsquare (show 0 ≤ (N : ℝ) - 1 by linarith)]
  change (∑ i, π i * (frequency i - m) ^ 2) =
    m * (1 - m) / ((N : ℝ) - ((N : ℝ) - 1) * r ^ 2)
  rw [hcentered]
  apply (eq_div_iff hpositive.ne').2
  field_simp [hn] at hvar
  linear_combination hvar

def frequencyLaw (π : Fin (N + 1) → ℝ) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (π i) • Measure.dirac (frequency i)

theorem frequencyLaw_probability (π : Fin (N + 1) → ℝ)
    (hn : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1) : frequencyLaw π Set.univ = 1 := by
  unfold frequencyLaw
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => hn g), hs, ENNReal.ofReal_one]

theorem frequencyLaw_atom (π : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hπ : 0 < π i) :
    0 < frequencyLaw π {frequency i} := by
  have hm := Measure.le_sum (fun j => ENNReal.ofReal (π j) • Measure.dirac (frequency j)) i
  have hle := hm {frequency i}
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    mul_one] at hle
  exact (ENNReal.ofReal_pos.mpr hπ).trans_le hle

theorem frequencyLaw_endpoints (hN : 0 < N) (π : Fin (N + 1) → ℝ) (hπ : ∀ j, 0 < π j) :
    0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h0 := frequencyLaw_atom π 0 (hπ 0)
  have h1 := frequencyLaw_atom π (Fin.last N) (hπ _)
  simpa [frequency, hn] using And.intro h0 h1

theorem haploid_frequency_not_density (hN : 0 < N) (u v : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C := chain hN u v hu hu' hv hv'
    ∃! π : Fin (N + 1) → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* C.P = π ∧
      0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} ∧
      ¬ frequencyLaw π ≪ volume := by
  intro C
  obtain ⟨π, hπ, huniq⟩ := chain_stationary hN u v hu hu' hv hv'
  have h := frequencyLaw_endpoints hN π hπ.1
  refine ⟨π, ⟨hπ.1, hπ.2.1, hπ.2.2, h.1, h.2, ?_⟩, ?_⟩
  · intro hac
    exact h.1.ne' (hac (show volume ({0} : Set ℝ) = 0 from measure_singleton _))
  · intro q hq
    exact huniq q ⟨hq.1, hq.2.1, hq.2.2.1⟩

theorem diploid_frequency_not_density {adults : ℕ} (hD : 0 < adults) (u v : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C := chain (N := 2 * adults) (by omega) u v hu hu' hv hv'
    ∃! π : Fin (2 * adults + 1) → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* C.P = π ∧
      0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} ∧
      ¬ frequencyLaw π ≪ volume :=
  haploid_frequency_not_density (N := 2 * adults) (by omega) u v hu hu' hv hv'

end Rhone.MarkovChain.WrightFisherFiniteMutation
