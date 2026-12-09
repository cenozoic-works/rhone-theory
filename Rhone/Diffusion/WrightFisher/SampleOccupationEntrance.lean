/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.OccupationEntrance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Binomial sample stopped occupation entrance intensity -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem integral_neutral_binomial_monomial (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∫ y in (0 : ℝ)..1, y ^ (k - 1) * (1 - y) ^ (n - k)) =
      ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ) / (n.factorial : ℝ) := by
  have hbeta (b a : ℕ) :
      (∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ b) =
        (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
    induction b generalizing a with
    | zero =>
      simp only [pow_zero, mul_one, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_zero,
        Nat.cast_one, add_zero]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [show ((a : ℝ) + 1) ≠ 0 by positivity,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
    | succ b ih =>
      have hderiv (x : ℝ) : HasDerivAt
          (fun y : ℝ => y ^ (a + 1) * (1 - y) ^ (b + 1))
          (((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1)) -
            ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b)) x := by
        convert ((hasDerivAt_id x).pow (a + 1)).mul
          (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (b + 1)) using 1
        · ext y
          simp
        · simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.add_sub_cancel,
            Nat.cast_add, Nat.cast_one, mul_one, zero_sub]
          ring_nf
      have hia : IntervalIntegrable
          (fun x : ℝ => ((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1))) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hib : IntervalIntegrable
          (fun x : ℝ => ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hderiv x) (hia.sub hib)
      simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero,
        zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero] at ht
      rw [intervalIntegral.integral_sub hia hib,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (a + 1)]
        at ht
      apply mul_left_cancel₀ (show ((a : ℝ) + 1) ≠ 0 by positivity)
      calc
        ((a : ℝ) + 1) * (∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ (b + 1)) =
            ((b : ℝ) + 1) *
              (((a + 1).factorial : ℝ) * (b.factorial : ℝ) /
                ((a + 1 + b + 1).factorial : ℝ)) := sub_eq_zero.mp ht
        _ = ((a : ℝ) + 1) *
            ((a.factorial : ℝ) * ((b + 1).factorial : ℝ) /
              ((a + (b + 1) + 1).factorial : ℝ)) := by
          rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
            Nat.factorial_succ a, Nat.factorial_succ b]
          push_cast
          ring_nf
  have htotal : k - 1 + (n - k) + 1 = n := by omega
  simpa only [htotal] using hbeta (n - k) (k - 1)

/-- Source: durrett2008, “sec. 7.11, pp. 301–302”. -/
theorem integral_neutral_binomial_sampling_density
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∫ y in (0 : ℝ)..1,
      (n.choose k : ℝ) * y ^ (k - 1) * (1 - y) ^ (n - k)) = 1 / (k : ℝ) := by
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_neutral_binomial_monomial n k hk hkn]
  have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hp : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
  rw [← hp] at hfac
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  nlinarith [hfac]

/-- Source: durrett2008, “eq. (7.60), pp. 298–299; durrett2008, sec. 7.11, pp. 301–302”. -/
theorem wrightFisher_selected_binomial_occupation_entrance_exists
    (sigma : ℝ) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    let rho : ℝ → ℝ := fun y =>
      deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
        IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta)) ∧
      ∀ theta : ℝ, 0 ≤ theta → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        IntervalIntegrable
          (fun y => rho y * ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)))
          volume 0 1 ∧
        (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            (n.choose k : ℝ) * (w t.toNNReal) ^ k *
              (1 - w t.toNNReal) ^ (n - k)) (P delta)) ∧
        Filter.Tendsto
          (fun delta : ℝ => (theta * deriv h 0 / (2 * h delta)) *
            (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
              (n.choose k : ℝ) * (w t.toNNReal) ^ k *
                (1 - w t.toNNReal) ^ (n - k)) ∂P delta))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (theta * (∫ y in (0 : ℝ)..1,
            rho y * ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))))) := by
  classical
  dsimp only
  obtain ⟨P, hP, htests⟩ :=
    wrightFisher_selected_polynomial_occupation_entrance_exists sigma
  refine ⟨P, hP, ?_⟩
  intro theta htheta n k hk hkn
  let q : Polynomial ℝ :=
    C (n.choose k : ℝ) * X ^ k * (1 - X) ^ (n - k)
  have hqeval (y : ℝ) : q.eval y = (n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k) := by
    simp [q]
  have hqzero : q.eval 0 = 0 := by
    rw [hqeval]
    simp [show k ≠ 0 by omega]
  obtain ⟨hi, hocc, hlim⟩ := htests q hqzero
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hqeval] using hi
  · simpa only [hqeval] using hocc
  · simpa only [hqeval, mul_div_assoc, mul_assoc] using hlim.const_mul theta

/-- Source: durrett2008, “Example 7.37, p. 299; durrett2008, sec. 7.11, pp. 301–302”. -/
theorem wrightFisher_neutral_binomial_occupation_entrance_exists :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
        IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 delta (P delta)) ∧
      ∀ theta : ℝ, 0 ≤ theta → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            (n.choose k : ℝ) * (w t.toNNReal) ^ k *
              (1 - w t.toNNReal) ^ (n - k)) (P delta)) ∧
        Filter.Tendsto
          (fun delta : ℝ => (theta / (2 * delta)) *
            (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
              (n.choose k : ℝ) * (w t.toNNReal) ^ k *
                (1 - w t.toNNReal) ^ (n - k)) ∂P delta))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (theta / (k : ℝ))) := by
  classical
  obtain ⟨P, hP, htests⟩ := wrightFisher_selected_binomial_occupation_entrance_exists 0
  refine ⟨P, hP, ?_⟩
  intro theta htheta n k hk hkn
  obtain ⟨hi, hocc, hlim⟩ := htests theta htheta n k hk hkn
  refine ⟨hocc, ?_⟩
  have hneutral :
      (∫ y in (0 : ℝ)..1,
        (deriv (kimuraFixationFn 0) 0 * (1 - kimuraFixationFn 0 y) /
          (y * (1 - y) * deriv (kimuraFixationFn 0) y)) *
            ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))) = 1 / (k : ℝ) := by
    rw [← integral_neutral_binomial_sampling_density n k hk hkn]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    simp only [kimuraFixationFn_zero_left, deriv_id'', one_mul]
    have hpow : y ^ k = y ^ (k - 1) * y := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    rw [hpow]
    field_simp [hy.1.ne', (sub_pos.mpr hy.2).ne']
  dsimp only at hlim
  rw [hneutral] at hlim
  simpa only [kimuraFixationFn_zero_left, deriv_id'', mul_one, mul_one_div] using hlim

end Rhone.Diffusion
