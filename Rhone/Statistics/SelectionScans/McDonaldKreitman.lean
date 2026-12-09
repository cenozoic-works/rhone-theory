/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherSampleInformation
public import Rhone.Probability.FiniteTailPValue

/-! # Mc donald kreitman -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.McDonaldKreitman
open Finset Rhone.MarkovChain Rhone.Probability.FiniteTailPValue
open Rhone.Statistics.WrightFisherSampleInformation

def nullMass (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1)) (k : ℕ) : ℝ :=
  if hk : k ≤ m then (hypergeometricObservation N m hm j).mass ⟨k, by omega⟩ else 0

def nullJoint (N m : ℕ) (j : Fin (N + 1)) (p : ℝ) (k : ℕ) : ℝ :=
  binomRow j.val p k * binomRow (N - j.val) p (m - k)

theorem nullJoint_factor (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1)) (p : ℝ)
    (k : ℕ) (hk : k ≤ m) :
    nullJoint N m j p k = binomRow N p m * nullMass N m hm j k := by
  have hd : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  simp only [nullJoint, nullMass, dite_eq_left hk, hypergeometricObservation, binomRow]
  by_cases h₁ : k ≤ j.val
  · by_cases h₂ : m - k ≤ N - j.val
    · have hs : j.val - k + (N - j.val - (m-k)) = N-m := by have := j.is_le; omega
      have hp : k+(m-k)=m := by omega
      have hpw : p ^ m = p ^ k * p ^ (m-k) := by rw [← pow_add, hp]
      have hqw : (1-p) ^ (N-m) = (1-p) ^ (j.val-k) * (1-p) ^ (N-j.val-(m-k)) := by
        rw [← pow_add, hs]
      rw [hpw, hqw]
      field_simp [hd]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h₂)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h₁)]
    simp

theorem nullMass_total (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1)) :
    (∑ k ∈ range (m + 1), nullMass N m hm j k) = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [nullMass, dite_eq_left (Fin.is_le _)] using
    (hypergeometricObservation N m hm j).total

theorem nullJoint_margin (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1)) (p : ℝ) :
    (∑ k ∈ range (m + 1), nullJoint N m j p k) = binomRow N p m := by
  calc
    _ = ∑ k ∈ range (m+1), binomRow N p m * nullMass N m hm j k := by
      apply sum_congr rfl
      intro k hk
      exact nullJoint_factor N m hm j p k (by simpa using hk)
    _ = _ := by rw [← mul_sum, nullMass_total, mul_one]

theorem conditional_null (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1))
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (k : ℕ) (hk : k ≤ m) :
    nullJoint N m j p k / (∑ l ∈ range (m + 1), nullJoint N m j p l) =
      ((j.val.choose k : ℝ) * ((N-j.val).choose (m-k) : ℝ)) / (N.choose m : ℝ) := by
  have hd : 0 < binomRow N p m := by
    unfold binomRow
    have hc : 0 < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
    positivity
  rw [nullJoint_margin N m hm j p, nullJoint_factor N m hm j p k hk]
  rw [mul_comm, mul_div_cancel_right₀ _ hd.ne']
  simp [nullMass, hk, hypergeometricObservation]

def pValue (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1)) (k : ℕ) : ℝ :=
  upperTail m (nullMass N m hm j) k

theorem pValue_calibration (N m : ℕ) (hm : m ≤ N) (j : Fin (N + 1))
    {α : ℝ} (hα : 0 ≤ α) :
    (∑ k ∈ range (m + 1), if pValue N m hm j k ≤ α then nullMass N m hm j k else 0) ≤ α := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hw (k : ℕ) : 0 ≤ nullMass N m hm j k := by
    unfold nullMass
    split_ifs
    · exact (hypergeometricObservation N m hm j).nonneg _
    · exact le_rfl
  have hupper : upperRejectionMass m (nullMass N m hm j) (α + ε) ≤ α + ε :=
    upper_pvalue_mass_le (fun k _ => hw k) (by positivity)
  refine le_trans ?_ hupper
  unfold upperRejectionMass
  apply sum_le_sum
  intro k _
  by_cases ht : pValue N m hm j k ≤ α
  · have ht' : upperTail m (nullMass N m hm j) k < α + ε := lt_of_le_of_lt ht (by linarith)
    simp [ht, ht']
  · simp only [ite_eq_right ht]
    split_ifs <;> first | exact hw k | exact le_rfl

end Rhone.Statistics.McDonaldKreitman
