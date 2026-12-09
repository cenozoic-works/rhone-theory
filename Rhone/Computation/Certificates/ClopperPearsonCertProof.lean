/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.ClopperPearsonCert
public import Rhone.Statistics.ConfidenceIntervals.ClopperPearsonMonotone
public import Rhone.Statistics.ConfidenceIntervals.ClopperPearsonLaw
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas

/-! # Soundness of executable exact rational Clopper-Pearson certificates -/

@[expose] public section
namespace Rhone.Computation.ClopperPearsonCert
open Finset MeasureTheory ProbabilityTheory

theorem choose_eq (n k : Nat) : choose n k = (n.choose k : Rat) := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    rw [choose, ih]
    apply (div_eq_iff (by exact_mod_cast (Nat.succ_ne_zero k) : ((k+1 : Nat) : Rat) ≠ 0)).mpr
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm

theorem mass_cast (n k : Nat) (p : Rat) :
    (mass n p k : Real) = Rhone.Statistics.ClopperPearson.mass n p k := by
  simp [mass, choose_eq, Rhone.Statistics.ClopperPearson.mass]

theorem cdf_eq (n k : Nat) (p : Rat) :
    cdf n p k = ∑ j ∈ range (n+1), if j ≤ k then mass n p j else 0 := by
  unfold cdf
  rw [Fin.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j : Nat => if j ≤ k then mass n p j else 0) (n+1)

theorem survival_eq (n k : Nat) (p : Rat) :
    survival n p k = ∑ j ∈ range (n+1), if k ≤ j then mass n p j else 0 := by
  unfold survival
  rw [Fin.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j : Nat => if k ≤ j then mass n p j else 0) (n+1)

theorem cdf_cast (n k : Nat) (p : Rat) :
    (cdf n p k : Real) = Rhone.Statistics.ClopperPearson.cdf n p k := by
  rw [cdf_eq]
  change (Rat.castHom Real) _ = _
  rw [map_sum]
  simp [Rhone.Statistics.ClopperPearson.cdf, Rhone.Probability.FiniteTailPValue.lowerTail,
    apply_ite, mass_cast]

theorem survival_cast (n k : Nat) (p : Rat) :
    (survival n p k : Real) = Rhone.Statistics.ClopperPearson.survival n p k := by
  rw [survival_eq]
  change (Rat.castHom Real) _ = _
  rw [map_sum]
  simp [Rhone.Statistics.ClopperPearson.survival, Rhone.Probability.FiniteTailPValue.upperTail,
    apply_ite, mass_cast]

theorem check_outward {n k : Nat} {alpha lo hi : Rat}
    (hcheck : check n k alpha lo hi = true) :
    (lo : Real) ≤ Rhone.Statistics.ClopperPearson.lowerEndpoint n alpha k ∧
      Rhone.Statistics.ClopperPearson.upperEndpoint n alpha k ≤ (hi : Real) := by
  have h := of_decide_eq_true hcheck
  have ha : (alpha : Real) < 1 := by exact_mod_cast h.2.2.1
  have hlo : (lo : Real) ∈ Set.Icc 0 1 := by
    change 0 ≤ (lo : Real) ∧ (lo : Real) ≤ 1
    exact_mod_cast (show 0 ≤ lo ∧ lo ≤ 1 from ⟨h.2.2.2.1, h.2.2.2.2.1.trans h.2.2.2.2.2.1⟩)
  have hhi : (hi : Real) ∈ Set.Icc 0 1 := by
    change 0 ≤ (hi : Real) ∧ (hi : Real) ≤ 1
    exact_mod_cast (show 0 ≤ hi ∧ hi ≤ 1 from ⟨h.2.2.2.1.trans h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  constructor
  · rcases h.2.2.2.2.2.2.1 with hz | ht
    · simpa [hz] using Rhone.Statistics.ClopperPearson.lower_endpoint_nonneg h.1 ha
    · apply Rhone.Statistics.ClopperPearson.outward_lower_le h.1 ha hlo
      rw [← survival_cast]
      exact_mod_cast ht
  · rcases h.2.2.2.2.2.2.2 with hz | ht
    · simpa [hz] using (Rhone.Statistics.ClopperPearson.upper_endpoint_le_one (n := n) (k := k) ha)
    · apply Rhone.Statistics.ClopperPearson.outward_upper_le h.1 ha hhi
      rw [← cdf_cast]
      exact_mod_cast ht

theorem checked_coverage_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Nat} {n : Nat} {p : unitInterval} {alpha : Rat} {lo hi : Nat → Rat}
    (hX : HasLaw X (binomial n p) P)
    (hcheck : ∀ k, k ≤ n → check n k alpha (lo k) (hi k) = true) :
    1-(alpha : Real) ≤ P.real {ω | (lo (X ω) : Real) ≤ (p : Real) ∧
      (p : Real) ≤ (hi (X ω) : Real)} := by
  let := hX.isProbabilityMeasure
  have hzero := of_decide_eq_true (hcheck 0 (Nat.zero_le n))
  have ha : 0 < (alpha : Real) ∧ (alpha : Real) < 1 := by
    exact_mod_cast (show 0 < alpha ∧ alpha < 1 from ⟨hzero.2.1, hzero.2.2.1⟩)
  apply (Rhone.Statistics.ClopperPearson.coverage_of_hasLaw hX ha).trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [ae_le_of_hasLaw_binomial hX] with ω hbound
  intro hcovered
  have hout := check_outward (hcheck (X ω) hbound)
  exact ⟨hout.1.trans hcovered.1, hcovered.2.trans hout.2⟩

theorem checked_iid_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Nat) (p : unitInterval) (X : Nat → Ω → Prop)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure True False p) P)
    {alpha : Rat} {lo hi : Nat → Rat}
    (hcheck : ∀ k, k ≤ n → check n k alpha (lo k) (hi k) = true) :
    1-(alpha : Real) ≤ P.real {ω |
      (lo (Set.ncard {i | i < n ∧ X i ω}) : Real) ≤ (p : Real) ∧
      (p : Real) ≤ (hi (Set.ncard {i | i < n ∧ X i ω}) : Real)} := by
  exact checked_coverage_of_hasLaw
    (Rhone.Statistics.ClopperPearson.iid_count_hasLaw n p X hm hind hlaw) hcheck

end Rhone.Computation.ClopperPearsonCert
