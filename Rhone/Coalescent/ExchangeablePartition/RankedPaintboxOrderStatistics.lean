/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.RankedPaintbox

/-! # Ranked block masses from distinct-block order statistics -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

open Classical in
/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
noncomputable def distinctBlockOrderStatistic (R : EInf) (m : ℕ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ⨆ v : Fin (k + 1) → ℕ,
    if ∀ a b, a ≠ b → ¬ R (v a) (v b) then ⨅ a, m (v a) else 0

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem measurable_distinctBlockOrderStatistic (m : EInf → ℕ → ℝ≥0∞)
    (hm : ∀ i, Measurable (fun R => m R i)) (k : ℕ) :
    Measurable (fun R => distinctBlockOrderStatistic R (m R) k) := by
  classical
  unfold distinctBlockOrderStatistic
  apply Measurable.iSup
  intro v
  apply Measurable.ite
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => measurable_not_rel (v a) (v b)
  · exact Measurable.iInf fun a => hm (v a)
  · exact measurable_const

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem distinctBlockOrderStatistic_paintbox (p : RankedMass) (z : ℕ → ℕ)
    (hz : ∀ c, 1 ≤ c → p.1 c ≠ 0 → ∃ i, z i = c) (k : ℕ) :
    distinctBlockOrderStatistic (paintboxRel z)
      (fun i => if z i = 0 then 0 else p.1 (z i)) k = p.1 (k + 1) := by
  classical
  unfold distinctBlockOrderStatistic
  apply le_antisymm
  · apply iSup_le
    intro v
    split_ifs with hv
    · by_contra hle
      have hlt : p.1 (k + 1) < ⨅ a, if z (v a) = 0 then 0 else p.1 (z (v a)) :=
        lt_of_not_ge hle
      have hpos (a : Fin (k + 1)) : z (v a) ≠ 0 := by
        intro h
        have := hlt.trans_le (iInf_le (fun a => if z (v a) = 0 then 0 else p.1 (z (v a))) a)
        simp only [h, ↓reduceIte] at this
        exact not_lt_zero this
      have hsmall (a : Fin (k + 1)) : z (v a) ≤ k := by
        by_contra h
        have hbound : k ≤ z (v a) - 1 := by omega
        have hp := p.2 hbound
        have heq : z (v a) - 1 + 1 = z (v a) := by omega
        change p.1 (z (v a) - 1 + 1) ≤ p.1 (k + 1) at hp
        rw [heq] at hp
        have hl := hlt.trans_le
          (iInf_le (fun a => if z (v a) = 0 then 0 else p.1 (z (v a))) a)
        rw [ite_eq_right (hpos a)] at hl
        exact (not_lt_of_ge hp) hl
      let f : Fin (k + 1) → Fin k := fun a => ⟨z (v a) - 1, by
        have := hsmall a
        have := hpos a
        omega⟩
      have hf : Function.Injective f := by
        intro a b hab
        by_contra hne
        have heq : z (v a) = z (v b) := by
          have := congrArg Fin.val hab
          change z (v a) - 1 = z (v b) - 1 at this
          have := hpos a
          have := hpos b
          omega
        exact hv a b hne ((paintboxRel_rel z (v a) (v b)).mpr
          (Or.inr ⟨heq, by have := hpos a; omega⟩))
      have hc := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hc
      omega
    · exact bot_le
  · by_cases hp0 : p.1 (k + 1) = 0
    · rw [hp0]
      exact bot_le
    have hnonzero (a : Fin (k + 1)) : p.1 (a.val + 1) ≠ 0 := by
      intro h
      have hle := p.2 (Nat.le_of_lt_succ a.isLt)
      change p.1 (k + 1) ≤ p.1 (a.val + 1) at hle
      rw [h] at hle
      exact hp0 (le_antisymm hle (bot_le))
    let v : Fin (k + 1) → ℕ := fun a => (hz (a.val + 1) (by omega) (hnonzero a)).choose
    have hv (a : Fin (k + 1)) : z (v a) = a.val + 1 :=
      (hz (a.val + 1) (by omega) (hnonzero a)).choose_spec
    have hdistinct : ∀ a b, a ≠ b → ¬ (paintboxRel z) (v a) (v b) := by
      intro a b hab hr
      rcases (paintboxRel_rel z (v a) (v b)).mp hr with heq | ⟨heq, _⟩
      · have hc := congrArg z heq
        rw [hv a, hv b] at hc
        exact hab (Fin.ext (by omega))
      · rw [hv a, hv b] at heq
        exact hab (Fin.ext (by omega))
    apply le_iSup_of_le v
    rw [ite_eq_left hdistinct]
    apply le_iInf
    intro a
    dsimp only
    rw [hv a, ite_eq_right (by omega : a.val + 1 ≠ 0)]
    exact p.2 (Nat.le_of_lt_succ a.isLt)

end Rhone.Coalescent.ExchangeablePartition
