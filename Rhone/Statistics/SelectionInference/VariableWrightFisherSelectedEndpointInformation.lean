/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Statistics.SelectionInference.VariableWrightFisherEndpointInformation
/-! # Selected two-generation Wright-Fisher endpoint-information classification -/

@[expose] public section
namespace Rhone.Statistics.VariableWrightFisherSelectedEndpointInformation
open Rhone.MarkovChain Rhone.MarkovChain.Inhomogeneous
open Rhone.Statistics.VariableWrightFisherInformation
open Rhone.Statistics.VariableWrightFisherEndpointInformation

open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open Rhone.Probability.Fisher.DeterministicGap

theorem twoGeneration_selectedEndpointInformation_eq_iff
    (N0 N1 N2 : ℕ) (s : ℝ) (i : Fin (N0 + 1))
    (h0 : 0 < N0) (h1 : 0 < N1) (h2 : 0 < N2)
    (hi0 : 0 < i.val) (hi1 : i.val < N0) :
    (twoGenerationEndpointInformation N0 N1 N2 s i =
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) s 0 2 i) ↔
      N1 = 1 ∨ (N2 = N1 ∧ s = 0) := by
  classical
  let Ns := twoGenerationSizes N0 N1 N2
  let α := Path (fun u => Fin (Ns u + 1)) 0 2
  let p : ℝ → FiniteLaw α := fun z => pathLaw (variableWrightFisherRow Ns) z 0 2 i
  let T : α → Fin (N2 + 1) := fun ω => ω.2.1
  have hd (ω : α) : DifferentiableAt ℝ (fun z => (p z).mass ω) s :=
    (hasDerivAt_variableWrightFisherPathMass Ns s 0 2 i ω).differentiableAt
  have hscore (ω : α) (hω : 0 < (p s).mass ω) :
      parameterScore p s ω =
        (ω.1 : ℝ) - N1 * wfSelectedFrequency s ((i : ℝ) / N0) +
        (ω.2.1 : ℝ) - N2 * wfSelectedFrequency s ((ω.1 : ℝ) / N1) := by
    change deriv (fun z => (pathLaw (variableWrightFisherRow Ns) z 0 2 i).mass ω) s /
      (pathLaw (variableWrightFisherRow Ns) s 0 2 i).mass ω = _
    rw [(hasDerivAt_variableWrightFisherPathMass Ns s 0 2 i ω).deriv,
      mul_div_cancel_left₀ _ hω.ne']
    simp only [variableWrightFisherPathScore, Ns, twoGenerationSizes]
    ring
  have hmass (ω : α) : (p s).mass ω =
      binomRow N1 (wfSelectedFrequency s ((i : ℝ) / N0)) ω.1 *
        binomRow N2 (wfSelectedFrequency s ((ω.1 : ℝ) / N1)) ω.2.1 := by
    simp [p, Ns, pathLaw, jointLaw, variableWrightFisherRow, twoGenerationSizes]
  have hx0 : 0 < (i : ℝ) / N0 :=
    div_pos (by exact_mod_cast hi0) (by exact_mod_cast h0)
  have hx1 : (i : ℝ) / N0 < 1 :=
    (div_lt_one (by exact_mod_cast h0 : (0 : ℝ) < N0)).2 (by exact_mod_cast hi1)
  have hN1r : (0 : ℝ) < N1 := by exact_mod_cast h1
  have hN2r : (0 : ℝ) < N2 := by exact_mod_cast h2
  have hsel (x : ℝ) (hx : 0 < x ∧ x < 1) :
      0 < wfSelectedFrequency s x ∧ wfSelectedFrequency s x < 1 := by
    have hz := wfSelectionNormalizer_pos s ⟨hx.1.le, hx.2.le⟩
    refine ⟨div_pos (mul_pos (Real.exp_pos s) hx.1) hz, ?_⟩
    apply (div_lt_one hz).2
    unfold wfSelectionNormalizer
    linarith
  have hq := hsel ((i : ℝ) / N0) ⟨hx0, hx1⟩
  have hbin (M k : ℕ) (hk : k ≤ M) {q : ℝ} (hqq : 0 < q ∧ q < 1) :
      0 < binomRow M q k := by
    exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hqq.1 k))
      (pow_pos (sub_pos.2 hqq.2) (M - k))
  have hzero : wfSelectedFrequency s 0 = 0 := by simp [wfSelectedFrequency]
  have hone : wfSelectedFrequency s 1 = 1 := by
    simp [wfSelectedFrequency, wfSelectionNormalizer, (Real.exp_pos s).ne']
  change (fisherScore (fun z y => (push T (p z)).mass y) s =
    fisherScore (fun z a => (p z).mass a) s) ↔ _
  rw [fisherScore_push_eq_iff T p s hd]
  constructor
  · intro hscores
    by_cases hN1one : N1 = 1
    · exact Or.inl hN1one
    · right
      have hbig : 2 ≤ N1 := by omega
      have hsmall : (1 : ℝ) / N1 < 1 :=
        (div_lt_one hN1r).2 (by exact_mod_cast (show 1 < N1 by omega))
      have hu := hsel (1 / (N1 : ℝ)) ⟨div_pos zero_lt_one hN1r, hsmall⟩
      have hpred : ((N1 - 1 : ℕ) : ℝ) = (N1 : ℝ) - 1 :=
        by exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ N1 by omega))
      have hv := hsel (((N1 - 1 : ℕ) : ℝ) / N1)
        ⟨div_pos (by rw [hpred]; linarith [show (2 : ℝ) ≤ N1 by exact_mod_cast hbig]) hN1r,
          (div_lt_one hN1r).2 (by rw [hpred]; linarith)⟩
      let a : α := (⟨0, by omega⟩, (⟨0, by omega⟩, PUnit.unit))
      let b : α := (⟨1, by change 1 < N1 + 1; omega⟩, (⟨0, by omega⟩, PUnit.unit))
      let c : α := (⟨N1 - 1, by change N1 - 1 < N1 + 1; omega⟩,
        (⟨N2, by change N2 < N2 + 1; omega⟩, PUnit.unit))
      let d : α := (⟨N1, by change N1 < N1 + 1; omega⟩,
        (⟨N2, by change N2 < N2 + 1; omega⟩, PUnit.unit))
      have ha : 0 < (p s).mass a := by
        rw [hmass]
        simpa [a, hzero, binomRow] using pow_pos (sub_pos.2 hq.2) N1
      have hb : 0 < (p s).mass b := by
        rw [hmass]
        simpa [b] using mul_pos (hbin N1 1 (by omega) hq) (hbin N2 0 (by omega) hu)
      have hc : 0 < (p s).mass c := by
        rw [hmass]
        exact mul_pos (hbin N1 (N1 - 1) (by omega) hq) (hbin N2 N2 le_rfl hv)
      have hdpos : 0 < (p s).mass d := by
        rw [hmass]
        simpa [d, div_self hN1r.ne', hone, binomRow] using pow_pos hq.1 N1
      have hl : (N2 : ℝ) * wfSelectedFrequency s (1 / (N1 : ℝ)) = 1 := by
        have he := hscores a b ha hb (by rfl)
        rw [hscore a ha, hscore b hb] at he
        dsimp [a, b] at he
        norm_num only [Nat.cast_zero, Nat.cast_one, zero_div] at he
        rw [hzero] at he
        linarith only [he]
      have hr : (N2 : ℝ) *
          (1 - wfSelectedFrequency s (((N1 - 1 : ℕ) : ℝ) / N1)) = 1 := by
        have he := hscores c d hc hdpos (by rfl)
        rw [hscore c hc, hscore d hdpos] at he
        dsimp [c, d] at he
        rw [div_self hN1r.ne', hone, hpred] at he
        rw [hpred]
        linarith only [he]
      have hzu := wfSelectionNormalizer_pos s
        (show 1 / (N1 : ℝ) ∈ Set.Icc 0 1 from
          ⟨(div_pos zero_lt_one hN1r).le, hsmall.le⟩)
      have hzv := wfSelectionNormalizer_pos s
        (show (((N1 - 1 : ℕ) : ℝ) / N1) ∈ Set.Icc 0 1 from
          ⟨(div_nonneg (Nat.cast_nonneg _) hN1r.le),
            (div_le_one hN1r).2 (by rw [hpred]; linarith)⟩)
      have hl' : (N2 : ℝ) * Real.exp s = (N1 : ℝ) - 1 + Real.exp s := by
        unfold wfSelectedFrequency at hl
        rw [← mul_div_assoc] at hl
        have he := (div_eq_one_iff_eq hzu.ne').1 hl
        unfold wfSelectionNormalizer at he
        field_simp at he
        nlinarith only [he]
      have hr' : (N2 : ℝ) = 1 + Real.exp s * ((N1 : ℝ) - 1) := by
        unfold wfSelectedFrequency at hr
        field_simp [hzv.ne', hN1r.ne'] at hr
        unfold wfSelectionNormalizer at hr
        rw [hpred] at hr
        field_simp [hN1r.ne'] at hr
        nlinarith only [hr]
      have hprod : ((N1 : ℝ) - 1) * ((Real.exp s) ^ 2 - 1) = 0 := by
        nlinarith only [hl', congrArg (fun z : ℝ => z * Real.exp s) hr']
      have hexp : Real.exp s = 1 := by
        have hlarge : (2 : ℝ) ≤ N1 := by exact_mod_cast hbig
        have hsquare : (Real.exp s) ^ 2 = 1 := by
          rcases mul_eq_zero.mp hprod with h | h
          · linarith
          · linarith
        nlinarith only [hsquare, Real.exp_pos s]
      have hsize : N2 = N1 := by
        rw [hexp] at hl'
        exact_mod_cast (by linarith only [hl'] : (N2 : ℝ) = N1)
      exact ⟨hsize, (Real.exp_eq_one_iff s).1 hexp⟩
  · rintro (hN1one | ⟨hN2eq, hs⟩)
    · have hsecond (ω : α) (hω : 0 < (p s).mass ω) :
          0 < binomRow N2 (wfSelectedFrequency s ((ω.1 : ℝ) / N1)) ω.2.1 := by
        rw [hmass] at hω
        exact pos_of_mul_pos_right hω (binomRow_nonneg hq.1.le hq.2.le ω.1)
      have hsupport (ω : α) (hω : 0 < (p s).mass ω) :
          (ω.2.1 : ℕ) = N2 * (ω.1 : ℕ) := by
        have hm : (ω.1 : ℕ) ≤ N1 := Fin.is_le ω.1
        rw [hN1one] at hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
        · have hz : 0 < binomRow N2 0 ω.2.1 := by
            simpa [hN1one, hm0, hzero] using hsecond ω hω
          have hj0 : (ω.2.1 : ℕ) = 0 := by
            by_contra hj
            simp [binomRow, hj] at hz
          simp [hm0, hj0]
        · have hz : 0 < binomRow N2 1 ω.2.1 := by
            simpa [hN1one, hm1, hone] using hsecond ω hω
          have hjN : (ω.2.1 : ℕ) = N2 := by
            by_contra hj
            have he : N2 - (ω.2.1 : ℕ) ≠ 0 := by
              have hle : (ω.2.1 : ℕ) ≤ N2 := Fin.is_le ω.2.1
              omega
            simp [binomRow, he] at hz
          simp [hm1, hjN]
      intro a a' ha ha' hT
      have hSa : (a.2.1 : ℝ) = (N2 : ℝ) * (a.1 : ℝ) := by
        exact_mod_cast hsupport a ha
      have hSb : (a'.2.1 : ℝ) = (N2 : ℝ) * (a'.1 : ℝ) := by
        exact_mod_cast hsupport a' ha'
      change a.2.1 = a'.2.1 at hT
      have hmidr : (a.1 : ℝ) = (a'.1 : ℝ) := by
        apply mul_left_cancel₀ hN2r.ne'
        exact hSa.symm.trans ((congrArg (fun z : Fin (N2 + 1) => (z : ℝ)) hT).trans hSb)
      have hmid : a.1 = a'.1 := by
        apply Fin.ext
        exact_mod_cast hmidr
      rw [hscore a ha, hscore a' ha', hT, hmid]
    · subst s
      have heq := (twoGeneration_neutralEndpointInformation_eq_iff
        N0 N1 N2 i h0 h1 h2 hi0 hi1).2 (Or.inr hN2eq)
      exact (fisherScore_push_eq_iff T p 0 hd).1 heq

theorem twoGeneration_selectedEndpointInformation_lt_iff
    (N0 N1 N2 : ℕ) (s : ℝ) (i : Fin (N0 + 1))
    (h0 : 0 < N0) (h1 : 0 < N1) (h2 : 0 < N2)
    (hi0 : 0 < i.val) (hi1 : i.val < N0) :
    (twoGenerationEndpointInformation N0 N1 N2 s i <
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) s 0 2 i) ↔
      2 ≤ N1 ∧ (N2 ≠ N1 ∨ s ≠ 0) := by
  classical
  let Ns := twoGenerationSizes N0 N1 N2
  let α := Path (fun u => Fin (Ns u + 1)) 0 2
  let p : ℝ → FiniteLaw α := fun z => pathLaw (variableWrightFisherRow Ns) z 0 2 i
  let T : α → Fin (N2 + 1) := fun ω => ω.2.1
  have hd (ω : α) : DifferentiableAt ℝ (fun z => (p z).mass ω) s :=
    (hasDerivAt_variableWrightFisherPathMass Ns s 0 2 i ω).differentiableAt
  have hgap := fisherScore_eq_push_add_loss T p s hd
  have hn : 0 ≤ conditionalScoreLoss T p s :=
    Finset.sum_nonneg fun ω _ => mul_nonneg ((p s).nonneg ω) (sq_nonneg _)
  have hle : twoGenerationEndpointInformation N0 N1 N2 s i ≤
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) s 0 2 i := by
    change fisherScore (fun z y => (push T (p z)).mass y) s ≤
      fisherScore (fun z a => (p z).mass a) s
    linarith
  have heq := twoGeneration_selectedEndpointInformation_eq_iff N0 N1 N2 s i
    h0 h1 h2 hi0 hi1
  constructor
  · intro hlt
    have hnot : ¬ (N1 = 1 ∨ (N2 = N1 ∧ s = 0)) := fun h => (ne_of_lt hlt) (heq.2 h)
    refine ⟨by omega, ?_⟩
    by_cases hsize : N2 = N1
    · right
      intro hs
      exact hnot (Or.inr ⟨hsize, hs⟩)
    · exact Or.inl hsize
  · rintro ⟨hbig, hchange⟩
    apply lt_of_le_of_ne hle
    intro h
    rcases heq.1 h with h1eq | ⟨h2eq, hseq⟩
    · omega
    · rcases hchange with h | h
      · exact h h2eq
      · exact h hseq

end Rhone.Statistics.VariableWrightFisherSelectedEndpointInformation
