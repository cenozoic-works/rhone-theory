/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Statistics.SelectionInference.VariableWrightFisherInformation
public import Rhone.Probability.Fisher.DeterministicGap
public import Rhone.Probability.FiniteDivergence.DataProcessing
/-! # Sharp two-generation Wright-Fisher endpoint-information loss -/

@[expose] public section
namespace Rhone.Statistics.VariableWrightFisherEndpointInformation
open Rhone.MarkovChain Rhone.MarkovChain.Inhomogeneous
open Rhone.Statistics.VariableWrightFisherInformation
open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open Rhone.Probability.Fisher.DeterministicGap
open scoped BigOperators

def twoGenerationSizes (N0 N1 N2 : ℕ) : ℕ → ℕ
  | 0 => N0
  | 1 => N1
  | _ + 2 => N2

noncomputable def twoGenerationEndpointLaw (N0 N1 N2 : ℕ) (s : ℝ)
    (i : Fin (N0 + 1)) : FiniteLaw (Fin (N2 + 1)) :=
  push (fun ω : Path (fun u => Fin (twoGenerationSizes N0 N1 N2 u + 1)) 0 2 => ω.2.1)
    (pathLaw (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) s 0 2 i)

noncomputable def twoGenerationEndpointInformation (N0 N1 N2 : ℕ) (s : ℝ)
    (i : Fin (N0 + 1)) : ℝ :=
  fisherScore (fun z j => (twoGenerationEndpointLaw N0 N1 N2 z i).mass j) s

theorem twoGeneration_neutralPathScore
    (N0 N1 N2 : ℕ) (i : Fin (N0 + 1))
    (ω : Path (fun u => Fin (twoGenerationSizes N0 N1 N2 u + 1)) 0 2) :
    variableWrightFisherPathScore (twoGenerationSizes N0 N1 N2) 0 0 2 i ω =
      (ω.2.1 : ℝ) - (N1 : ℝ) * ((i : ℝ) / N0) +
        (1 - (N2 : ℝ) / N1) * (ω.1 : ℝ) := by
  simp only [variableWrightFisherPathScore, twoGenerationSizes, wfSelectedFrequency,
    wfSelectionNormalizer, Real.exp_zero, one_mul, sub_add_cancel, div_one, add_zero]
  ring

theorem twoGeneration_neutralEndpointInformation_eq_iff
    (N0 N1 N2 : ℕ) (i : Fin (N0 + 1))
    (h0 : 0 < N0) (h1 : 0 < N1) (h2 : 0 < N2)
    (hi0 : 0 < i.val) (hi1 : i.val < N0) :
    (twoGenerationEndpointInformation N0 N1 N2 0 i =
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) 0 0 2 i) ↔ N1 = 1 ∨ N2 = N1 := by
  classical
  let Ns := twoGenerationSizes N0 N1 N2
  let α := Path (fun u => Fin (Ns u + 1)) 0 2
  let p : ℝ → FiniteLaw α := fun s => pathLaw (variableWrightFisherRow Ns) s 0 2 i
  let T : α → Fin (N2 + 1) := fun ω => ω.2.1
  have hd (ω : α) : DifferentiableAt ℝ (fun s => (p s).mass ω) 0 :=
    (hasDerivAt_variableWrightFisherPathMass Ns 0 0 2 i ω).differentiableAt
  have hscore (ω : α) (hω : 0 < (p 0).mass ω) :
      parameterScore p 0 ω = (ω.2.1 : ℝ) - (N1 : ℝ) * ((i : ℝ) / N0) +
        (1 - (N2 : ℝ) / N1) * (ω.1 : ℝ) := by
    change deriv (fun s => (pathLaw (variableWrightFisherRow Ns) s 0 2 i).mass ω) 0 /
      (pathLaw (variableWrightFisherRow Ns) 0 0 2 i).mass ω = _
    rw [(hasDerivAt_variableWrightFisherPathMass Ns 0 0 2 i ω).deriv,
      mul_div_cancel_left₀ _ hω.ne']
    exact twoGeneration_neutralPathScore N0 N1 N2 i ω
  have hmass (ω : α) : (p 0).mass ω =
      binomRow N1 ((i : ℝ) / N0) ω.1 * binomRow N2 ((ω.1 : ℝ) / N1) ω.2.1 := by
    simp [p, Ns, pathLaw, jointLaw, variableWrightFisherRow, twoGenerationSizes,
      wfSelectedFrequency, wfSelectionNormalizer]
  have hx0 : 0 < (i : ℝ) / N0 :=
    div_pos (by exact_mod_cast hi0) (by exact_mod_cast h0)
  have hx1 : (i : ℝ) / N0 < 1 :=
    (div_lt_one (by exact_mod_cast h0 : (0 : ℝ) < N0)).2 (by exact_mod_cast hi1)
  have hN1r : (0 : ℝ) < N1 := by exact_mod_cast h1
  have hN2r : (0 : ℝ) < N2 := by exact_mod_cast h2
  change (fisherScore (fun s y => (push T (p s)).mass y) 0 =
    fisherScore (fun s a => (p s).mass a) 0) ↔ _
  rw [fisherScore_push_eq_iff T p 0 hd]
  constructor
  · intro hscores
    by_contra hnot
    have hN1ne : N1 ≠ 1 := fun h => hnot (Or.inl h)
    have hN2ne : N2 ≠ N1 := fun h => hnot (Or.inr h)
    have hN1big : 2 ≤ N1 := by omega
    let a : α := (⟨0, by omega⟩, (⟨0, by omega⟩, PUnit.unit))
    let b : α := (⟨1, by change 1 < N1 + 1; omega⟩, (⟨0, by omega⟩, PUnit.unit))
    have ha : 0 < (p 0).mass a := by
      rw [hmass]
      simpa [a, binomRow] using pow_pos (sub_pos.2 hx1) N1
    have hcomp : 0 < 1 - 1 / (N1 : ℝ) := by
      have hbig : (1 : ℝ) < N1 := by exact_mod_cast (show 1 < N1 by omega)
      exact sub_pos.2 ((div_lt_one hN1r).2 hbig)
    have hb : 0 < (p 0).mass b := by
      rw [hmass]
      have hprod : 0 < (N1 : ℝ) * ((i : ℝ) / N0) *
          (1 - (i : ℝ) / N0) ^ (N1 - 1) * (1 - 1 / (N1 : ℝ)) ^ N2 := by
        exact mul_pos (mul_pos (mul_pos hN1r hx0) (pow_pos (sub_pos.2 hx1) _))
          (pow_pos hcomp _)
      simpa [b, binomRow, Nat.choose_one_right] using hprod
    have he := hscores a b ha hb (by rfl)
    rw [hscore a ha, hscore b hb] at he
    dsimp [a, b] at he
    have hdiv : (N2 : ℝ) / N1 = 1 := by linarith
    have heq : (N2 : ℝ) = (N1 : ℝ) := (div_eq_one_iff_eq hN1r.ne').1 hdiv
    exact hN2ne (by exact_mod_cast heq)
  · rintro (hN1one | hN2eq)
    · have hsecond (ω : α) (hω : 0 < (p 0).mass ω) :
          0 < binomRow N2 ((ω.1 : ℝ) / N1) ω.2.1 := by
        rw [hmass] at hω
        exact pos_of_mul_pos_right hω (binomRow_nonneg hx0.le hx1.le ω.1)
      have hsupport (ω : α) (hω : 0 < (p 0).mass ω) :
          (ω.2.1 : ℕ) = N2 * (ω.1 : ℕ) := by
        have hm : (ω.1 : ℕ) ≤ N1 := Fin.is_le ω.1
        rw [hN1one] at hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
        · have hz : 0 < binomRow N2 0 ω.2.1 := by
            simpa [hN1one, hm0] using hsecond ω hω
          have hj0 : (ω.2.1 : ℕ) = 0 := by
            by_contra hj
            simp [binomRow, hj] at hz
          simp [hm0, hj0]
        · have hz : 0 < binomRow N2 1 ω.2.1 := by
            simpa [hN1one, hm1] using hsecond ω hω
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
      have hmid : (a.1 : ℝ) = (a'.1 : ℝ) := by
        apply mul_left_cancel₀ hN2r.ne'
        exact hSa.symm.trans ((congrArg (fun z : Fin (N2 + 1) => (z : ℝ)) hT).trans hSb)
      rw [hscore a ha, hscore a' ha', hT, hmid]
    · intro a a' ha ha' hT
      have hcoef : 1 - (N2 : ℝ) / N1 = 0 := by
        rw [hN2eq]
        simp [hN1r.ne']
      change a.2.1 = a'.2.1 at hT
      rw [hscore a ha, hscore a' ha', hcoef, hT]
      simp only [zero_mul]

theorem twoGeneration_neutralEndpointInformation_lt_iff
    (N0 N1 N2 : ℕ) (i : Fin (N0 + 1))
    (h0 : 0 < N0) (h1 : 0 < N1) (h2 : 0 < N2)
    (hi0 : 0 < i.val) (hi1 : i.val < N0) :
    (twoGenerationEndpointInformation N0 N1 N2 0 i <
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) 0 0 2 i) ↔ 2 ≤ N1 ∧ N2 ≠ N1 := by
  classical
  let Ns := twoGenerationSizes N0 N1 N2
  let α := Path (fun u => Fin (Ns u + 1)) 0 2
  let p : ℝ → FiniteLaw α := fun s => pathLaw (variableWrightFisherRow Ns) s 0 2 i
  let T : α → Fin (N2 + 1) := fun ω => ω.2.1
  have hd (ω : α) : DifferentiableAt ℝ (fun s => (p s).mass ω) 0 :=
    (hasDerivAt_variableWrightFisherPathMass Ns 0 0 2 i ω).differentiableAt
  have hgap := fisherScore_eq_push_add_loss T p 0 hd
  have hn : 0 ≤ conditionalScoreLoss T p 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg ((p 0).nonneg ω) (sq_nonneg _)
  have hle : twoGenerationEndpointInformation N0 N1 N2 0 i ≤
      Inhomogeneous.pathFisherInformation
        (variableWrightFisherRow (twoGenerationSizes N0 N1 N2)) 0 0 2 i := by
    change fisherScore (fun s y => (push T (p s)).mass y) 0 ≤
      fisherScore (fun s a => (p s).mass a) 0
    linarith
  have heq := twoGeneration_neutralEndpointInformation_eq_iff N0 N1 N2 i
    h0 h1 h2 hi0 hi1
  constructor
  · intro hlt
    have hnot : ¬ (N1 = 1 ∨ N2 = N1) := fun h => (ne_of_lt hlt) (heq.2 h)
    exact ⟨by omega, fun h => hnot (Or.inr h)⟩
  · rintro ⟨hbig, hne⟩
    apply lt_of_le_of_ne hle
    intro h
    rcases heq.1 h with h1eq | h2eq
    · omega
    · exact hne h2eq

end Rhone.Statistics.VariableWrightFisherEndpointInformation
