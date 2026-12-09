/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.NeutralHeterozygosity
public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity

/-! # Heterozygosity in a neutral diffusion under changing census

One calendar generation contributes the reciprocal of its offspring copy census to
diffusion time. The comparison uses the same generation intervals in both models.
-/

@[expose] public section
namespace Rhone.Diffusion

open MeasureTheory Finset
open scoped NNReal

/-- Push the continuous path law forward along a deterministic demographic clock. -/
noncomputable def wfCalendarPathLaw (P : Measure C(ℝ≥0, ℝ)) (A : C(ℝ≥0, ℝ≥0)) :
    Measure C(ℝ≥0, ℝ) := P.map (fun w => w.comp A)

/-- Evaluation on the changed path has the homogeneous mean at the accumulated time. -/
theorem IsWrightFisherDiffusionLaw.integral_calendar_heterozygosity {x : ℝ}
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (A : C(ℝ≥0, ℝ≥0)) (t : ℝ≥0) :
    (∫ w, neutralHeterozygosity (w t) ∂wfCalendarPathLaw P A) =
      Real.exp (-(A t : ℝ)) * neutralHeterozygosity x := by
  have hH : Continuous neutralHeterozygosity := by unfold neutralHeterozygosity; fun_prop
  unfold wfCalendarPathLaw
  rw [integral_map (f := fun w : C(ℝ≥0, ℝ) => neutralHeterozygosity (w t)) (ContinuousMap.continuous_precomp A).aemeasurable
    (hH.comp (continuous_eval_const t)).aestronglyMeasurable]
  exact hP.integral_neutralHeterozygosity (A t)

/-- Relative census one until time one half, then relative census two.
The inverse-census clock runs at unit speed in the first epoch and half speed thereafter. -/
noncomputable def diversityTwoEpochClock : C(ℝ≥0, ℝ≥0) :=
  ⟨fun t => (t + min t (1 / 2)) / 2, by fun_prop⟩

theorem diversityTwoEpochClock_before {t : ℝ≥0} (ht : t ≤ 1 / 2) :
    diversityTwoEpochClock t = t := by
  change (t + min t (1 / 2)) / 2 = t
  rw [min_eq_left ht]
  exact add_self_div_two t

theorem diversityTwoEpochClock_after {t : ℝ≥0} (ht : 1 / 2 ≤ t) :
    diversityTwoEpochClock t = (t + 1 / 2) / 2 := by
  change (t + min t (1 / 2)) / 2 = _
  rw [min_eq_right ht]

/-- Each positive finite Wright–Fisher factor lies strictly below the exponential
at its own offspring census. This holds along every nonempty positive census history. -/
theorem wf_calendar_product_lt_exp (n : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hn : ∀ s, s < k → 0 < n (s + 1)) :
    (∏ s ∈ range k, (1 - 1 / (n (s + 1) : ℝ))) <
      Real.exp (-(∑ s ∈ range k, (1 / (n (s + 1) : ℝ)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hnonneg (s : ℕ) (hs : s < m + 1) : 0 ≤ 1 - 1 / (n (s + 1) : ℝ) := by
    have h : (1 : ℝ) ≤ n (s + 1) := by exact_mod_cast hn s hs
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 h)
  have hstep (s : ℕ) (hs : s < m + 1) :
      1 - 1 / (n (s + 1) : ℝ) < Real.exp (-(1 / (n (s + 1) : ℝ))) :=
    Real.one_sub_lt_exp_neg (ne_of_gt (one_div_pos.mpr (by exact_mod_cast hn s hs)))
  rw [← sum_neg_distrib, Real.exp_sum, prod_range_succ, prod_range_succ]
  have hpartial := prod_le_prod₀ (s := range m)
    (fun s hs => hnonneg s (Nat.lt_succ_of_lt (mem_range.mp hs)))
    (fun s hs => (hstep s (Nat.lt_succ_of_lt (mem_range.mp hs))).le)
  exact (mul_le_mul_of_nonneg_right hpartial (hnonneg m m.lt_succ_self)).trans_lt
    (mul_lt_mul_of_pos_left (hstep m m.lt_succ_self) (prod_pos fun _ _ => Real.exp_pos _))

/-- The actual finite resize kernels and the actual time-changed diffusion path are
compared at the same instant once their calendar is matched in gene-copy units. -/
theorem wf_calendar_finite_lt_diffusion (n : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hn : ∀ s, s < k → 0 < n (s + 1)) (i : Fin (n 0 + 1))
    (hi : 0 < MarkovChain.het (n 0) i) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw ((i : ℝ) / n 0) P)
    (A : C(ℝ≥0, ℝ≥0)) (t : ℝ≥0)
    (hclock : (A t : ℝ) = ∑ s ∈ range k, 1 / (n (s + 1) : ℝ)) :
    MarkovChain.wfVarExpect n k (fun j => MarkovChain.het (n k) j) i <
      ∫ w, neutralHeterozygosity (w t) ∂wfCalendarPathLaw P A := by
  rw [MarkovChain.wfVarExpect_het n k hn, hP.integral_calendar_heterozygosity, hclock]
  exact mul_lt_mul_of_pos_right (wf_calendar_product_lt_exp n hk hn) hi

/-- Four copies for two generations and eight for two more. Calendar time is
measured throughout in units of four generations. -/
def diversityTwoEpochCopies (generation : ℕ) : ℕ := if generation ≤ 2 then 4 else 8

/-- An interior starting count has exact finite mean 441/2048. The same calendar
under the changing-size diffusion has mean exp(-3/4)/2, strictly larger. -/
theorem wf_calendar_diversity_literal_counterexample :
    ∃ P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw (1 / 2) P ∧
      MarkovChain.wfVarExpect diversityTwoEpochCopies 4
        (fun j => MarkovChain.het (diversityTwoEpochCopies 4) j) 2 = 441 / 2048 ∧
      (∫ w, neutralHeterozygosity (w 1) ∂wfCalendarPathLaw P diversityTwoEpochClock) =
        Real.exp (-(3 / 4)) / 2 ∧
      441 / 2048 < ∫ w, neutralHeterozygosity (w 1) ∂wfCalendarPathLaw P diversityTwoEpochClock := by
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists (x := 1 / 2) (by constructor <;> norm_num)
  have hpos (s : ℕ) (_ : s < 4) : 0 < diversityTwoEpochCopies (s + 1) := by
    unfold diversityTwoEpochCopies
    split <;> decide
  have hfinite := MarkovChain.wfVarExpect_het diversityTwoEpochCopies 4 hpos 2
  norm_num [prod_range_succ, diversityTwoEpochCopies, MarkovChain.het] at hfinite
  have htime : diversityTwoEpochClock 1 = 3 / 4 := by
    rw [diversityTwoEpochClock_after (by norm_num)]
    norm_num
  have hmean := hP.integral_calendar_heterozygosity diversityTwoEpochClock 1
  rw [htime] at hmean
  rw [show neutralHeterozygosity (1 / 2) = 1 / 2 by norm_num [neutralHeterozygosity]] at hmean
  push_cast at hmean
  have hstrict := wf_calendar_finite_lt_diffusion diversityTwoEpochCopies (k := 4)
    (by decide) hpos 2 (by norm_num [MarkovChain.het, diversityTwoEpochCopies])
    (P := P) (by convert hP using 1; norm_num [diversityTwoEpochCopies])
    diversityTwoEpochClock 1 (by rw [htime]; norm_num [sum_range_succ, diversityTwoEpochCopies])
  exact ⟨P, hP, hfinite, by rw [hmean]; ring, hfinite ▸ hstrict⟩

end Rhone.Diffusion
