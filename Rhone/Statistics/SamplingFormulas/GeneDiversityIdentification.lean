/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.NeiGeneDiversity

/-!
# Power sums identified by the reported sample gene diversity

Source: nei1978, p. 584, eq. (2); nei_roychoudhury1974, p. 382, eq. (11). -/

@[expose] public section

namespace Rhone.Statistics.NeiGeneDiversity

open Finset Rhone.MarkovChain Rhone.Probability.FiniteDivergence

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

noncomputable def diversityMoments (n : ℕ) (p : FiniteLaw Z) : ℝ × ℝ :=
  let H := geneDiversity (univ : Finset (Fin n))
  let m := iidExpect p.mass H
  (m, iidExpect p.mass (fun y => (H y - m)^2))

theorem diversityMoments_eq (p : FiniteLaw Z) {n : ℕ} (hn : 2 ≤ n) :
    diversityMoments n p =
      (1-powerSum p.mass 2,
        (2*powerSum p.mass 2*(1-powerSum p.mass 2) +
          4*((n : ℝ)-2)*(powerSum p.mass 3-powerSum p.mass 2^2)) /
          ((n : ℝ)*(n-1 : ℝ))) := by
  have h : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
  simp only [diversityMoments, geneDiversity_unbiased p univ h, geneDiversity_variance p univ h,
    card_univ, Fintype.card_fin]

theorem moments_identify_power_sums {W : Type*} [Fintype W] [DecidableEq W] (p : FiniteLaw Z)
    (q : FiniteLaw W) {n : ℕ} (hn : 3 ≤ n) :
    diversityMoments n p = diversityMoments n q ↔
      powerSum p.mass 2 = powerSum q.mass 2 ∧ powerSum p.mass 3 = powerSum q.mass 3 := by
  rw [diversityMoments_eq p (by omega), diversityMoments_eq q (by omega), Prod.mk.injEq]
  have ht : (2 : ℝ) < n := by exact_mod_cast hn
  have hd : (n : ℝ) * (n-1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  constructor
  · rintro ⟨hm, hv⟩
    have h2 : powerSum p.mass 2 = powerSum q.mass 2 := by linarith
    rw [h2, div_left_inj' hd] at hv
    refine ⟨h2, ?_⟩
    have hh : (4*((n : ℝ)-2)) * (powerSum p.mass 3-powerSum q.mass 3) = 0 := by
      linarith only [hv]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  · rintro ⟨h2,h3⟩
    simp [h2,h3]

theorem two_copy_report (p : FiniteLaw Z) (g : ℝ → ℝ) :
    iidExpect p.mass (fun y : Fin 2 → Z => g (geneDiversity univ y)) =
      powerSum p.mass 2 * g 0 + (1-powerSum p.mass 2) * g 1 := by
  have hv (y : Fin 2 → Z) : geneDiversity univ y = if y 0 = y 1 then 0 else 1 := by
    by_cases h : y 0 = y 1
    · norm_num [geneDiversity, pairCount, collision, Fin.sum_univ_two, h]
    · norm_num [geneDiversity, pairCount, collision, Fin.sum_univ_two, h, Ne.symm h]
  have ha (y : Fin 2 → Z) : g (geneDiversity univ y) =
      g 0 + (g 1-g 0) * geneDiversity univ y := by
    rw [hv]
    split <;> ring
  have h : 2 ≤ (univ : Finset (Fin 2)).card := by simp
  simp_rw [ha, iidExpect_add, iidExpect_const p.mass p.total, iidExpect_const_mul,
    geneDiversity_unbiased p univ h]
  ring

noncomputable def twoCommon : FiniteLaw (Fin 3) where
  mass := ![1/2, 1/2, 0]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_three]

noncomputable def oneCommon : FiniteLaw (Fin 3) where
  mass := ![2/3, 1/6, 1/6]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_three]

theorem same_pair_report_different_triple_variance :
    (∀ g : ℝ → ℝ, iidExpect twoCommon.mass (fun y : Fin 2 → Fin 3 => g (geneDiversity univ y)) =
       iidExpect oneCommon.mass (fun y : Fin 2 → Fin 3 => g (geneDiversity univ y))) ∧
    diversityMoments 3 twoCommon = (1/2, 1/12) ∧
    diversityMoments 3 oneCommon = (1/2, 13/108) := by
  constructor
  · intro g
    rw [two_copy_report, two_copy_report]
    norm_num [powerSum, twoCommon, oneCommon, Fin.sum_univ_three]
  · rw [diversityMoments_eq twoCommon (by decide), diversityMoments_eq oneCommon (by decide)]
    norm_num [powerSum, twoCommon, oneCommon, Fin.sum_univ_three]

end Rhone.Statistics.NeiGeneDiversity
