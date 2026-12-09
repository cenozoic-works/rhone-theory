/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity

/-! # Finite-window Wright–Fisher inbreeding at changing census -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.WrightFisherInbreedingWindow

open Finset EffectiveSpectrum

/-- The probability that independent uniform parental labels of two distinct children agree. -/
def parentPairCollision (M : ℕ) : ℝ :=
  (∑ a : Fin M, ∑ b : Fin M, if b = a then (1 : ℝ) else 0) / (M : ℝ) ^ 2

theorem parentPairCollision_eq {M : ℕ} (hM : 0 < M) :
    parentPairCollision M = 1 / (M : ℝ) := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [parentPairCollision]
  field_simp

/-- At a successful ancestral draw both labels are distinct and the next reproduction map
is independent. -/
def windowSurvival (M : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∏ s ∈ range t, (1 - parentPairCollision (M s))

theorem windowSurvival_eq (M : ℕ → ℕ) (hM : ∀ s, 0 < M s) (t : ℕ) :
    windowSurvival M t = ∏ s ∈ range t, (1 - 1 / (M s : ℝ)) := by
  unfold windowSurvival
  apply prod_congr rfl
  intro s _
  rw [parentPairCollision_eq (hM s)]

private theorem parentDeficit_bounds {M : ℕ} (hM : 0 < M) :
    0 ≤ 1 - 1 / (M : ℝ) ∧ 1 - 1 / (M : ℝ) < 1 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).2 hm),
    sub_lt_self _ (one_div_pos.mpr (by positivity))⟩

private theorem windowSurvival_bounds (M : ℕ → ℕ) (hM : ∀ s, 0 < M s)
    {t : ℕ} (ht : 0 < t) : 0 ≤ windowSurvival M t ∧ windowSurvival M t < 1 := by
  rw [windowSurvival_eq M hM]
  have hn (s) := (parentDeficit_bounds (hM s)).1
  have hl (s) := (parentDeficit_bounds (hM s)).2
  refine ⟨prod_nonneg (fun s _ => hn s), ?_⟩
  cases t with
  | zero => omega
  | succ t =>
    rw [prod_range_succ]
    exact (mul_le_of_le_one_left (hn t)
      (prod_le_one₀ (fun s _ => hn s) (fun s _ => (hl s).le))).trans_lt (hl t)

/-- Heterozygosity when the two labels are sampled without replacement. -/
def distinctNonidentity (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  (1 - 1 / (M : ℝ))⁻¹ * het M i

/-- Conditioning the child draw to be distinct puts the one-step deficit on the parent census. -/
theorem wfResize_expect_distinctNonidentity {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (i : Fin (M + 1)) :
    ∑ j, wfResize M N i j * distinctNonidentity N j =
      (1 - 1 / (M : ℝ)) * distinctNonidentity M i := by
  have hpos (n : ℕ) (hn : 2 ≤ n) : 0 < 1 - 1 / (n : ℝ) := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  calc
    _ = (1 - 1 / (N : ℝ))⁻¹ * ∑ j, wfResize M N i j * het N j := by
      unfold distinctNonidentity
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [wfResize_expect_het M (by omega : 0 < N)]
      unfold distinctNonidentity
      rw [← mul_assoc, inv_mul_cancel₀ (hpos N hN).ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ (hpos M hM).ne', one_mul]

theorem wfVarExpect_distinctNonidentity (M : ℕ → ℕ) (hM : ∀ s, 2 ≤ M s)
    (t : ℕ) (i : Fin (M 0 + 1)) :
    wfVarExpect M t (distinctNonidentity (M t)) i =
      windowSurvival M t * distinctNonidentity (M 0) i := by
  have hp (s) : 0 < M s := by have := hM s; omega
  rw [windowSurvival_eq M hp]
  induction t with
  | zero => simp [wfVarExpect]
  | succ t ih =>
    have e : (fun k => ∑ j, wfResize (M t) (M (t + 1)) k j *
      distinctNonidentity (M (t + 1)) j) =
        fun k : Fin (M t + 1) => (1 - 1 / (M t : ℝ)) * distinctNonidentity (M t) k := by
      funext k
      exact wfResize_expect_distinctNonidentity (hM t) (hM (t + 1)) k
    simp only [wfVarExpect]
    rw [e, wfVarExpect_const_mul]
    beta_reduce
    rw [ih, prod_range_succ]
    ring

/-- The exact haploid equivalent is measured in gene copies. -/
theorem haploid_window_effective_size (M : ℕ → ℕ) (hM : ∀ s, 0 < M s)
    {t : ℕ} (ht : 0 < t) :
    let L := ∏ s ∈ range t, (1 - 1 / (M s : ℝ))
    let Ne := 1 / (1 - L ^ (1 / (t : ℝ)))
    windowSurvival M t = L ∧ 0 < Ne ∧ (1 - 1 / Ne) ^ t = L := by
  intro L Ne
  have hL : windowSurvival M t = L := windowSurvival_eq M hM t
  have hb := windowSurvival_bounds M hM ht
  rw [hL] at hb
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  exact ⟨hL, one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hb.1 hb.2 (one_div_pos.mpr ht'))),
    cycleNe_spec hb.1 ht.ne'⟩

/-- For random-gamete diploid Wright–Fisher the effective size is measured in individuals. -/
theorem diploid_window_effective_size (N : ℕ → ℕ) (hN : ∀ s, 0 < N s)
    {t : ℕ} (ht : 0 < t) :
    let L := ∏ s ∈ range t, (1 - 1 / (2 * (N s : ℝ)))
    let Ne := 1 / (2 * (1 - L ^ (1 / (t : ℝ))))
    windowSurvival (fun s => 2 * N s) t = L ∧ 0 < Ne ∧ (1 - 1 / (2 * Ne)) ^ t = L := by
  intro L Ne
  have h := haploid_window_effective_size (fun s => 2 * N s)
    (fun s => Nat.mul_pos (by decide) (hN s)) ht
  dsimp only at h
  push_cast at h
  have hscale : Ne = (1 / (1 - L ^ (1 / (t : ℝ)))) / 2 := by
    simp [Ne, div_eq_mul_inv, mul_inv_rev]
  refine ⟨h.1, ?_, ?_⟩
  · rw [hscale]
    exact div_pos h.2.1 (by norm_num)
  · rw [show 2 * Ne = 1 / (1 - L ^ (1 / (t : ℝ))) by rw [hscale]; ring]
    exact h.2.2

end Rhone.MarkovChain.WrightFisherInbreedingWindow
