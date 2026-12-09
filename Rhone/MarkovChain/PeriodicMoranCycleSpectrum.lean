/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Rhone.MarkovChain.MoranCannings

/-! # Eigenvalue effective size of Moran cycles with Wright–Fisher redraws -/

@[expose] public section

namespace Rhone.MarkovChain.EffectiveSpectrum

open Finset

private theorem cycleStage_multiplier_bounds (M k : ℕ → ℕ) (hM : ∀ j, 2 ≤ M j) (j : ℕ) :
    let a : ℝ := (1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M (j + 1) : ℝ))
    0 < a ∧ a < 1 := by
  have hj : (2 : ℝ) ≤ M j := by exact_mod_cast hM j
  have hs : (4 : ℝ) ≤ (M j : ℝ)^2 := by nlinarith
  have hnext : (2 : ℝ) ≤ M (j + 1) := by exact_mod_cast hM (j + 1)
  have hA : 0 < 1 - 2 / ((M j : ℝ)^2) :=
    sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  have hB : 0 < 1 - 1 / (M (j + 1) : ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  have ha : (1 - 2 / ((M j : ℝ)^2)) ^ k j ≤ 1 :=
    pow_le_one₀ hA.le (sub_le_self _ (by positivity))
  dsimp
  exact ⟨mul_pos (pow_pos hA _) hB,
    (mul_le_of_le_one_left hB.le ha).trans_lt (by
      have : 0 < 1 / (M (j + 1) : ℝ) := by positivity
      linarith)⟩

theorem cycleMult_pos_lt_one (M k : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hM : ∀ j, 2 ≤ M j) : 0 < cycleMult M k m ∧ cycleMult M k m < 1 := by
  let factor (j : ℕ) : ℝ :=
    (1 - 2 / ((M j : ℝ)^2)) ^ k j * (1 - 1 / (M (j + 1) : ℝ))
  have hfactor (j : ℕ) : 0 < factor j ∧ factor j < 1 := cycleStage_multiplier_bounds M k hM j
  change 0 < (∏ j ∈ range m, factor j) ∧ (∏ j ∈ range m, factor j) < 1
  refine ⟨Finset.prod_pos (fun j _ => (hfactor j).1), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [prod_range_succ]
  exact (mul_le_of_le_one_left (hfactor d).1.le
    (prod_le_one₀ (fun j _ => (hfactor j).1.le) (fun j _ => (hfactor j).2.le))).trans_lt
      (hfactor d).2

/--
Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eq. (VI-39)–(VI-44); felsenstein_teg2019, sec.
VI.8, p. 273, eq. (VI-55). -/
theorem moran_redraw_cycle_spectral_size (M k : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hM : ∀ j, 2 ≤ M j) (hper : ∀ j, M (j + m) = M j ∧ k (j + m) = k j) :
    let L := cycleMult M k m
    let T := cycleSteps k m
    (∀ i ≤ M 0, cycleOp M k m (Hfun (M 0)) i = L * Hfun (M 0) i) ∧
    (∀ i, 0 < i ∧ i < M 0 → 0 < Hfun (M 0) i) ∧
    IsPerronRoot (killed (M 0) (cycleKernel M k m)) L ∧
    0 < cycleNe L T ∧ (1 - 1 / cycleNe L T) ^ T = L := by
  obtain ⟨heigen, hperron, hsize⟩ := periodic_eigen M k m hm hM hper
  obtain ⟨hLpos, hLlt⟩ := cycleMult_pos_lt_one M k hm hM
  have hT : 0 < (cycleSteps k m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (cycleSteps_pos k hm)
  exact ⟨heigen, fun _ hi => Hfun_pos hi, hperron,
    one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hLpos.le hLlt (one_div_pos.mpr hT))), hsize⟩

/-- Source: cannings1974, sec. 3.2, p. 269. -/
theorem moran_redraw_cannings_event_expectation (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ)
    (i : Fin (N + 1)) :
    moranOp N f i.val = (moranModel N hN).countKernel.expect (fun j => f j.val) i := by
  rw [moranModel_countKernel]
  exact moranOp_eq_expect N i.val (Nat.le_of_lt_succ i.isLt) f

theorem cannings_moran_redraw_cycle_spectral_size (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j)
    (hper : ∀ j, M (j + m) = M j ∧ k (j + m) = k j) :
    let L := cycleMult M k m
    let T := cycleSteps k m
    (∀ j (h : 0 < M j), (moranModel (M j) h).countKernel = moran (M j) 1) ∧
    (∀ i ≤ M 0, cycleOp M k m (Hfun (M 0)) i = L * Hfun (M 0) i) ∧
    (∀ i, 0 < i ∧ i < M 0 → 0 < Hfun (M 0) i) ∧
    IsPerronRoot (killed (M 0) (cycleKernel M k m)) L ∧
    0 < cycleNe L T ∧ (1 - 1 / cycleNe L T) ^ T = L :=
  ⟨fun j h => moranModel_countKernel (M j) h,
    moran_redraw_cycle_spectral_size M k m hm hM hper⟩

end Rhone.MarkovChain.EffectiveSpectrum
