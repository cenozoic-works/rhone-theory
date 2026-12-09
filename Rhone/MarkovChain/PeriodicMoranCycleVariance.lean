/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PeriodicMoranCycleSpectrum
public import Rhone.MarkovChain.VaryingSizeVarianceEffective

/-! # Frequency variance for Moran events followed by Wright–Fisher census redraws -/

@[expose] public section

namespace Rhone.MarkovChain.EffectiveSpectrum

private theorem stage_preserves_frequency (M k : ℕ → ℕ) (j : ℕ) (hnext : 0 < M (j + 1)) :
    ∀ i ≤ M j, stageOp M k j (freq (M (j + 1))) i = freq (M j) i := by
  have redraw (z : ℕ) (hz : z ≤ M j) :
      wfOp (M j) (M (j + 1)) (freq (M (j + 1))) z = freq (M j) z := by
    rw [wfOp_eq_resize _ _ _ hz]
    exact wfResize_frequency_mean _ _ hnext ⟨z, Nat.lt_succ_of_le hz⟩
  have hiter := iter_eig (moranOp_good (M j)) (freq (M j)) 1
    (fun z hz => by simpa using moranOp_freq (M j) z hz) (k j)
  intro i hi
  unfold stageOp moranIter
  rw [(good_iterate (moranOp_good (M j)) (k j)).congr redraw i hi]
  simpa using hiter i hi

theorem moran_redraw_frequency_mean (M k : ℕ → ℕ) (hM : ∀ j, 0 < M j) (m : ℕ) :
    ∀ i ≤ M 0, cycleOp M k m (freq (M m)) i = freq (M 0) i := by
  induction m with
  | zero => intro i _; rfl
  | succ m ih =>
    intro i hi
    change cycleOp M k m (stageOp M k m (freq (M (m + 1)))) i = _
    rw [(cycleOp_good M k m).congr (stage_preserves_frequency M k m (hM _)) i hi, ih i hi]

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eq. (VI-39)–(VI-44), sec. VI.8, p. 273, eq.
(VI-55). -/
theorem moran_redraw_frequency_variance (M k : ℕ → ℕ) (hM : ∀ j, 0 < M j) (m i : ℕ)
    (hi : i ≤ M 0) :
    cycleOp M k m (fun z => (freq (M m) z - freq (M 0) i)^2) i =
      Hfun (M 0) i * (1 - cycleMult M k m) := by
  let x := freq (M 0) i
  have centered (z : ℕ) (_ : z ≤ M m) :
      (freq (M m) z - x)^2 =
        (1 - 2*x) * freq (M m) z + (-1) * Hfun (M m) z + x^2 := by
    unfold freq Hfun
    ring
  rw [(cycleOp_good M k m).congr centered i hi, (cycleOp_good M k m).lin (1 - 2*x) (-1) (x^2) (freq (M m)) (Hfun (M m)) i hi,
    moran_redraw_frequency_mean M k hM m i hi, cycle_Hfun M k hM m i hi]
  dsimp [x, freq, Hfun]
  ring

theorem moran_redraw_variance_matching_size (M k : ℕ → ℕ) (hM : ∀ j, 2 ≤ M j)
    (m : ℕ) (hm : 0 < m) (T : ℕ) (hT : 0 < T) :
    0 < cycleNe (cycleMult M k m) T ∧
    (1 - 1 / cycleNe (cycleMult M k m) T)^T = cycleMult M k m := by
  obtain ⟨hpos, hlt⟩ := cycleMult_pos_lt_one M k hm hM
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  exact ⟨one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hpos.le hlt (one_div_pos.mpr ht))),
    cycleNe_spec hpos.le hT.ne'⟩

/-- Source: cannings1974, sec. 3.2, p. 269. -/
theorem cannings_moran_redraw_cycle_variance (M k : ℕ → ℕ) (hM : ∀ j, 2 ≤ M j)
    (m : ℕ) (hm : 0 < m) (T : ℕ) (hT : 0 < T) :
    (∀ j (h : 0 < M j), (moranModel (M j) h).countKernel = moran (M j) 1) ∧
    (∀ i ≤ M 0, cycleOp M k m (fun z => (freq (M m) z - freq (M 0) i)^2) i =
      Hfun (M 0) i * (1 - cycleMult M k m)) ∧
    (0 < cycleNe (cycleMult M k m) T ∧
      (1 - 1 / cycleNe (cycleMult M k m) T)^T = cycleMult M k m) := by
  refine ⟨fun j h => moranModel_countKernel (M j) h, ?_, moran_redraw_variance_matching_size M k hM m hm T hT⟩
  exact fun i hi => moran_redraw_frequency_variance M k (fun j => by have := hM j; omega) m i hi

end Rhone.MarkovChain.EffectiveSpectrum
