/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Analysis.ExponentialChordBounds
public import Rhone.MarkovChain.Diploid.FixationBarriers

/-! # Finite-census bounds at complete linkage

The normalized geometric curve on counts becomes Durrett's diffusion scale as
per-generation selection tends to zero with the scaled selection held fixed.
-/

@[expose] public section

namespace Rhone.MarkovChain.DiploidWeakSelectionFixation

open DiploidFixationBarriers

/-- Normalized exponential fixation curve evaluated on gene-copy counts. -/
noncomputable def countScale (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  (1-Real.exp (-t)^k)/(1-Real.exp (-t)^m)

private theorem scaleEnd {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < 1-Real.exp (-t)^m := by
  apply sub_pos.mpr
  rw [← Real.exp_nat_mul]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by exact_mod_cast hm) (neg_lt_zero.mpr ht))

private theorem binomial_scale (m : ℕ) (p t : ℝ) :
    (∑ j : Fin (m+1), binomRow m p j * countScale m t j) =
      (1-(p*Real.exp (-t)+(1-p))^m)/(1-Real.exp (-t)^m) := by
  simp only [countScale, ← mul_div_assoc, mul_sub, mul_one, ← Finset.sum_div,
    Finset.sum_sub_distrib, binomial_pgf]
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow m p j) (m+1), sum_binomRow]

private theorem exp_grid_power {m : ℕ} (hm : 0 < m) (t : ℝ) (k : Fin (m + 1)) :
    Real.exp (-t * ((k : ℝ) / m)) ^ m = Real.exp (-t) ^ (k : ℕ) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Explicit two-sided bounds on the original labelled fixation event for the
additive diploid Wright–Fisher chain. The selection coefficient is per generation. -/
theorem finite_focal_bounds {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8)
    (i : EqualEffectCount (2 * N)) :
    let m := 2 * N
    let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    let l := 2 * s / (1 + 3 * s)
    let u := 2 * s / (1 - 4 * s)
    ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal m} ∈
      Set.Icc (countScale m l i.1 * equalEffectRatio i)
        (countScale m u i.1 * equalEffectRatio i) := by
  intro m C l u
  have hm : 0 < m := by dsimp [m]; omega
  have hl : 0 < l := div_pos (by linarith) (by linarith)
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  have hdrift (k : Fin (m + 1)) :
      countScale m l k ≤ C.expect (fun j => countScale m l j) k ∧
      C.expect (fun j => countScale m u j) k ≤ countScale m u k := by
    let q := (k : ℝ) / m
    have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [q]; positivity,
        (div_le_one (by exact_mod_cast hm)).2 (by exact_mod_cast Fin.is_le k)⟩
    let p := q + s * (q * (1 - q)) / (1 + 2 * s * q)
    have hD : 0 < 1 + 2 * s * q := by nlinarith [mul_nonneg hs.le hq.1]
    have hp0 : 0 ≤ p := by
      dsimp [p]
      exact add_nonneg hq.1
        (div_nonneg (mul_nonneg hs.le (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))) hD.le)
    have hp1 : p ≤ 1 := by
      dsimp [p]
      rw [← le_sub_iff_add_le', div_le_iff₀ hD]
      nlinarith [mul_nonneg hs.le (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)), sub_nonneg.mpr hq.2]
    have hsel : Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 q = p := by
      rw [diploid_equalEffect_selected_class_probability hs.le hq.1]
      dsimp [p]
      ring
    have hrow (t : ℝ) : C.expect (fun j => countScale m t j) k =
        (1 - (p * Real.exp (-t) + (1 - p)) ^ m) / (1 - Real.exp (-t) ^ m) := by
      change (∑ j : Fin (m + 1),
        binomRow m (Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 q) j * countScale m t j) = _
      rw [hsel, binomial_scale]
    obtain ⟨a, b⟩ := Rhone.Analysis.ExponentialChordBounds.diploid_scale_thresholds hs hs8 hq
    change 1 - Real.exp (-l * q) ≤ (1 - Real.exp (-l)) * p at a
    change (1 - Real.exp (-u)) * p ≤ 1 - Real.exp (-u * q) at b
    have hlbase : 0 ≤ p * Real.exp (-l) + (1 - p) :=
      add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) (sub_nonneg.mpr hp1)
    have hll : (p * Real.exp (-l) + (1 - p)) ^ m ≤ Real.exp (-l) ^ k.val := by
      rw [← exp_grid_power hm l k]
      exact pow_le_pow_left₀ hlbase (by change _ ≤ Real.exp (-l * q); nlinarith only [a]) _
    have huu : Real.exp (-u) ^ k.val ≤ (p * Real.exp (-u) + (1 - p)) ^ m := by
      rw [← exp_grid_power hm u k]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (by change Real.exp (-u * q) ≤ _; nlinarith only [b]) _
    rw [hrow, hrow]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub_left hll 1) (scaleEnd hm hl).le,
      div_le_div_of_nonneg_right (sub_le_sub_left huu 1) (scaleEnd hm hu).le⟩
  apply focal_fixation_between hN hs.le (fun j => countScale m l j) (fun j => countScale m u j)
  · simp [countScale]
  · simp [countScale]
  · change (1 - Real.exp (-l) ^ m) / (1 - Real.exp (-l) ^ m) = 1
    exact div_self (scaleEnd hm hl).ne'
  · change (1 - Real.exp (-u) ^ m) / (1 - Real.exp (-u) ^ m) = 1
    exact div_self (scaleEnd hm hu).ne'
  · exact fun j => (hdrift j).1
  · exact fun j => (hdrift j).2

open Rhone.Analysis.ExponentialChordBounds

private theorem countScale_diffusionScale {m : ℕ} (hm : 0 < m) (t : ℝ) (k : ℕ) :
    countScale m t k = diffusionScale (m * t) ((k : ℝ) / m) := by
  have hcast : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have harg : -((m : ℝ) * t) * ((k : ℝ) / m) = (k : ℝ) * (-t) := by
    field_simp
  have hrate : -((m : ℝ) * t) = (m : ℝ) * (-t) := by ring
  rw [countScale, diffusionScale, ← Real.exp_nat_mul, ← Real.exp_nat_mul, harg, hrate]

/-- Uniform error for the original fixation event on the entire finite grid.
In particular, the result applies to the isolated control when the two counts agree. -/
theorem finite_focal_diffusion_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (i : EqualEffectCount (2 * N)) :
    let m := 2 * N
    let s := σ / (m : ℝ)
    let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    |((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal m} -
      diffusionScale (2 * σ) ((i.1 : ℝ) / m) * equalEffectRatio i| ≤ 4 * σ ^ 2 / m := by
  intro m s C
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < s := div_pos hσ hm'
  have hs8 : s ≤ 1 / 8 := hσ8
  have hσ' : σ = (m : ℝ) * s := by dsimp [s]; field_simp
  let l := 2 * s / (1 + 3 * s)
  let u := 2 * s / (1 - 4 * s)
  let q := (i.1 : ℝ) / m
  let r := equalEffectRatio i
  have hlD : 0 < 1 + 3 * s := by linarith
  have huD : 0 < 1 - 4 * s := by linarith
  have hl : 0 < l := div_pos (by linarith) hlD
  have hu : 0 < u := div_pos (by linarith) huD
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [q]; positivity, (div_le_one hm').2 (by exact_mod_cast Fin.is_le i.1)⟩
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := equalEffectRatio_mem i
  have hlo : l ≤ 2 * s := div_le_self (by linarith) (by linarith)
  have hhi : 2 * s ≤ u := (le_div_iff₀ huD).2 (by nlinarith only [sq_nonneg s])
  have hlo' : 2 * s - l ≤ 16 * s ^ 2 := by
    have h : 2 * s - 16 * s ^ 2 ≤ l := (le_div_iff₀ hlD).2 (by
      nlinarith only [sq_nonneg s, mul_nonneg (sq_nonneg s) hs.le])
    linarith only [h]
  have hhi' : u - 2 * s ≤ 16 * s ^ 2 := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ huD).2
    nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - 8 * s by linarith)]
  have hlrate : |(m : ℝ) * l - 2 * σ| ≤ (m : ℝ) * (16 * s ^ 2) := by
    rw [hσ', show (m : ℝ) * l - 2 * ((m : ℝ) * s) = m * (l - 2 * s) by ring, abs_mul,
      abs_of_pos hm', abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
    exact mul_le_mul_of_nonneg_left hlo' hm'.le
  have hurate : |(m : ℝ) * u - 2 * σ| ≤ (m : ℝ) * (16 * s ^ 2) := by
    rw [hσ', show (m : ℝ) * u - 2 * ((m : ℝ) * s) = m * (u - 2 * s) by ring, abs_mul,
      abs_of_pos hm', abs_of_nonneg (sub_nonneg.mpr hhi)]
    exact mul_le_mul_of_nonneg_left hhi' hm'.le
  have herr : (1 / 4 : ℝ) * ((m : ℝ) * (16 * s ^ 2)) = 4 * σ ^ 2 / m := by
    rw [hσ']
    field_simp
    ring
  have hscale (t : ℝ) (ht : 0 < t)
      (h : |(m : ℝ) * t - 2 * σ| ≤ (m : ℝ) * (16 * s ^ 2)) :
      |(countScale m t i.1 - diffusionScale (2 * σ) q) * r| ≤ 4 * σ ^ 2 / m := by
    rw [countScale_diffusionScale hm, abs_mul, abs_of_nonneg hr.1]
    calc
      _ ≤ |diffusionScale (m * t) q - diffusionScale (2 * σ) q| :=
        mul_le_of_le_one_right (abs_nonneg _) hr.2
      _ ≤ (1 / 4) * |(m : ℝ) * t - 2 * σ| :=
        diffusionScale_lipschitz (mul_pos hm' ht) (by linarith) hq
      _ ≤ _ := by rw [← herr]; exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨h₀, h₁⟩ := finite_focal_bounds hN hs hs8 i
  obtain ⟨lo, _⟩ := abs_le.mp (hscale l hl hlrate)
  obtain ⟨_, hi⟩ := abs_le.mp (hscale u hu hurate)
  apply abs_le.mpr
  change countScale m l i.1 * r ≤ _ at h₀
  change _ ≤ countScale m u i.1 * r at h₁
  change -(4 * σ ^ 2 / m) ≤ _ - diffusionScale (2 * σ) q * r ∧
    _ - diffusionScale (2 * σ) q * r ≤ 4 * σ ^ 2 / m
  exact ⟨by nlinarith only [h₀, lo], by nlinarith only [h₁, hi]⟩


/-- Uniform convergence at fixed positive scaled selection over all focal and rival counts. -/
theorem uniform_focal_diffusion_limit {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : EqualEffectCount (2 * N),
      let m := 2 * N
      let s := σ / (m : ℝ)
      let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
        (by positivity) (by positivity) (by norm_num)
      |((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal m} -
        diffusionScale (2 * σ) ((i.1 : ℝ) / m) * equalEffectRatio i| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (8 * σ) (4 * σ ^ 2 / ε))
  refine ⟨N₀, ?_⟩
  intro N hN i
  have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlarge := (le_max_left (8 * σ) (4 * σ ^ 2 / ε)).trans_lt (hN₀.trans_le hN')
  have hsmall := (le_max_right (8 * σ) (4 * σ ^ 2 / ε)).trans_lt (hN₀.trans_le hN')
  have hNp : 0 < (N : ℝ) := by linarith
  have hNm : 0 < N := by exact_mod_cast hNp
  have hm : 0 < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
  have hm_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by norm_cast
  have hs : σ / (2 * N : ℕ) ≤ 1 / 8 := (div_le_iff₀ hm).2 (by rw [hm_eq]; linarith)
  have he : 4 * σ ^ 2 / (2 * N : ℕ) < ε := (div_lt_iff₀ hm).2 (by
    rw [hm_eq]
    have h := (div_lt_iff₀ hε).1 hsmall
    nlinarith only [h, mul_pos hNp hε])
  exact (finite_focal_diffusion_error hNm hσ hs i).trans_lt he


/-- With all selected copies carrying the focal label, the comparison is with
the one-dimensional diffusion fixation probability. -/
theorem isolated_focal_diffusion_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (k : Fin (2 * N + 1)) :
    let m := 2 * N
    let s := σ / (m : ℝ)
    let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    |((equalEffectCountChain C).pathLaw ⟨k, Fin.last k.val⟩).real
      {ω | ∃ n, ω n = equalEffectAllFocal m} -
        diffusionScale (2 * σ) ((k : ℝ) / m)| ≤ 4 * σ ^ 2 / m := by
  intro m s C
  have h := finite_focal_diffusion_error hN hσ hσ8 ⟨k, Fin.last k.val⟩
  by_cases hk : (k : ℕ) = 0
  · have hzero : diffusionScale (2 * σ) ((k : ℝ) / m) = 0 := by
      have hcast : (k : ℝ) = 0 := by exact_mod_cast hk
      simp [diffusionScale, hcast]
    change |_ - diffusionScale (2 * σ) ((k : ℝ) / m) *
      equalEffectRatio ⟨k, Fin.last k.val⟩| ≤ _ at h
    simpa only [hzero, zero_mul] using h
  · have hrat : equalEffectRatio (M := m) ⟨k, Fin.last k.val⟩ = 1 := by
      simp [equalEffectRatio, hk]
    simpa only [hrat, mul_one] using h

/-- At zero selection, fixation of the focal label is exactly its initial frequency. -/
theorem neutral_focal_fixation {N : ℕ} (hN : 0 < N) (i : EqualEffectCount (2 * N)) :
    let m := 2 * N
    let C := diploidSelectedCountChain N 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal m} =
      (i.2.val : ℝ) / m := by
  intro m C
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let f (k : Fin (m + 1)) := (k : ℝ) / m
  have step (k : Fin (m + 1)) : C.expect f k = f k := by
    change (∑ j : Fin (m + 1),
      binomRow m (Rhone.Dynamics.selStep 1 1 1 (f k)) j * ((j : ℝ) / m)) = f k
    have hs : Rhone.Dynamics.selStep 1 1 1 (f k) = f k := by
      simpa using diploid_equalEffect_selected_class_probability (s := 0) (q := f k) (by norm_num)
        (by dsimp [f]; positivity)
    rw [hs]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun j => binomRow m (f k) j * (j : ℝ)) (m + 1),
      sum_binomRow_mul]
    field_simp
  have hCeq : diploidSelectedCountChain N (1 + 2 * (0 : ℝ)) (1 + (0 : ℝ)) 1
      (by norm_num) (by norm_num) (by norm_num) = C := by
    simp [C]
  have h := focal_fixation_between hN (s := 0) (by norm_num) f f
    (by simp [f]) (by simp [f])
    (by change (m : ℝ) / m = 1; exact div_self hm')
    (by change (m : ℝ) / m = 1; exact div_self hm')
    (fun k => by rw [hCeq]; exact (step k).ge)
    (fun k => by rw [hCeq]; exact (step k).le) i
  rw [hCeq] at h
  have heq :
      ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal m} =
          f i.1 * equalEffectRatio i := by
    simpa using le_antisymm h.2 h.1
  rw [heq]
  by_cases hk : i.1.val = 0
  · have ha : i.2.val = 0 := by have hi := i.2.is_le; omega
    simp [f, equalEffectRatio, hk, ha]
  · have hcast : (i.1.val : ℝ) ≠ 0 := by exact_mod_cast hk
    dsimp only [f, equalEffectRatio]
    field_simp

end Rhone.MarkovChain.DiploidWeakSelectionFixation
