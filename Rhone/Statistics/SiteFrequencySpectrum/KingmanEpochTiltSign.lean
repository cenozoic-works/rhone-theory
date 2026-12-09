/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.SiteFrequencySpectrum.KingmanEpochRewardLaplace

/-! # Sign of the site-count tilt of the neutral Kingman diversity numerator -/

@[expose] public section
namespace Rhone.Statistics
open Finset Coalescent MeasureTheory
open scoped NNReal

private theorem strict_weighted_covariance {ι : Type*} [Fintype ι] (w d h : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hmean : ∑ i, w i * d i = 0)
    (hopp : ∀ i j, (d i - d j) * (h i - h j) ≤ 0)
    (hdiff : ∃ i j, (d i - d j) * (h i - h j) < 0) :
    ∑ i, w i * d i * h i < 0 := by
  classical
  obtain ⟨a,b,hab⟩ := hdiff
  let term (i j : ι) := w i * w j * ((d i - d j) * (h i - h j))
  have hn (i j : ι) : term i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (hw i) (hw j)).le (hopp i j)
  have hn' : term a b < 0 := mul_neg_of_pos_of_neg (mul_pos (hw a) (hw b)) hab
  have hs : (∑ i, ∑ j, term i j) < 0 := Finset.sum_neg'
    (fun i _ => sum_nonpos fun j _ => hn i j)
    ⟨a, mem_univ _, Finset.sum_neg' (fun j _ => hn a j) ⟨b, mem_univ _, hn'⟩⟩
  have he : (∑ i, ∑ j, term i j) =
      (∑ i, w i * d i * h i) * (∑ j, w j) - (∑ i, w i * d i) * (∑ j, w j * h j) -
      (∑ i, w i * h i) * (∑ j, w j * d j) + (∑ i, w i) * (∑ j, w j * d j * h j) := by
    simp_rw [sum_mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by dsimp [term]; ring
  rw [he, hmean, zero_mul, mul_zero, sub_zero, sub_zero, mul_comm (∑ i, w i)] at hs
  have hpos : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ => (hw i).le) ⟨a,mem_univ _,hw a⟩
  by_contra! hz
  linarith [mul_nonneg hz hpos.le]

private noncomputable def weight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
private noncomputable def tilt (t : ℝ) (i : ℕ) : ℝ := ((i : ℝ)+1) / ((i : ℝ)+1+t)

private theorem epoch_recenter (n : ℕ) : (∑ i ∈ range (n-1), weight i) = (tajimaA1 n : ℝ) := by
  unfold tajimaA1
  generalize n - 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, harmonic_succ]
    unfold weight
    push_cast
    simp [one_div]

private theorem telescope (m : ℕ) :
    (∑ i ∈ range m, (1 : ℝ) / (((i : ℝ)+2)*((i : ℝ)+3))) =
      1/2 - 1/((m : ℝ)+2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    have h1 : (m : ℝ)+2 ≠ 0 := by positivity
    have h2 : (m : ℝ)+3 ≠ 0 := by positivity
    rw [show (m : ℝ)+1+2 = m+3 by ring]
    field_simp
    ring

private theorem contrast_centered {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ range (n-1), weight i * kingmanEpochTajimaSiteContrast n (i+2) = 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (n : ℝ)-1 ≠ 0 := by linarith
  have hA := (tajimaA1_real_pos hn).ne'
  have hi (i : ℕ) : weight i * kingmanEpochTajimaSiteContrast n (i+2) =
      (2*((n : ℝ)+1)/((n : ℝ)-1)) * (1 / (((i : ℝ)+2)*((i : ℝ)+3))) -
        weight i / (tajimaA1 n : ℝ) := by
    unfold weight kingmanEpochTajimaSiteContrast
    push_cast
    have hi1 : (i : ℝ)+1 ≠ 0 := by positivity
    have hi2 : (i : ℝ)+2 ≠ 0 := by positivity
    have hi3 : (i : ℝ)+2+1 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hi]
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, telescope, epoch_recenter,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hA]
  have h : (n : ℝ)-1+2 = (n : ℝ)+1 := by ring
  rw [h]
  field_simp
  ring

private theorem contrast_antitone {n : ℕ} (hn : 2 ≤ n) :
    Antitone fun i : ℕ => kingmanEpochTajimaSiteContrast n (i+2) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hijR : (i : ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (n : ℝ) - 1 := by linarith
  let F (k : ℕ) : ℝ := ((k : ℝ)+1) / (((k : ℝ)+2)*((k : ℝ)+3))
  have he (k : ℕ) : kingmanEpochTajimaSiteContrast n (k+2) =
      (2*((n : ℝ)+1)/((n : ℝ)-1)) * F k - 1/(tajimaA1 n : ℝ) := by
    unfold kingmanEpochTajimaSiteContrast F
    push_cast
    apply sub_left_inj.mpr
    have ha : (k : ℝ)+2 ≠ 0 := by positivity
    have hb : (k : ℝ)+3 ≠ 0 := by positivity
    rw [show (k : ℝ)+2+1 = k+3 by ring]
    field_simp
    ring
  change kingmanEpochTajimaSiteContrast n (j+2) ≤ kingmanEpochTajimaSiteContrast n (i+2)
  rw [he j,he i]
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hN.le)
  unfold F
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h1 : 0 ≤ (i : ℝ)*j + i + j - 1 := by nlinarith [mul_nonneg hi hj]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ j-i by linarith) h1]

private theorem tilt_strict {t : ℝ} (ht : 0 < t) : StrictMono (tilt t) := by
  intro i j hij
  unfold tilt
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h : (i : ℝ) < j := by exact_mod_cast hij
  nlinarith [mul_pos (sub_pos.mpr h) ht]

/-- At a positive tilt t, the total centered epoch contribution is strictly negative
for every sample of at least four copies. The mutation parameter enters only through t. -/
theorem kingman_epoch_tilt_sum_neg {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    (∑ i ∈ range (n-1), kingmanEpochTajimaSiteContrast n (i+2) / ((i : ℝ)+1+t)) < 0 := by
  let d (i : Fin (n-1)) := kingmanEpochTajimaSiteContrast n (i.val+2)
  let w (i : Fin (n-1)) := weight i.val
  let h (i : Fin (n-1)) := tilt t i.val
  have hw (i : Fin (n-1)) : 0 < w i := by dsimp [w, weight]; positivity
  have hbase : ∑ i, w i * d i = 0 := by
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => weight i * kingmanEpochTajimaSiteContrast n (i+2))
      (n-1)).trans (contrast_centered (by omega))
  have hanti : Antitone d := fun _ _ hle => contrast_antitone (by omega : 2 ≤ n) hle
  have hmono : Monotone h := fun _ _ hle => (tilt_strict ht).monotone hle
  have ho (i j : Fin (n-1)) : (d i - d j) * (h i - h j) ≤ 0 := by
    rcases le_total i j with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hanti h)) (sub_nonpos.mpr (hmono h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti h)) (sub_nonneg.mpr (hmono h))
  let a : Fin (n-1) := ⟨0,by omega⟩
  let b : Fin (n-1) := ⟨2,by omega⟩
  have hd : d b < d a := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d, a, b, kingmanEpochTajimaSiteContrast]
    norm_num
    have h1 : 0 < (n : ℝ)-1 := by linarith
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (show 0 < (n : ℝ)+1 by positivity) h1]
  have hh : h a < h b := tilt_strict ht (by decide : (0 : ℕ) < 2)
  have hs := strict_weighted_covariance w d h hw hbase ho
    ⟨a,b, mul_neg_of_pos_of_neg (sub_pos.mpr hd) (sub_neg.mpr hh)⟩
  change ∑ i : Fin (n-1), (fun j : ℕ => weight j * kingmanEpochTajimaSiteContrast n (j+2) * tilt t j) i < 0 at hs
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => weight j * kingmanEpochTajimaSiteContrast n (j+2) * tilt t j) (n-1)] at hs
  convert hs using 1
  apply sum_congr rfl
  intro i _
  unfold weight tilt
  field_simp

/-- On the actual marked Kingman genealogy, tilting by z to the total number of sites
gives a strictly negative expected centered diversity for all 0 < z < 1, all positive
mutation rates, and every sample size n ≥ 4. -/
theorem markedKingman_tajima_centered_pgf_neg {n : ℕ} (hn : 4 ≤ n)
    (θ : ℝ≥0) (hθ : 0 < θ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (∫ x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ),
      markedKingmanTajimaNumerator n x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw n θ) < 0 := by
  let t := (θ : ℝ) * (1 - z)
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have ht : 0 < t := mul_pos hθR (sub_pos.mpr hz.2)
  have hp (i : Fin (n-1)) : 0 < (n : ℝ)-1-(i : ℕ) := by
    have h : i.val+1 < n := by have := i.isLt; omega
    have h' : (i : ℝ)+1 < n := by exact_mod_cast h
    linarith
  let f (j : ℕ) := kingmanEpochTajimaSiteContrast n (j+2) / ((j : ℝ)+1+t)
  have hsum : (∑ i : Fin (n-1), (θ : ℝ) * kingmanEpochTajimaSiteContrast n (n-i.val) /
      ((n : ℝ)-1-(i : ℕ)+t)) = (θ : ℝ) * ∑ j ∈ range (n-1), f j := by
    rw [← sum_range_reflect f (n-1), ← Fin.sum_univ_eq_sum_range (fun j => f (n-1-1-j)) (n-1), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    have h1 : n-1-1-i.val+2=n-i.val := by omega
    have h2 : n-1-1-i.val+1+i.val+1=n := by omega
    have h3 : ((n-1-1-i.val : ℕ) : ℝ) + 1 + (i : ℕ) + 1 = n := by exact_mod_cast h2
    dsimp [f]
    rw [h1, show (n : ℝ)-1-(i : ℕ) = ((n-1-1-i.val : ℕ) : ℝ)+1 by linarith, mul_div_assoc]
  rw [markedKingman_tajima_centered_pgf (by omega : 2 ≤ n) θ hz]
  change (∏ i : Fin (n-1), (1 : ℝ)/(1 + t/((n : ℝ)-1-(i : ℕ)))) *
    (z * ∑ i : Fin (n-1), (θ : ℝ) * kingmanEpochTajimaSiteContrast n (n-i.val) /
      ((n : ℝ)-1-(i : ℕ)+t)) < 0
  rw [hsum]
  apply mul_neg_of_pos_of_neg
  · exact Finset.prod_pos fun i _ => one_div_pos.mpr (by linarith [div_pos ht (hp i)])
  · exact mul_neg_of_pos_of_neg hz.1 (mul_neg_of_pos_of_neg hθR (kingman_epoch_tilt_sum_neg hn ht))

end Rhone.Statistics
