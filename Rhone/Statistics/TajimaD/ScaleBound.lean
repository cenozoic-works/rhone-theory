module

public import Rhone.Statistics.TajimaD.FourSample
public import Rhone.Statistics.TajimaDNumerator

/-! # Tajima D scale bound -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics

open Finset

private theorem harmonic_lower (n : ℕ) (hn : 4 ≤ n) :
    3 * ((n : ℝ)-1) / ((n:ℝ)+1) < (tajimaA1 n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [tajimaA1_four]
  | succ n hn ih =>
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (0 : ℝ) < (n:ℝ)+1 := by linarith
    have hn2 : (0 : ℝ) < (n:ℝ)+2 := by linarith
    rw [tajimaA1_succ (by omega : 1 ≤ n)]
    push_cast
    have hd : 6 / (((n:ℝ)+1)*((n:ℝ)+2)) < 1/(n:ℝ) := by
      apply (div_lt_div_iff₀ (mul_pos hn1 hn2) hn0).2
      nlinarith [mul_pos (show (0:ℝ)<(n:ℝ)-1 by linarith) (show (0:ℝ)<(n:ℝ)-2 by linarith)]
    have he : 3 * (((n:ℝ)+1)-1) / (((n:ℝ)+1)+1) =
        3 * ((n:ℝ)-1) / ((n:ℝ)+1) + 6 / (((n:ℝ)+1)*((n:ℝ)+2)) := by
      field_simp
      ring
    rw [he]
    linarith

theorem tajimaE1_pos {n : ℕ} (hn : 4 ≤ n) : 0 < (tajimaE1 n : ℝ) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * ((n:ℝ)-1) / ((n:ℝ)+1) :=
    div_pos (by linarith) (by linarith)
  have hl := one_div_lt_one_div_of_lt hpos (harmonic_lower n hn)
  have hI : 1 / (3 * ((n:ℝ)-1) / ((n:ℝ)+1)) = ((n:ℝ)+1)/(3*((n:ℝ)-1)) := by
    rw [one_div_div]
  rw [hI] at hl
  unfold tajimaE1 tajimaC1 tajimaB1
  push_cast
  exact div_pos (sub_pos.mpr hl) (tajimaA1_real_pos (by omega))

private theorem a2_lower (n : ℕ) (hn : 4 ≤ n) : (49/36 : ℝ) ≤ (tajimaA2 n : ℝ) := by
  have h4 : (tajimaA2 4 : ℝ) = 49/36 := by
    norm_num [tajimaA2, Finset.sum_Icc_succ_top]
  rw [← h4]
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [tajimaA2_succ (by omega : 1 ≤ n)]
    push_cast
    linarith [show (0:ℝ) ≤ 1/(n:ℝ)^2 by positivity]

private theorem discriminant_bound (n : ℕ) (hn : 4 ≤ n) :
    (((n:ℝ)+2)/(n:ℝ))^2 < 4 * (49/36) * (tajimaB2 n : ℝ) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hn1 : (0:ℝ)<(n:ℝ)-1 := by linarith
  unfold tajimaB2
  push_cast
  have hd : (0:ℝ) < 9*(n:ℝ)*((n:ℝ)-1) := by positivity
  have hn2 : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hR : 4 * (49/36) * (2 * ((n:ℝ)^2 + n + 3) / (9*(n:ℝ)*((n:ℝ)-1))) =
      (4 * (49/36) * (2 * ((n:ℝ)^2 + n + 3))) / (9*(n:ℝ)*((n:ℝ)-1)) := by
    ring
  rw [div_pow, hR, lt_div_iff₀ hd, div_mul_eq_mul_div, div_lt_iff₀ hn2]
  have hp : 81*((n:ℝ)-1)*((n:ℝ)+2)^2 < 98*(n:ℝ)*((n:ℝ)^2+n+3) := by
    by_cases hn4 : n = 4
    · subst n
      norm_num
    · have h5 : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
      let x : ℝ := (n:ℝ)-4
      have hx : 1 ≤ x := by dsimp [x]; linarith
      have hxx : 0 ≤ x * (59*x-50) := mul_nonneg (by linarith) (by linarith)
      have hxxx : 0 ≤ x^3 := pow_nonneg (by linarith) _
      have he : 98*(n:ℝ)*((n:ℝ)^2+n+3) - 81*((n:ℝ)-1)*((n:ℝ)+2)^2 =
          17*x^3+x*(59*x-50)+268 := by dsimp [x]; ring
      apply sub_pos.mp
      rw [he]
      linarith
  have hh := mul_lt_mul_of_pos_left hp (show 0 < (n:ℝ)/9 by positivity)
  nlinarith only [hh]

theorem tajimaE2_pos {n : ℕ} (hn : 4 ≤ n) : 0 < (tajimaE2 n : ℝ) := by
  let A := (tajimaA1 n : ℝ)
  let B := (tajimaA2 n : ℝ)
  let C := (tajimaB2 n : ℝ)
  let b := ((n:ℝ)+2)/(n:ℝ)
  have ha : 0 < A := tajimaA1_real_pos (by omega)
  have hb : (49/36 : ℝ) ≤ B := a2_lower n hn
  have hc : 0 < C := by
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ)<n := by linarith
    have hn1 : (0:ℝ)<(n:ℝ)-1 := by linarith
    dsimp [C]
    unfold tajimaB2
    push_cast
    positivity
  have hd : 0 < 4*C*B-b^2 := by
    have hD : b^2 < 4*(49/36)*C := discriminant_bound n hn
    have hM := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4*C by positivity)
    nlinarith only [hD,hM]
  have hq : 0 < C*A^2-b*A+B := by
    have he : 4*C*(C*A^2-b*A+B) = (2*C*A-b)^2 + (4*C*B-b^2) := by ring
    have hP : 0 < 4*C*(C*A^2-b*A+B) := by
      rw [he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hd
    exact pos_of_mul_pos_right hP (by positivity)
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : (tajimaC2 n : ℝ) = (C*A^2-b*A+B)/A^2 := by
    unfold tajimaC2
    push_cast
    change C - ((n:ℝ)+2)/(A*n) + B/A^2 = _
    dsimp [b]
    field_simp
  unfold tajimaE2
  push_cast
  rw [hC]
  exact div_pos (div_pos hq (sq_pos_of_pos ha))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (le_trans (by norm_num) hb))

def inverseDenominator (n s : ℕ) : ℝ := (Real.sqrt (tajimaVarianceEstimate n s))⁻¹

theorem inverseDenominator_zero (n : ℕ) : inverseDenominator n 0 = 0 := by
  simp [inverseDenominator,tajimaVarianceEstimate]

theorem inverseDenominator_bound {n : ℕ} (hn : 4 ≤ n) (s : ℕ) :
    ‖inverseDenominator n s‖ ≤ (Real.sqrt (tajimaE1 n : ℝ))⁻¹ := by
  have h1 := tajimaE1_pos hn
  have h2 := tajimaE2_pos hn
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [inverseDenominator_zero, norm_zero]
    positivity
  · have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    have h : (tajimaE1 n : ℝ) ≤ tajimaVarianceEstimate n s := by
      unfold tajimaVarianceEstimate
      have he := mul_le_mul_of_nonneg_left hs' h1.le
      have hterm := mul_nonneg (mul_nonneg h2.le (Nat.cast_nonneg s))
        (sub_nonneg.mpr hs')
      linarith
    unfold inverseDenominator
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt h)

end Rhone.Statistics
