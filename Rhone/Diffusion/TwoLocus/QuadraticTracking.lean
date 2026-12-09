/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDRecombinationBound

/-! # Biallelic quadratic tracking from marginal and LD errors -/

public section

noncomputable section

open MeasureTheory Filter Set MvPolynomial
open scoped Topology NNReal

namespace Rhone.Diffusion

theorem twoLocus_biallelic_quadratic_tracking_le
    (z z0 : gameteSimplex 2 2) (a : ℝ) :
    let row : (Fin 2 × Fin 2 → ℝ) → Fin 2 → ℝ := fun q i => ∑ j, q (i, j)
    let col : (Fin 2 × Fin 2 → ℝ) → Fin 2 → ℝ := fun q j => ∑ i, q (i, j)
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun q => q (0, 0) - row q 0 * col q 0
    (∑ g : Fin 2 × Fin 2,
      ((z : Fin 2 × Fin 2 → ℝ) g -
        (a * (z0 : Fin 2 × Fin 2 → ℝ) g +
          (1 - a) * row (z0 : Fin 2 × Fin 2 → ℝ) g.1 *
            col (z0 : Fin 2 × Fin 2 → ℝ) g.2)) ^ 2) ≤
      16 * (row (z : Fin 2 × Fin 2 → ℝ) 0 - row (z0 : Fin 2 × Fin 2 → ℝ) 0) ^ 2 +
        16 * (col (z : Fin 2 × Fin 2 → ℝ) 0 - col (z0 : Fin 2 × Fin 2 → ℝ) 0) ^ 2 +
        8 * (D (z : Fin 2 × Fin 2 → ℝ) - a * D (z0 : Fin 2 × Fin 2 → ℝ)) ^ 2 := by
  classical
  let G := Fin 2 × Fin 2
  let row : (G → ℝ) → Fin 2 → ℝ := fun z i => ∑ j, z (i, j)
  let col : (G → ℝ) → Fin 2 → ℝ := fun z j => ∑ i, z (i, j)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - row z 0 * col z 0
  let Phi : (G → ℝ) → G → ℝ := fun z g =>
    a * z g + (1 - a) * row z g.1 * col z g.2
  let b := a
  let d0 := D (z0 : G → ℝ)
  have hRow (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (i : Fin 2) :
      row z i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun _ _ => hz.1 _), ?_⟩
    calc
      row z i ≤ ∑ i : Fin 2, ∑ j : Fin 2, z (i, j) :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hz.1 _)
          (Finset.mem_univ i)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hCol (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (j : Fin 2) :
      col z j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun _ _ => hz.1 _), ?_⟩
    calc
      col z j ≤ ∑ j : Fin 2, ∑ i : Fin 2, z (i, j) :=
        Finset.single_le_sum (f := fun j : Fin 2 => ∑ i : Fin 2, z (i, j))
          (fun j _ => Finset.sum_nonneg fun i _ => hz.1 (i, j)) (Finset.mem_univ j)
      _ = 1 := by rw [Finset.sum_comm]; simpa only [Fintype.sum_prod_type] using hz.2
  have hSum (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      z (0, 0) + z (0, 1) + z (1, 0) + z (1, 1) = 1 := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hz.2
  have hDet (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      D z = z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0) := by
    have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith [hSum z hz]
    dsimp [D, row, col]
    simp only [Fin.sum_univ_two]
    rw [hh]
    ring
  have hRowOne (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      row z 1 = 1 - row z 0 := by
    dsimp [row]
    simp only [Fin.sum_univ_two]
    linarith [hSum z hz]
  have hColOne (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      col z 1 = 1 - col z 0 := by
    dsimp [col]
    simp only [Fin.sum_univ_two]
    linarith [hSum z hz]
  have hDecomp (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (g : G) :
      z g = row z g.1 * col z g.2 + (if g.1 = g.2 then (1 : ℝ) else -1) * D z := by
    rw [hDet z hz]
    dsimp only [row, col]
    have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith [hSum z hz]
    rcases g with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
    all_goals rw [hh]; ring
  have hTarget (g : G) : Phi (z0 : G → ℝ) g =
      row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2 +
        (if g.1 = g.2 then (1 : ℝ) else -1) * (b * d0) := by
    have hh := hDecomp (z0 : G → ℝ) z0.property g
    dsimp only [Phi]
    rw [hh]
    dsimp only [d0]
    ring
  have hRowDiff (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (i : Fin 2) :
      |row z i - row (z0 : G → ℝ) i| = |row z 0 - row (z0 : G → ℝ) 0| := by
    fin_cases i
    · rfl
    · change |row z (1 : Fin 2) - row (z0 : G → ℝ) (1 : Fin 2)| = _
      rw [hRowOne z hz, hRowOne (z0 : G → ℝ) z0.property,
        show (1 - row z 0) - (1 - row (z0 : G → ℝ) 0) =
          -(row z 0 - row (z0 : G → ℝ) 0) by ring, abs_neg]
  have hColDiff (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (i : Fin 2) :
      |col z i - col (z0 : G → ℝ) i| = |col z 0 - col (z0 : G → ℝ) 0| := by
    fin_cases i
    · rfl
    · change |col z (1 : Fin 2) - col (z0 : G → ℝ) (1 : Fin 2)| = _
      rw [hColOne z hz, hColOne (z0 : G → ℝ) z0.property,
        show (1 - col z 0) - (1 - col (z0 : G → ℝ) 0) =
          -(col z 0 - col (z0 : G → ℝ) 0) by ring, abs_neg]
  have hSquareSum (a x y : ℝ) (h : |a| ≤ |x| + |y|) : a ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    have hh := (sq_le_sq₀ (abs_nonneg a) (add_nonneg (abs_nonneg x) (abs_nonneg y))).mpr h
    nlinarith only [hh, sq_abs a, sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
  have hAddSquare (a d : ℝ) : (a + d) ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
    nlinarith only [sq_nonneg (a - d)]
  have hProduct (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (g : G) :
      (row z g.1 * col z g.2 - row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2) ^ 2 ≤
        2 * ((row z 0 - row (z0 : G → ℝ) 0) ^ 2 +
          (col z 0 - col (z0 : G → ℝ) 0) ^ 2) := by
    have hid : row z g.1 * col z g.2 - row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2 =
        (row z g.1 - row (z0 : G → ℝ) g.1) * col z g.2 +
          row (z0 : G → ℝ) g.1 * (col z g.2 - col (z0 : G → ℝ) g.2) := by ring
    have ha : |row z g.1 * col z g.2 -
        row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2| ≤
          |row z 0 - row (z0 : G → ℝ) 0| + |col z 0 - col (z0 : G → ℝ) 0| := by
      rw [hid]
      calc
        _ ≤ |(row z g.1 - row (z0 : G → ℝ) g.1) * col z g.2| +
            |row (z0 : G → ℝ) g.1 * (col z g.2 - col (z0 : G → ℝ) g.2)| := abs_add_le _ _
        _ = |row z g.1 - row (z0 : G → ℝ) g.1| * col z g.2 +
            row (z0 : G → ℝ) g.1 * |col z g.2 - col (z0 : G → ℝ) g.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hCol z hz g.2).1,
            abs_of_nonneg (hRow (z0 : G → ℝ) z0.property g.1).1]
        _ ≤ |row z g.1 - row (z0 : G → ℝ) g.1| * 1 +
            1 * |col z g.2 - col (z0 : G → ℝ) g.2| :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hCol z hz g.2).2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hRow (z0 : G → ℝ) z0.property g.1).2 (abs_nonneg _))
        _ = _ := by rw [hRowDiff z hz g.1, hColDiff z hz g.2, mul_one, one_mul]
    exact hSquareSum _ _ _ ha
  have hEach (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (g : G) :
      (z g - Phi (z0 : G → ℝ) g) ^ 2 ≤
        4 * ((row z 0 - row (z0 : G → ℝ) 0) ^ 2 +
          (col z 0 - col (z0 : G → ℝ) 0) ^ 2) + 2 * (D z - b * d0) ^ 2 := by
    let kappa : ℝ := if g.1 = g.2 then 1 else -1
    have hk : kappa ^ 2 = 1 := by dsimp [kappa]; split_ifs <;> norm_num
    have hid : z g - Phi (z0 : G → ℝ) g =
        (row z g.1 * col z g.2 - row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2) +
          kappa * (D z - b * d0) := by
      rw [hDecomp z hz g, hTarget g]
      dsimp [kappa]
      ring
    have hs : (kappa * (D z - b * d0)) ^ 2 = (D z - b * d0) ^ 2 := by
      rw [mul_pow, hk, one_mul]
    have hp := hProduct z hz g
    rw [hid]
    calc
      _ ≤ 2 * (row z g.1 * col z g.2 -
          row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2) ^ 2 +
          2 * (kappa * (D z - b * d0)) ^ 2 := hAddSquare _ _
      _ = 2 * (row z g.1 * col z g.2 -
          row (z0 : G → ℝ) g.1 * col (z0 : G → ℝ) g.2) ^ 2 +
          2 * (D z - b * d0) ^ 2 := by rw [hs]
      _ ≤ 2 * (2 * ((row z 0 - row (z0 : G → ℝ) 0) ^ 2 +
          (col z 0 - col (z0 : G → ℝ) 0) ^ 2)) + 2 * (D z - b * d0) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl
      _ = _ := by ring
  let Err : (G → ℝ) → ℝ := fun z => ∑ g : G, (z g - Phi (z0 : G → ℝ) g) ^ 2
  have hPoint (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) : Err z ≤
      16 * (row z 0 - row (z0 : G → ℝ) 0) ^ 2 +
        16 * (col z 0 - col (z0 : G → ℝ) 0) ^ 2 + 8 * (D z - b * d0) ^ 2 := by
    have hh := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) => hEach z hz g)
    have hc : Fintype.card G = 4 := by norm_num [G]
    simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hh
    dsimp only [Err]
    convert! hh using 1
    ring
  exact hPoint (z : G → ℝ) z.property

end Rhone.Diffusion
