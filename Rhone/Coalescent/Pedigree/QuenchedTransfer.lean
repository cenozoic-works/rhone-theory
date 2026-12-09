/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaVariance

/-! # From annealed convergence to quenched convergence in probability -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem tendsto_mendelQuenchedPartitionProbability_deviation_of_mean
    (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (I n)] [∀ n, DiscreteMeasurableSpace (I n)]
    (hPop : Tendsto (fun n => (Fintype.card (I n) : ℝ)) atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (I n)) (hx : ∀ n, Function.Injective (x n))
    (T : ℕ → ℕ) (S : ℝ)
    (hT : ∀ n, (T n : ℝ) ≤ S * (Fintype.card (I n) : ℝ))
    (E : (n : ℕ) → Set (Fin (T n) → Setoid A)) (L : ℝ)
    (hMean : Tendsto (fun n =>
      ∫ G, mendelQuenchedPartitionProbability (x n) (T n) (E n) G ∂mendelPedigreeLaw (I n))
      atTop (𝓝 L)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (mendelPedigreeLaw (I n)).real {G |
      ε ≤ |mendelQuenchedPartitionProbability (x n) (T n) (E n) G - L|}) atTop (𝓝 0) := by
  let k : ℝ := Fintype.card A
  let C : ℝ := 2 * k ^ 2 * (2 * k + S * k ^ 2) / (ε / 2) ^ 2
  have hInv : Tendsto (fun n => 1 / (Fintype.card (I n) : ℝ)) atTop (𝓝 0) := by
    have hi := hPop.inv_tendsto_atTop
    exact hi.congr fun n => by simp [one_div]
  have hUpper : Tendsto (fun n => C * (1 / (Fintype.card (I n) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [(Metric.tendsto_nhds.mp hMean) (ε / 2) (half_pos hε)] with n hNear
  let μ := mendelPedigreeLaw (I n)
  let p := mendelQuenchedPartitionProbability (x n) (T n) (E n)
  let m := ∫ G, p G ∂μ
  let M : ℝ := Fintype.card (I n)
  have hM : 0 < M := by dsimp [M]; positivity
  have hNear' : |m - L| < ε / 2 := by simpa only [Real.dist_eq] using hNear
  have hSub : {G | ε ≤ |p G - L|} ⊆ {G | ε / 2 ≤ |p G - m|} := by
    intro G hG
    have hg : ε ≤ |p G - L| := hG
    have hTriangle := abs_sub_le (p G) m L
    change ε / 2 ≤ |p G - m|
    linarith
  have hRatio : (T n : ℝ) * k ^ 2 / M ≤ S * k ^ 2 := by
    apply (div_le_iff₀ hM).2
    calc
      _ ≤ (S * M) * k ^ 2 := mul_le_mul_of_nonneg_right (hT n) (sq_nonneg _)
      _ = _ := by ring
  change μ.real {G | ε ≤ |p G - L|} ≤ C * (1 / M)
  calc
    _ ≤ μ.real {G | ε / 2 ≤ |p G - m|} := measureReal_mono hSub
    _ ≤ (2 * k ^ 2 / M) * (2 * k + (T n : ℝ) * k ^ 2 / M) / (ε / 2) ^ 2 := by
      have h := mendelQuenchedPartitionProbability_deviation_le (x n) (T n) (E n)
        (ε / 2) (half_pos hε)
      simpa only [mendelCrossSlotCount_self (x n) (hx n), k, M] using h
    _ ≤ (2 * k ^ 2 / M) * (2 * k + S * k ^ 2) / (ε / 2) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hRatio) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold C; ring

end Rhone.Coalescent.PedigreeConditioning
