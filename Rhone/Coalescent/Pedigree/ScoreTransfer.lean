/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaScore

/-! # Concentration and limit transfer for bounded partition scores -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Filter Topology

theorem tendsto_measureReal_abs_sub_ge_zero_of_variance
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (μ : (m : ℕ) → Measure (Ω m))
    [∀ m, IsProbabilityMeasure (μ m)]
    (f : (m : ℕ) → Ω m → ℝ) (hf : ∀ m, MemLp (f m) 2 (μ m))
    (hVar : Tendsto (fun m => variance (f m) (μ m)) atTop (𝓝 0))
    (L : ℝ) (hMean : Tendsto (fun m => ∫ z, f m z ∂μ m) atTop (𝓝 L))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => (μ m).real {z | ε ≤ |f m z - L|}) atTop (𝓝 0) := by
  have hU : Tendsto (fun m => variance (f m) (μ m) / (ε / 2) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hVar.div_const ((ε / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [(Metric.tendsto_nhds.mp hMean) (ε / 2) (half_pos hε)] with m hm
  let b := ∫ z, f m z ∂μ m
  have hnear : |b - L| < ε / 2 := by simpa only [Real.dist_eq] using hm
  have hSub : {z | ε ≤ |f m z - L|} ⊆ {z | ε / 2 ≤ |f m z - b|} := by
    intro z hz
    have hh : ε ≤ |f m z - L| := hz
    have hTri := abs_sub_le (f m z) b L
    change ε / 2 ≤ |f m z - b|
    linarith
  exact (measureReal_mono hSub).trans (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq (hf m) (half_pos hε)))

variable {A : Type*} [Finite A]

theorem tendsto_variance_mendelQuenchedPrefixScore_zero
    (I : ℕ → Type*) [∀ m, Fintype (I m)] [∀ m, Nonempty (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, MeasurableSpace (I m)] [∀ m, DiscreteMeasurableSpace (I m)]
    (hPop : Tendsto (fun m => (Fintype.card (I m) : ℝ)) atTop atTop)
    (x : (m : ℕ) → A → GeneSlot (I m)) (hx : ∀ m, Function.Injective (x m))
    (N : ℕ → ℕ) (S : ℝ) (hN : ∀ m, (N m : ℝ) ≤ S * (Fintype.card (I m) : ℝ))
    (g : (m : ℕ) → (Fin (N m) → Setoid A) → ℝ) (hg : ∀ m z, g m z ∈ Set.Icc 0 1) :
    Tendsto (fun m => variance (mendelQuenchedPrefixScore (x m) (g m)) (mendelPedigreeLaw (I m)))
      atTop (𝓝 0) := by
  let _ := Fintype.ofFinite A
  let k : ℝ := Fintype.card A
  let C : ℝ := 2 * k ^ 2 * (2 * k + S * k ^ 2)
  have hInv : Tendsto (fun m => 1 / (Fintype.card (I m) : ℝ)) atTop (𝓝 0) :=
    hPop.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hUpper : Tendsto (fun m => C * (1 / (Fintype.card (I m) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => variance_nonneg _ _) (Eventually.of_forall fun m => ?_)
  let M : ℝ := Fintype.card (I m)
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : (N m : ℝ) * k ^ 2 / M ≤ S * k ^ 2 := by
    apply (div_le_iff₀ hM).2
    calc
      _ ≤ (S * M) * k ^ 2 := mul_le_mul_of_nonneg_right (hN m) (sq_nonneg _)
      _ = _ := by ring
  change variance (mendelQuenchedPrefixScore (x m) (g m)) (mendelPedigreeLaw (I m))
    ≤ C * (1 / M)
  calc
    _ ≤ (2 * k ^ 2 / M) * (2 * k + (N m : ℝ) * k ^ 2 / M) := by
      have h := variance_mendelQuenchedPrefixScore_le (x m) (g m) (hg m)
      simpa only [mendelCrossSlotCount_self (x m) (hx m), k, M] using h
    _ ≤ (2 * k ^ 2 / M) * (2 * k + S * k ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) (by positivity)
    _ = _ := by unfold C; ring

end Rhone.Coalescent.PedigreeConditioning
