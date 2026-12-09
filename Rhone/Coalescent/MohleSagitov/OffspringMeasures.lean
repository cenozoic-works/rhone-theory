/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.MomentUniqueness
public import Rhone.Coalescent.MohleSagitov.Profiles
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Exact factorial-weighted offspring measures on the finite simplex -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset
open scoped NNReal ENNReal

variable {N r : ℕ} {Ω : Type*} [Fintype Ω]

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (16), p. 4.
-/
noncomputable def offspringSimplexPoint (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) (ω : Ω) : FiniteCoalescentSimplex r := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun i => ⟨(M.ν ω (Fin.castLE hr i) : ℝ) / N, div_nonneg (by positivity) hNr.le,
    (div_le_one hNr).mpr (Nat.cast_le.mpr ((single_le_sum (f := M.ν ω) (fun _ _ => Nat.zero_le _)
      (mem_univ _)).trans_eq (M.sum_ν ω)))⟩, ?_⟩
  change (∑ i : Fin r, (M.ν ω (Fin.castLE hr i) : ℝ) / N) ≤ 1
  rw [← Finset.sum_div]
  apply (div_le_one hNr).mpr
  have hsum : ∑ i : Fin r, M.ν ω (Fin.castLE hr i) ≤ N := by
    calc
      _ ≤ ∑ i : Fin N, M.ν ω i := by
        rw [← Finset.sum_image (fun i _ j _ h => Fin.castLE_injective hr h)]
        exact Finset.sum_le_sum_of_subset (subset_univ _)
      _ = N := M.sum_ν ω
  exact_mod_cast hsum

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
noncomputable def offspringFactorialWeight (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (c : ℝ) (ω : Ω) : ℝ :=
  M.w ω * (∏ i : Fin r, ((M.ν ω (Fin.castLE hr i)).descFactorial 2 : ℝ)) /
    (c * (N : ℝ) ^ r)

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringFactorialWeight_nonneg (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) {c : ℝ} (hc : 0 ≤ c) (ω : Ω) :
    0 ≤ offspringFactorialWeight M hr c ω := by
  unfold offspringFactorialWeight
  exact div_nonneg (mul_nonneg (M.w_nonneg ω) (Finset.prod_nonneg fun _ _ => by positivity))
    (mul_nonneg hc (pow_nonneg (Nat.cast_nonneg N) r))

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
noncomputable def offspringSimplexMeasure (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) (c : ℝ) : Measure (FiniteCoalescentSimplex r) :=
  ∑ ω, (offspringFactorialWeight M hr c ω).toNNReal •
    Measure.dirac (offspringSimplexPoint M hr hN ω)

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
instance offspringSimplexMeasure_isFinite (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) (c : ℝ) :
    IsFiniteMeasure (offspringSimplexMeasure M hr hN c) := by
  unfold offspringSimplexMeasure
  infer_instance

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem integral_offspringSimplexMeasure (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c)
    (f : FiniteCoalescentSimplex r → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂offspringSimplexMeasure M hr hN c =
      ∑ ω, offspringFactorialWeight M hr c ω * f (offspringSimplexPoint M hr hN ω) := by
  classical
  unfold offspringSimplexMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro ω _
    rw [integral_smul_nnreal_measure, integral_dirac' f _ hf.stronglyMeasurable]
    change ((offspringFactorialWeight M hr c ω).toNNReal : ℝ) * _ = _
    rw [Real.coe_toNNReal _ (offspringFactorialWeight_nonneg M hr hc ω)]
  · intro ω _
    exact (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringSimplexMeasure_real_mass (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    (offspringSimplexMeasure M hr hN c).real Set.univ =
      M.canonicalFactorialMoment (fun _ : Fin r => 2) / (c * (N : ℝ) ^ r) := by
  have h := integral_offspringSimplexMeasure M hr hN hc (fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, Rhone.MarkovChain.CanningsModel.canonicalFactorialMoment, dite_eq_left hr]
  simp only [offspringFactorialWeight, ← Finset.sum_div]

end Rhone.Coalescent.MohleSagitov
