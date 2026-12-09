/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFaces
public import Rhone.Diffusion.TwoLocus.AllelePolynomial

/-! # Stationary fixation at either zero-mutation locus -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Finset

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}

private theorem complementPower_generator_value (n : ℕ) (y b : ℝ) :
    let p : Polynomial ℝ := (1 - Polynomial.X) ^ (n + 2)
    p.derivative.eval y * b + p.derivative.derivative.eval y * (y * (1 - y)) =
      (n + 2 : ℝ) * (1 - y) ^ (n + 1) * ((n + 1 : ℝ) * y - b) := by
  let r : Polynomial ℝ := 1 - Polynomial.X
  have hr : r.derivative = -1 := by simp [r]
  have hfirst : (r ^ (n + 1 + 1)).derivative =
      -(Polynomial.C (n + 2 : ℝ) * r ^ (n + 1)) := by
    rw [Polynomial.derivative_pow_succ, hr, mul_neg_one]
    push_cast
    congr 3
    ring
  have hsecond : (-(Polynomial.C (n + 2 : ℝ) * r ^ (n + 1))).derivative =
      Polynomial.C (n + 2 : ℝ) * (Polynomial.C (n + 1 : ℝ) * r ^ n) := by
    rw [Polynomial.derivative_neg, Polynomial.derivative_C_mul, Polynomial.derivative_pow_succ,
      hr, mul_neg_one, mul_neg, neg_neg]
  change (r ^ (n + 1 + 1)).derivative.eval y * b +
    (r ^ (n + 1 + 1)).derivative.derivative.eval y * (y * (1 - y)) = _
  rw [hfirst, hsecond]
  simp only [r, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [pow_succ (1 - y) n]
  ring

private theorem stationary_allele_frequency_endpoint
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π)
    (q : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hunit : ∀ x : gameteSimplex KA KB, eval x.val q ∈ Icc (0 : ℝ) 1)
    (hdrift : ∀ x : gameteSimplex KA KB,
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) ≤ |σ| * eval x.val q)
    (hpoly : ∀ (x : gameteSimplex KA KB) (p : Polynomial ℝ),
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C q)) =
        p.derivative.eval (eval x.val q) *
          eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) +
        p.derivative.derivative.eval (eval x.val q) * (eval x.val q * (1 - eval x.val q))) :
    ∀ᵐ x ∂π, eval x.val q = 0 ∨ eval x.val q = 1 := by
  let : IsProbabilityMeasure π := hπ.1
  obtain ⟨n, hn⟩ := exists_nat_gt |σ|
  let p : Polynomial ℝ := (1 - Polynomial.X) ^ (n + 2)
  let F := twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C q)
  have hval (x : gameteSimplex KA KB) :
      eval x.val F =
        (n + 2 : ℝ) * (1 - eval x.val q) ^ (n + 1) *
          ((n + 1 : ℝ) * eval x.val q -
            eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q)) :=
    (hpoly x p).trans (complementPower_generator_value n _ _)
  have hco : |σ| < (n + 1 : ℝ) := by linarith
  have hlast (x : gameteSimplex KA KB) :
      0 ≤ (n + 1 : ℝ) * eval x.val q -
        eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) :=
    sub_nonneg.mpr ((hdrift x).trans (mul_le_mul_of_nonneg_right hco.le (hunit x).1))
  have hnonneg (x : gameteSimplex KA KB) : 0 ≤ eval x.val F := by
    rw [hval]
    exact mul_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hunit x).2) _)) (hlast x)
  have hint : Integrable (fun x : gameteSimplex KA KB => eval x.val F) π :=
    ((MvPolynomial.continuous_eval F).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero :
      ∀ᵐ x ∂π, eval x.val F = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint).1
      (hπ.2 (p.eval₂ C q))
  filter_upwards [hzero] with x hx
  by_contra! hbad
  have hpos : 0 < eval x.val q := lt_of_le_of_ne (hunit x).1 hbad.1.symm
  have hlt : eval x.val q < 1 := lt_of_le_of_ne (hunit x).2 hbad.2
  have hdiff : 0 < (n + 1 : ℝ) * eval x.val q -
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) :=
    sub_pos.mpr ((hdrift x).trans_lt (mul_lt_mul_of_pos_right hco hpos))
  have hstrict : 0 < eval x.val F := by
    rw [hval]
    exact mul_pos (mul_pos (by positivity) (pow_pos (sub_pos.mpr hlt) _)) hdiff
  exact (ne_of_gt hstrict) hx

private theorem exists_single_frequency_of_binary {I : Type*} [Fintype I] (v : I → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (hbinary : ∀ i, v i = 0 ∨ v i = 1)
    (hsum : ∑ i, v i = 1) : ∃ a, ∀ i, i ≠ a → v i = 0 := by
  classical
  have h : ∃ a, v a = 1 := by
    by_contra! h
    have hz (i : I) : v i = 0 := (hbinary i).resolve_right (h i)
    simp only [hz, sum_const_zero, zero_ne_one] at hsum
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun i hi => ?_⟩
  have hs := sum_erase_add (s := (univ : Finset I)) v (mem_univ a)
  rw [ha, hsum] at hs
  have hz : ∑ k ∈ (univ : Finset I).erase a, v k = 0 := by linarith only [hs]
  have hle := single_le_sum (s := (univ : Finset I).erase a) (f := v)
    (fun k _ => (hv k).1) (mem_erase.mpr ⟨hi, mem_univ i⟩)
  exact le_antisymm (hz ▸ hle) (hv i).1

theorem stationaryLaw_fixedAFace_ae_of_zero_mutation
    (hπ : IsStationaryLaw 0 θB ρ πA πB i₀ σ π) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ x ∂π, ∃ a : Fin KA, x ∈ twoLocusFixedAFace a := by
  have h (a : Fin KA) : ∀ᵐ x ∂π,
      eval x.val (margA (KB := KB) a) = 0 ∨ eval x.val (margA (KB := KB) a) = 1 := by
    apply stationary_allele_frequency_endpoint hπ (margA (KB := KB) a)
      (fun x => eval_margA_mem_unitInterval x a) _
      (fun x p => eval_twoLocusGenerator_margAPolynomial a x.val p)
    intro x
    have hbound := (eval_twoLocusGenerator_margA_zero_weight_bounds (fun _ => 0) hπB
      i₀ a σ rfl x (θA := 0) (θB := θB) (ρ := ρ)).2
    simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hbound
  filter_upwards [eventually_all.mpr h] with x hx
  let v (a : Fin KA) := eval x.val (margA (KB := KB) a)
  obtain ⟨a, ha⟩ := exists_single_frequency_of_binary v
    (fun i => eval_margA_mem_unitInterval x i) hx (sum_eval_margA x.property.2)
  refine ⟨a, fun i hi j => ?_⟩
  have hsum : ∑ k, x.val (i, k) = 0 := by simpa [v, margA] using ha i hi
  have hle : x.val (i, j) ≤ ∑ k, x.val (i, k) :=
    single_le_sum (f := fun k => x.val (i, k)) (fun k _ => x.property.1 _) (mem_univ j)
  exact le_antisymm (hsum ▸ hle) (x.property.1 _)

theorem stationaryLaw_fixedBFace_ae_of_zero_mutation
    (hπ : IsStationaryLaw θA 0 ρ πA πB i₀ σ π) (hπA : ∑ i, πA i = 1) :
    ∀ᵐ x ∂π, ∃ a : Fin KB, x ∈ twoLocusFixedBFace a := by
  have h (a : Fin KB) : ∀ᵐ x ∂π,
      eval x.val (margB (KA := KA) a) = 0 ∨ eval x.val (margB (KA := KA) a) = 1 := by
    apply stationary_allele_frequency_endpoint hπ (margB (KA := KA) a)
      (fun x => eval_margB_mem_unitInterval x a) _
      (fun x p => eval_twoLocusGenerator_margBPolynomial a x.val p)
    intro x
    have hbound := (eval_twoLocusGenerator_margB_zero_weight_bounds (fun _ => 0) hπA
      i₀ a σ rfl x (θA := θA) (θB := 0) (ρ := ρ)).2
    simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hbound
  filter_upwards [eventually_all.mpr h] with x hx
  let v (a : Fin KB) := eval x.val (margB (KA := KA) a)
  obtain ⟨a, ha⟩ := exists_single_frequency_of_binary v
    (fun i => eval_margB_mem_unitInterval x i) hx (sum_eval_margB x.property.2)
  refine ⟨a, fun i hi j => ?_⟩
  have hsum : ∑ k, x.val (k, i) = 0 := by simpa [v, margB] using ha i hi
  have hle : x.val (j, i) ≤ ∑ k, x.val (k, i) :=
    single_le_sum (f := fun k => x.val (k, i)) (fun k _ => x.property.1 _) (mem_univ j)
  exact le_antisymm (hsum ▸ hle) (x.property.1 _)

end Rhone.Coalescent
