/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.CDIKingmanSemigroup
public import Rhone.Coalescent.Lambda.DecreaseRates
public import Rhone.Coalescent.LambdaBlockChain
public import Rhone.Coalescent.Lambda.CDILambdaPotential
public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount
public import Rhone.Coalescent.Lambda.CDIKingmanInfinite

/-! # Truncated-potential bounds for Lambda coalescents -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped ENNReal NNReal ExchangeablePartition

theorem rateChain_tail_bound_of_generator_le {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (g u : S → ℝ) (hu : ∀ y, 0 ≤ u y)
    (hQu : ∀ y, ∑ z, R.Q y z * u z ≤ -g y)
    (hQg : ∀ y, ∑ z, R.Q y z * g z ≤ 0) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    t * (∑ y, R.semigroup t x y * g y) ≤ u x := by
  let F : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * u y
  let H : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * g y
  let D : ℝ → ℝ := fun s =>
    (∑ y, R.semigroup s x y * (∑ z, R.Q y z * u z)) + H s +
      s * ∑ y, R.semigroup s x y * (∑ z, R.Q y z * g z)
  have hd (f : S → ℝ) (s : ℝ) :
      HasDerivAt (fun s => ∑ y, R.semigroup s x y * f y)
        (∑ y, R.semigroup s x y * (∑ z, R.Q y z * f z)) s := by
    have h := HasDerivAt.fun_sum (u := univ)
      (fun y _ => (R.hasDerivAt_semigroup s x y).mul_const (f y))
    convert h using 1
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  have hD (s : ℝ) : HasDerivAt (fun s => F s + s * H s) (D s) s := by
    have h := (hd u s).add ((hasDerivAt_id s).mul (hd g s))
    convert h using 1
    · rfl
    · dsimp only [H, D, id_eq]
      ring
  have hD0 (s : ℝ) (hs : 0 ≤ s) : D s ≤ 0 := by
    have hfirst : (∑ y, R.semigroup s x y * (∑ z, R.Q y z * u z)) + H s ≤ 0 := by
      change (∑ y, R.semigroup s x y * (∑ z, R.Q y z * u z)) +
        (∑ y, R.semigroup s x y * g y) ≤ 0
      rw [← Finset.sum_add_distrib]
      exact sum_nonpos fun y _ => by
        rw [← mul_add]
        exact mul_nonpos_of_nonneg_of_nonpos (R.semigroup_nonneg hs x y)
          (by linarith [hQu y])
    have hsecond : s * ∑ y, R.semigroup s x y * (∑ z, R.Q y z * g z) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hs
      exact sum_nonpos fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos (R.semigroup_nonneg hs x y) (hQg y)
    exact add_nonpos hfirst hsecond
  have hanti : AntitoneOn (fun s => F s + s * H s) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hD s).continuousAt)).continuousOn
    · exact (show Differentiable ℝ (fun s => F s + s * H s) from
        fun s => (hD s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hD s).deriv]
      exact hD0 s (interior_subset hs)
  have hbound := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hzero : F 0 = u x := by simp [F, R.semigroup_zero, Matrix.one_apply]
  have hnonneg : 0 ≤ F t :=
    sum_nonneg fun y _ => mul_nonneg (R.semigroup_nonneg ht x y) (hu y)
  simp only [zero_mul, add_zero, hzero] at hbound
  change t * H t ≤ u x
  linarith

noncomputable def lambdaDescentTailTest (n m : ℕ) (b : Fin (n + 1)) : ℝ :=
  if 2 * m < (b : ℕ) then 1 else 0

noncomputable def lambdaDescentPotential (Λ : Measure ℝ) (n m : ℕ)
    (b : Fin (n + 1)) : ℝ :=
  2 * reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) m b

theorem lambdaDescentPotential_nonneg (Λ : Measure ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < decreaseRate (lambdaRate Λ) b)
    (n m : ℕ) (hm : 1 ≤ m) (b : Fin (n + 1)) :
    0 ≤ lambdaDescentPotential Λ n m b :=
  mul_nonneg (by norm_num) (reciprocalDescentPotential_nonneg _ hpos m b hm)

theorem lambdaDescentTailTest_generator_nonpos (Λ : Measure ℝ) (n m : ℕ)
    (b : Fin (n + 1)) :
    ∑ j, (lambdaBlockChain Λ n).Q b j * lambdaDescentTailTest n m j ≤ 0 := by
  rw [lambdaBlockChain_generator_eq_jumps]
  apply sum_nonpos
  intro j _
  by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ)
  · apply mul_nonpos_of_nonneg_of_nonpos (lambdaMergeRate_nonneg Λ b j)
    unfold lambdaDescentTailTest
    split_ifs <;> norm_num at *
    omega
  · rw [lambdaMergeRate, ite_eq_right hj, zero_mul]

theorem lambdaDescentPotential_generator_le (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : ∀ b, 2 ≤ b → 0 < decreaseRate (lambdaRate Λ) b)
    (n m : ℕ) (hm : 1 ≤ m) (b : Fin (n + 1)) :
    ∑ j, (lambdaBlockChain Λ n).Q b j * lambdaDescentPotential Λ n m j ≤
      -lambdaDescentTailTest n m b := by
  let γ := decreaseRate (lambdaRate Λ)
  have hmono : ∀ i j, 2 ≤ i → i ≤ j → γ i ≤ γ j :=
    fun i j hi hij => decreaseRate_mono Λ hΛ (by omega) hij
  have hVmono := reciprocalDescentPotential_mono γ hpos m hm
  by_cases hbig : 2 * m < (b : ℕ)
  · rw [lambdaDescentTailTest, ite_eq_left hbig]
    change (∑ j : Fin (n + 1), (lambdaBlockChain Λ n).Q b j *
      (2 * reciprocalDescentPotential γ m j)) ≤ -1
    rw [lambdaBlockChain_generator_eq_mergers Λ n b
      (fun j => 2 * reciprocalDescentPotential γ m j)]
    have hterm (k : ℕ) (hk : k ∈ Icc 2 (b : ℕ)) :
        ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k *
          (2 * reciprocalDescentPotential γ m ((b : ℕ) - k + 1) -
            2 * reciprocalDescentPotential γ m b) ≤
        -((((k : ℝ) - 1) * ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k) / γ b) := by
      obtain ⟨hk2, hkb⟩ := mem_Icc.mp hk
      have hdrop := reciprocalDescentPotential_twice_drop γ hpos hmono m b
        ((b : ℕ) - k + 1) hm (by omega) hbig
      have hcast : (((b : ℕ) - ((b : ℕ) - k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have heq : (b : ℕ) - ((b : ℕ) - k + 1) = k - 1 := by omega
        rw [heq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast] at hdrop
      have hw : 0 ≤ ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k :=
        mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
      have hmul := mul_le_mul_of_nonneg_left hdrop hw
      calc
        _ = -((((b : ℕ).choose k : ℝ) * lambdaRate Λ b k) *
            (2 * (reciprocalDescentPotential γ m b -
              reciprocalDescentPotential γ m ((b : ℕ) - k + 1)))) := by ring
        _ ≤ -((((b : ℕ).choose k : ℝ) * lambdaRate Λ b k) *
            (((k : ℝ) - 1) / γ b)) := neg_le_neg hmul
        _ = _ := by ring
    have hsum := sum_le_sum hterm
    have heq : (∑ k ∈ Icc 2 (b : ℕ),
        -((((k : ℝ) - 1) * ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k) / γ b)) = -1 := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      change -(γ b / γ b) = -1
      rw [div_self (hpos b (by omega)).ne']
    exact heq ▸ hsum
  · rw [lambdaDescentTailTest, ite_eq_right hbig, neg_zero,
      lambdaBlockChain_generator_eq_jumps]
    apply sum_nonpos
    intro j _
    by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ)
    · apply mul_nonpos_of_nonneg_of_nonpos (lambdaMergeRate_nonneg Λ b j)
      have hV := hVmono hj.2.le
      change 2 * reciprocalDescentPotential γ m j -
        2 * reciprocalDescentPotential γ m b ≤ 0
      linarith
    · rw [lambdaMergeRate, ite_eq_right hj, zero_mul]

theorem lambda_semigroup_tail_sum_le (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : ∀ b, 2 ≤ b → 0 < decreaseRate (lambdaRate Λ) b)
    (n m : ℕ) (hm : 1 ≤ m) (b : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    ∑ j, (lambdaBlockChain Λ n).semigroup t b j * lambdaDescentTailTest n m j ≤
      lambdaDescentPotential Λ n m b / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact rateChain_tail_bound_of_generator_le (lambdaBlockChain Λ n)
    (lambdaDescentTailTest n m) (lambdaDescentPotential Λ n m)
    (lambdaDescentPotential_nonneg Λ hpos n m hm)
    (lambdaDescentPotential_generator_le Λ hΛ hpos n m hm)
    (lambdaDescentTailTest_generator_nonpos Λ n m) b t ht.le

theorem lambda_semigroup_kernel_tail_le (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : ∀ b, 2 ≤ b → 0 < decreaseRate (lambdaRate Λ) b)
    (n m : ℕ) (hm : 1 ≤ m) (b : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    ((lambdaBlockChain Λ n).semigroupChain t ht.le).kernel b {j | 2 * m < (j : ℕ)} ≤
      ENNReal.ofReal (lambdaDescentPotential Λ n m b / t) := by
  have he : {j : Fin (n + 1) | 2 * m < (j : ℕ)} =
      ↑(univ.filter (fun j : Fin (n + 1) => 2 * m < (j : ℕ))) := by
    ext j
    simp
  rw [he, ← sum_measure_singleton]
  simp_rw [FinChain.kernel_apply_singleton]
  change (∑ j ∈ univ.filter (fun j : Fin (n + 1) => 2 * m < (j : ℕ)),
    ENNReal.ofReal ((lambdaBlockChain Λ n).semigroup t b j)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    (lambdaBlockChain Λ n).semigroup_nonneg ht.le b j)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : (∑ j ∈ univ.filter (fun j : Fin (n + 1) => 2 * m < (j : ℕ)),
      (lambdaBlockChain Λ n).semigroup t b j) =
      ∑ j, (lambdaBlockChain Λ n).semigroup t b j * lambdaDescentTailTest n m j := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    unfold lambdaDescentTailTest
    split_ifs <;> simp
  rw [hsum]
  exact lambda_semigroup_tail_sum_le Λ hΛ hpos n m hm b t ht

theorem lambda_semigroup_kernel_uniform_tightness (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (n : ℕ) (b : Fin (n + 1)),
      ((lambdaBlockChain Λ n).semigroupChain t ht.le).kernel b {j | 2 * m < (j : ℕ)} ≤
        ENNReal.ofReal ε := by
  have hpos := extendedReciprocalCriterion_pos (decreaseRate (lambdaRate Λ))
    (ne_of_lt hcriterion)
  obtain ⟨m, hm, hV⟩ := extendedReciprocalCriterion_uniform_small
    (decreaseRate (lambdaRate Λ)) (ne_of_lt hcriterion) (ε * t / 2) (by positivity)
  refine ⟨m, hm, fun n b =>
    (lambda_semigroup_kernel_tail_le Λ hΛ hpos n m hm b t ht).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ ht).mpr
  change 2 * reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) m b ≤ ε * t
  linarith [hV b]

theorem finite_quotient_ae_of_lambda_kernel_marginals
    (μ : Measure EInf) [IsFiniteMeasure μ] (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤)
    (t : ℝ) (ht : 0 < t)
    (hmarg : ∀ n : ℕ, μ.map (prefixBlockCount n) =
      (((lambdaBlockChain Λ n).semigroupChain t ht.le).kernel (Fin.last n)).map Fin.val) :
    ∀ᵐ R ∂μ, Finite (Quotient R) := by
  apply (finite_quotient_ae_iff_uniform_tightness μ).mpr
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδtop
  obtain ⟨m, _, hm⟩ := lambda_semigroup_kernel_uniform_tightness Λ hΛ hcriterion
    t δ.toReal ht hδpos
  refine ⟨2 * m, fun n => ?_⟩
  have h := congrArg (fun ν : Measure ℕ => ν {j | 2 * m < j}) (hmarg n)
  rw [Measure.map_apply (measurable_prefixBlockCount n) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete (f := Fin.val)) (MeasurableSet.of_discrete)] at h
  change μ {R | 2 * m < prefixBlockCount n R} =
    ((lambdaBlockChain Λ n).semigroupChain t ht.le).kernel (Fin.last n)
      {j | 2 * m < (j : ℕ)} at h
  rw [h]
  apply (hm n (Fin.last n)).trans
  rw [ENNReal.ofReal_toReal hδtop]
  exact min_le_left _ _

theorem infiniteLambdaEnvelope_finite_at_pos_of_reciprocal {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ,
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)) := by
  let X : (∀ i, LambdaObservationState i) → EInf :=
    fun y => rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t
  have hmX : Measurable X :=
    measurable_rationalRightEnvelope infiniteLambdaProcess
      (fun q => measurable_infiniteLambdaProcess _) t
  let : IsProbabilityMeasure (lambdaObservationLaw hΛ) := lambdaObservationLaw_probability hΛ
  have hfin : ∀ᵐ R ∂(lambdaObservationLaw hΛ).map X, Finite (Quotient R) := by
    apply finite_quotient_ae_of_lambda_kernel_marginals _ Λ hΛ hcriterion t
      (show (0 : ℝ) < t by exact_mod_cast ht)
    intro n
    rw [Measure.map_map (measurable_prefixBlockCount n) hmX]
    have h := infiniteLambdaEnvelopeObservation_blockCount hΛ t n
    convert h using 1
    congr 1
    funext y
    exact prefixBlockCount_eq_parts_card n (X y)
  exact (ae_map_iff hmX.aemeasurable measurableSet_finite_quotient).mp hfin

theorem infiniteLambdaEnvelope_comesDown_of_reciprocal {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ, ∀ t : ℝ≥0, 0 < t →
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)) := by
  have hfin : ∀ n : ℕ, ∀ᵐ y ∂lambdaObservationLaw hΛ,
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y)
        (1 / (n + 1 : ℝ≥0)))) := fun n =>
    infiniteLambdaEnvelope_finite_at_pos_of_reciprocal hΛ hcriterion _ (by positivity)
  have hall := ae_all_iff.mpr hfin
  filter_upwards [hall] with y hy t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t by exact_mod_cast ht)
  have hnt : (1 / (n + 1 : ℝ≥0)) ≤ t := by exact_mod_cast hn.le
  exact finite_quotient_of_rel_le
    (rationalRightEnvelope_mono (fun s => infiniteLambdaProcess s y) hnt) (hy n)

theorem infiniteLambdaEnvelope_correct_of_reciprocal {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤) :
    IsProbabilityMeasure (lambdaObservationLaw hΛ) ∧
      (∀ n : ℕ, (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (lambdaObservationLaw hΛ)
        (fun t y => finitePartitionOfSetoid (restrictInf n
          (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)))) ∧
      (∀ᵐ y ∂lambdaObservationLaw hΛ, ∀ t : ℝ≥0, 0 < t →
        Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) :=
  ⟨lambdaObservationLaw_probability hΛ, fun n => infiniteLambdaEnvelopeObservation_hasFDD hΛ n,
    infiniteLambdaEnvelope_comesDown_of_reciprocal hΛ hcriterion⟩

end Rhone.Coalescent
