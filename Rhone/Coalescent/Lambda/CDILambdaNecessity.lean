/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.CDINecessityZero
public import Rhone.Coalescent.Lambda.CDINecessityRatio
public import Rhone.Coalescent.Lambda.CDINecessityLargeJumps
public import Rhone.Coalescent.Lambda.CDILambdaSufficiency

/-! # Schweinsberg's stochastic coming-down criterion -/

@[expose] public section

open MeasureTheory Rhone.MarkovChain Finset Set
open scoped ENNReal NNReal
namespace Rhone.Coalescent
open ExchangeablePartition
open scoped ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem rateChain_expectation_lower_of_generator {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (F : S → ℝ) (a κ : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hQ : ∀ y, -a - κ * F y ≤ ∑ z, R.Q y z * F z)
    (x : S) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-κ * t) * F x - a * t ≤ ∑ y, R.semigroup t x y * F y := by
  let E : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * F y
  let D : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * (∑ z, R.Q y z * F z)
  have hd (s : ℝ) : HasDerivAt E (D s) s := by
    have h := HasDerivAt.fun_sum (u := univ)
      (fun y _ => (R.hasDerivAt_semigroup s x y).mul_const (F y))
    convert h using 1
    simp only [D, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  have hODE (s : ℝ) (hs : 0 ≤ s) : 0 ≤ D s + κ * E s + a := by
    have hh : 0 ≤ ∑ y, R.semigroup s x y * ((∑ z, R.Q y z * F z) + κ * F y + a) := by
      apply sum_nonneg
      intro y _
      exact mul_nonneg (R.semigroup_nonneg hs x y) (by linarith [hQ y])
    have he : (∑ y, R.semigroup s x y * ((∑ z, R.Q y z * F z) + κ * F y + a)) =
        D s + κ * E s + a := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, R.semigroup_row_sum, one_mul]
      dsimp only [D, E]
      congr 2
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    rwa [he] at hh
  have hG (s : ℝ) : HasDerivAt (fun s => Real.exp (κ * s) * (E s + a * s))
      (Real.exp (κ * s) * (κ * (E s + a * s) + D s + a)) s := by
    have he := Real.hasDerivAt_exp (κ * s)
    have h := (he.comp s ((hasDerivAt_id s).const_mul κ)).mul
      ((hd s).add ((hasDerivAt_id s).const_mul a))
    convert h using 1
    · rfl
    · dsimp only [id_eq, Function.comp_apply, Pi.add_apply]
      ring
  have hmono : MonotoneOn (fun s => Real.exp (κ * s) * (E s + a * s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hG s).continuousAt)).continuousOn
    · exact (show Differentiable ℝ (fun s => Real.exp (κ * s) * (E s + a * s)) from
        fun s => (hG s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hG s).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hs0 : 0 ≤ s := interior_subset hs
      have hnonneg := mul_nonneg (mul_nonneg hκ ha) hs0
      nlinarith [hODE s hs0]
  have hh := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hzero : E 0 = F x := by simp [E, R.semigroup_zero, Matrix.one_apply]
  simp only [mul_zero, Real.exp_zero, add_zero, one_mul, hzero] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-κ * t)).le
  have he : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc, he, one_mul] at hmul
  change Real.exp (-κ * t) * F x - a * t ≤ E t
  linarith

theorem rateChain_expectation_upper_of_tail (n : ℕ) (R : RateChain (Fin (n + 1)))
    (F : ℕ → ℝ) (hF : Monotone F) (hF0 : ∀ b, 0 ≤ F b)
    (B : ℕ) (x : Fin (n + 1)) (t : ℝ) (ht : 0 ≤ t) :
    (∑ y, R.semigroup t x y * F y) ≤ F B + F n *
      (∑ y, R.semigroup t x y * (if B < (y : ℕ) then 1 else 0)) := by
  have hp (y : Fin (n + 1)) : F y ≤ F B + F n * (if B < (y : ℕ) then 1 else 0) := by
    by_cases hy : B < (y : ℕ)
    · rw [ite_eq_left hy, mul_one]
      have hn : (y : ℕ) ≤ n := Nat.lt_succ_iff.mp y.isLt
      linarith [hF hn, hF0 B]
    · rw [ite_eq_right hy, mul_zero, add_zero]
      exact hF (not_lt.mp hy)
  calc
    _ ≤ ∑ y, R.semigroup t x y * (F B + F n * (if B < (y : ℕ) then 1 else 0)) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hp y) (R.semigroup_nonneg ht x y)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, R.semigroup_row_sum, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      ring

theorem rateChain_family_bdd_prefix_of_generator_and_tight
    (R : ∀ n : ℕ, RateChain (Fin (n + 1))) (F : ℕ → ℝ)
    (hF : Monotone F) (hF0 : ∀ b, 0 ≤ F b)
    (a κ : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hQ : ∀ (n : ℕ) (b : Fin (n + 1)), -a - κ * F b ≤ ∑ z, (R n).Q b z * F z)
    (t : ℝ) (ht : 0 ≤ t)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (R n).semigroup t (Fin.last n) y * (if B < (y : ℕ) then 1 else 0)) ≤ ε) :
    ∃ C : ℝ, ∀ n : ℕ, F n ≤ C := by
  let δ := Real.exp (-κ * t)
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨B, hB⟩ := htight (δ / 2) (by positivity)
  refine ⟨(F B + a * t) / (δ / 2), fun n => ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < δ / 2)).mpr
  have hlo := rateChain_expectation_lower_of_generator (R n) (fun j => F j) a κ ha hκ
    (hQ n) (Fin.last n) t ht
  have hhi := rateChain_expectation_upper_of_tail n (R n) F hF hF0 B (Fin.last n) t ht
  have hmul := mul_le_mul_of_nonneg_left (hB n) (hF0 n)
  simp only [Fin.val_last] at hlo
  change δ * F n - a * t ≤ _ at hlo
  nlinarith

theorem extendedReciprocalCriterion_of_bdd_prefix (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b)
    (hbound : ∃ C : ℝ, ∀ b, reciprocalDescentPotential γ 1 b ≤ C) :
    (∑' b : ℕ, (ENNReal.ofReal (γ (b + 2)))⁻¹) < ⊤ := by
  obtain ⟨C, hC⟩ := hbound
  have hs : Summable (fun b : ℕ => 1 / γ (b + 2)) := by
    apply summable_of_sum_range_le (c := C)
      (fun b => (one_div_pos.mpr (hpos (b + 2) (by omega))).le)
    intro n
    have h := hC (n + 1)
    simpa only [reciprocalDescentPotential_eq_sum_range, Nat.add_sub_cancel,
      Nat.add_assoc, Nat.reduceAdd] using h
  have hterm (b : ℕ) : (ENNReal.ofReal (γ (b + 2)))⁻¹ = ENNReal.ofReal (1 / γ (b + 2)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (hpos (b + 2) (by omega))]
  simpa only [hterm] using hs.tsum_ofReal_lt_top

theorem rateChain_kernel_tail_eq_ofReal (n : ℕ) (R : RateChain (Fin (n + 1)))
    (x : Fin (n + 1)) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (R.semigroupChain t ht).kernel x {j | B < (j : ℕ)} =
      ENNReal.ofReal (∑ j, R.semigroup t x j * (if B < (j : ℕ) then 1 else 0)) := by
  have he : {j : Fin (n + 1) | B < (j : ℕ)} =
      ↑(univ.filter (fun j : Fin (n + 1) => B < (j : ℕ))) := by ext j; simp
  rw [he, ← sum_measure_singleton]
  simp_rw [FinChain.kernel_apply_singleton]
  change (∑ j ∈ univ.filter (fun j : Fin (n + 1) => B < (j : ℕ)),
    ENNReal.ofReal (R.semigroup t x j)) = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => R.semigroup_nonneg ht x j)]
  congr 1
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem lambdaReciprocalPotential_generator_lower (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : ∀ b, 2 ≤ b → 0 < decreaseRate (lambdaRate Λ) b)
    (n : ℕ) (b : Fin (n + 1)) :
    -8 - (4 * Λ.real (Set.Icc 0 1)) *
      reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 b ≤
      ∑ j, (lambdaBlockChain Λ n).Q b j *
        reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 j := by
  classical
  let γ := decreaseRate (lambdaRate Λ)
  let F := reciprocalDescentPotential γ 1
  have hF0 := reciprocalDescentPotential_nonneg γ hpos 1
  have hM : 0 ≤ Λ.real (Set.Icc 0 1) := ENNReal.toReal_nonneg
  rw [lambdaBlockChain_generator_eq_mergers Λ n b F]
  by_cases hb3 : 3 ≤ (b : ℕ)
  · have hγb : 0 < γ b := hpos b (by omega)
    let q : ℕ → ℝ := fun k => ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k
    let D : ℕ → ℝ := fun k => q k * (F b - F ((b : ℕ) - k + 1))
    let S : Finset ℕ := (Finset.Icc 2 (b : ℕ)).filter (fun k => 2 * (k - 1) ≤ (b : ℕ))
    let L : Finset ℕ := (Finset.Icc 2 (b : ℕ)).filter (fun k => (b : ℕ) < 2 * (k - 1))
    have hsmall : ∑ k ∈ S, D k ≤ 8 := by
      have hterm (k : ℕ) (hk : k ∈ S) : D k ≤
          (8 / γ b) * (((k : ℝ) - 1) * q k) := by
        obtain ⟨hk, hhalf⟩ := mem_filter.mp hk
        obtain ⟨hk2, hkb⟩ := mem_Icc.mp hk
        have hc : 2 ≤ (b : ℕ) - k + 1 := by omega
        have hdrop := decreaseRate_small_drop_reciprocal_bound Λ hΛ hpos
          ((b : ℕ) - k + 1) b hc (by omega) (by omega)
        have hcast : (((b : ℕ) - ((b : ℕ) - k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [show (b : ℕ) - ((b : ℕ) - k + 1) = k - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hcast] at hdrop
        have hq : 0 ≤ q k := mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
        calc
          D k ≤ q k * (8 * ((k : ℝ) - 1) / γ b) :=
            mul_le_mul_of_nonneg_left hdrop hq
          _ = _ := by ring
      have hsum := Finset.sum_le_sum hterm
      have hgamma : γ b = ∑ k ∈ Icc 2 (b : ℕ), ((k : ℝ) - 1) * q k := by
        dsimp only [γ, decreaseRate, q]
        apply sum_congr rfl
        intro k _
        ring
      have hsub : (∑ k ∈ S, ((k : ℝ) - 1) * q k) ≤ γ b := by
        rw [hgamma]
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro k hk _
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
        exact mul_nonneg (by linarith)
          (mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _))
      calc
        _ ≤ (8 / γ b) * ∑ k ∈ S, ((k : ℝ) - 1) * q k := by
          rwa [Finset.mul_sum]
        _ ≤ (8 / γ b) * γ b :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 8 := by field_simp [hγb.ne']
    have hlarge : ∑ k ∈ L, D k ≤ 4 * Λ.real (Set.Icc 0 1) * F b :=
      largeMergerDrop_le_four_mass Λ hΛ b F (fun c => hF0 c (by omega))
    have hsplit : ∑ k ∈ Icc 2 (b : ℕ), D k =
        (∑ k ∈ S, D k) + ∑ k ∈ L, D k := by
      simpa only [S, L, not_le] using
        (Finset.sum_filter_add_sum_filter_not (Icc 2 (b : ℕ))
          (fun k => 2 * (k - 1) ≤ (b : ℕ)) D).symm
    have htotal : ∑ k ∈ Icc 2 (b : ℕ), D k ≤ 8 + 4 * Λ.real (Set.Icc 0 1) * F b := by
      rw [hsplit]
      linarith
    have hnegative : (∑ k ∈ Icc 2 (b : ℕ), ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k *
        (F ((b : ℕ) - k + 1) - F b)) = -(∑ k ∈ Icc 2 (b : ℕ), D k) := by
      rw [← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro k _
      dsimp only [D, q]
      ring
    rw [hnegative]
    change -8 - (4 * Λ.real (Set.Icc 0 1)) * F b ≤ _
    linarith
  · have hlow : (b : ℕ) = 0 ∨ (b : ℕ) = 1 ∨ (b : ℕ) = 2 := by omega
    have hbase : (-1 : ℝ) ≤ ∑ k ∈ Icc 2 (b : ℕ),
        ((b : ℕ).choose k : ℝ) * lambdaRate Λ b k * (F ((b : ℕ) - k + 1) - F b) := by
      rcases hlow with hb | hb | hb
      · rw [hb]
        norm_num
      · rw [hb]
        norm_num
      · rw [hb]
        have hg2 : γ 2 = lambdaRate Λ 2 2 := by norm_num [γ, decreaseRate]
        have hp2 : lambdaRate Λ 2 2 ≠ 0 := by rw [← hg2]; exact (hpos 2 le_rfl).ne'
        norm_num [F, reciprocalDescentPotential, hg2]
        field_simp [hp2]
        norm_num
    have hnonneg : 0 ≤ (4 * Λ.real (Set.Icc 0 1)) * F b :=
      mul_nonneg (by positivity) (hF0 b (by omega))
    exact (by linarith : -8 - (4 * Λ.real (Set.Icc 0 1)) * F b ≤ -1).trans hbase

theorem prefix_kernel_tight_of_finite_quotient
    (μ : Measure EInf) [IsFiniteMeasure μ]
    (R : ∀ n : ℕ, RateChain (Fin (n + 1))) (t : ℝ) (ht : 0 ≤ t)
    (hmarg : ∀ n : ℕ, μ.map (prefixBlockCount n) =
      (((R n).semigroupChain t ht).kernel (Fin.last n)).map Fin.val)
    (hfinite : ∀ᵐ R ∂μ, Finite (Quotient R)) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (R n).semigroup t (Fin.last n) y * (if B < (y : ℕ) then 1 else 0)) ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := (finite_quotient_ae_iff_uniform_tightness μ).mp hfinite
    (ENNReal.ofReal ε) (by positivity)
  refine ⟨B, fun n => ?_⟩
  have h := congrArg (fun ν : Measure ℕ => ν {j | B < j}) (hmarg n)
  rw [Measure.map_apply (measurable_prefixBlockCount n) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete (f := Fin.val)) (MeasurableSet.of_discrete)] at h
  change μ {R | B < prefixBlockCount n R} =
    ((R n).semigroupChain t ht).kernel (Fin.last n) {j | B < (j : ℕ)} at h
  have hbound := hB n
  rw [h, rateChain_kernel_tail_eq_ofReal] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hbound

theorem lambda_reciprocalCriterion_of_tight_tails (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ) (ht : 0 ≤ t)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (lambdaBlockChain Λ n).semigroup t (Fin.last n) y *
        (if B < (y : ℕ) then 1 else 0)) ≤ ε) :
    (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤ := by
  have hpos := lambda_decrease_pos_of_tight_tails Λ hΛ t htight
  apply extendedReciprocalCriterion_of_bdd_prefix _ hpos
  apply rateChain_family_bdd_prefix_of_generator_and_tight
    (fun n => lambdaBlockChain Λ n) (reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1)
    (reciprocalDescentPotential_mono _ hpos 1 (by omega))
    (fun b => reciprocalDescentPotential_nonneg _ hpos 1 b (by omega))
    8 (4 * Λ.real (Set.Icc 0 1)) (by norm_num)
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (fun n b => lambdaReciprocalPotential_generator_lower Λ hΛ hpos n b) t ht htight

theorem lambda_reciprocalCriterion_of_finite_quotient
    (μ : Measure EInf) [IsFiniteMeasure μ] (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ) (ht : 0 ≤ t)
    (hmarg : ∀ n : ℕ, μ.map (prefixBlockCount n) =
      (((lambdaBlockChain Λ n).semigroupChain t ht).kernel (Fin.last n)).map Fin.val)
    (hfinite : ∀ᵐ R ∂μ, Finite (Quotient R)) :
    (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤ :=
  lambda_reciprocalCriterion_of_tight_tails Λ hΛ t ht
    (prefix_kernel_tight_of_finite_quotient μ (fun n => lambdaBlockChain Λ n) t ht hmarg hfinite)

theorem infiniteLambdaEnvelope_reciprocal_of_finite_at_time {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0)
    (hfinite : ∀ᵐ y ∂lambdaObservationLaw hΛ,
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) :
    (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤ := by
  let X : (∀ i, LambdaObservationState i) → EInf :=
    fun y => rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t
  have hmX : Measurable X := measurable_rationalRightEnvelope infiniteLambdaProcess
    (fun q => measurable_infiniteLambdaProcess _) t
  let : IsProbabilityMeasure (lambdaObservationLaw hΛ) := lambdaObservationLaw_probability hΛ
  have hfμ : ∀ᵐ R ∂(lambdaObservationLaw hΛ).map X, Finite (Quotient R) :=
    (ae_map_iff hmX.aemeasurable measurableSet_finite_quotient).mpr hfinite
  apply lambda_reciprocalCriterion_of_finite_quotient _ Λ hΛ t t.coe_nonneg _ hfμ
  intro n
  rw [Measure.map_map (measurable_prefixBlockCount n) hmX]
  have h := infiniteLambdaEnvelopeObservation_blockCount hΛ t n
  convert h using 1
  congr 1
  funext y
  exact prefixBlockCount_eq_parts_card n (X y)

/-- Source: berestycki2009, Thm 3.7, p. 77. -/
theorem infiniteLambdaEnvelope_comesDown_iff_reciprocal {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    (∀ᵐ y ∂lambdaObservationLaw hΛ, ∀ t : ℝ≥0, 0 < t →
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) ↔
      (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤ := by
  constructor
  · intro h
    apply infiniteLambdaEnvelope_reciprocal_of_finite_at_time hΛ 1
    filter_upwards [h] with y hy
    exact hy 1 (by norm_num)
  · exact infiniteLambdaEnvelope_comesDown_of_reciprocal hΛ

/-- Source: berestycki2009, Thm 3.7, p. 77. -/
theorem infiniteLambdaEnvelope_correct_criterion {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    IsProbabilityMeasure (lambdaObservationLaw hΛ) ∧
      (∀ n : ℕ, (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (lambdaObservationLaw hΛ)
        (fun t y => finitePartitionOfSetoid (restrictInf n
          (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)))) ∧
      ((∀ᵐ y ∂lambdaObservationLaw hΛ, ∀ t : ℝ≥0, 0 < t →
        Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) ↔
        (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤) :=
  ⟨lambdaObservationLaw_probability hΛ, fun n => infiniteLambdaEnvelopeObservation_hasFDD hΛ n,
    infiniteLambdaEnvelope_comesDown_iff_reciprocal hΛ⟩

end Rhone.Coalescent
