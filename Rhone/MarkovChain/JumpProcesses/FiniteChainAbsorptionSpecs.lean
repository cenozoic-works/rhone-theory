/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.CoreBridge
public import Rhone.MarkovChain.HittingTime
public import Rhone.MarkovChain.ClosedHitting
public import Rhone.MarkovChain.AbsorptionProb
public import Rhone.MarkovChain.Shift
public import Rhone.MarkovChain.PathProduct
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.MarkovChain.CanningsReachability
public import Rhone.MarkovChain.CanningsCountChain
public import Rhone.MarkovChain.NeutralFixationReachable

/-!
# Fixation, absorption time and conditional time for finite absorbing chains

Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263; durrett2008, sec. 7.6, Thms 7.10–7.13, pp.
273–276; durrett2008, sec. 7.9, eq. 7.54, p. 288. -/

@[expose] public section

namespace Rhone.MarkovChain

open Rhone.MarkovChain.FinChain Finset MeasureTheory
open scoped ENNReal

section SecondMomentDefs

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def absorbSecondMoment (C : FinChain S) (A : Finset S) (x : S) : ℝ :=
  ∑' n : ℕ, (2 * (n : ℝ) + 1) * C.survival A n x

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
def IsSecondMomentSolution (C : FinChain S) (A : Finset S) (u₁ u₂ : S → ℝ) : Prop :=
  (∀ a ∈ A, u₂ a = 0) ∧ ∀ x, x ∉ A → C.expect u₂ x - u₂ x = 1 - 2 * u₁ x

end SecondMomentDefs

section CondProof

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {C : FinChain S} {A : Finset S}

omit [Fintype S] [DecidableEq S] in
theorem measurableSet_enter_finset (F : Finset S) : MeasurableSet {ω : ℕ → S | ∃ n, ω n ∈ F} := by
  have : {ω : ℕ → S | ∃ n, ω n ∈ F} = ⋃ n, (fun ω : ℕ → S => ω n) ⁻¹' (F : Set S) := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun n => measurable_pi_apply n MeasurableSet.of_discrete

omit [Fintype S] [DecidableEq S] in
theorem measurableSet_eval_notMem {A : Finset S} (n : ℕ) : MeasurableSet {ω : ℕ → S | ω n ∉ A} := by
  have : {ω : ℕ → S | ω n ∉ A} = (fun ω : ℕ → S => ω n) ⁻¹' ((A : Set S)ᶜ) := by
    ext ω; simp
  rw [this]
  exact measurable_pi_apply n MeasurableSet.of_discrete

theorem pathLaw_real_zero_notMem_inter_enter {F : Finset S} (hFc : C.IsClosedSet F) (y : S) :
    (C.pathLaw y).real ({ω' | ω' 0 ∉ A} ∩ {ω' | ∃ k, ω' k ∈ F}) =
      if y ∈ A then 0 else C.enterProb F y := by
  by_cases hy : y ∈ A
  · simp only [hy, ↓reduceIte]
    have : ({ω' | ω' 0 ∉ A} ∩ {ω' | ∃ k, ω' k ∈ F} : Set (ℕ → S)) =ᵐ[C.pathLaw y]
        (∅ : Set (ℕ → S)) := by
      filter_upwards [ae_eval_zero (C := C) y] with ω h0
      apply propext
      simp [h0, hy]
    rw [measureReal_congr this]
    simp
  · simp only [hy, ↓reduceIte]
    have : ({ω' | ω' 0 ∉ A} ∩ {ω' | ∃ k, ω' k ∈ F} : Set (ℕ → S)) =ᵐ[C.pathLaw y]
        {ω' | ∃ k, ω' k ∈ F} := by
      filter_upwards [ae_eval_zero (C := C) y] with ω h0
      apply propext
      simp [h0, hy]
    rw [measureReal_congr this]
    exact hFc.pathLaw_enter_eq_enterProb y

theorem pathLaw_real_notMem_inter_enter (hA : C.IsAbsorbingSet A) {F : Finset S} (hFA : F ⊆ A)
    (hFc : C.IsClosedSet F) (x : S) (n : ℕ) :
    (C.pathLaw x).real ({ω | ω n ∉ A} ∩ {ω | ∃ k, ω k ∈ F}) =
      ∑ y ∈ Aᶜ, C.stepN n x y * C.enterProb F y := by
  have hB : MeasurableSet ({ω' : ℕ → S | ω' 0 ∉ A} ∩ {ω' | ∃ k, ω' k ∈ F}) :=
    (measurableSet_eval_notMem 0).inter (measurableSet_enter_finset F)
  have hae : ({ω | ω n ∉ A} ∩ {ω | ∃ k, ω k ∈ F} : Set (ℕ → S)) =ᵐ[C.pathLaw x]
      {ω | (fun k => ω (n + k)) ∈ ({ω' : ℕ → S | ω' 0 ∉ A} ∩ {ω' | ∃ k, ω' k ∈ F})} := by
    filter_upwards [ae_stays_mem hA x] with ω hs
    have hmono : ∀ m, m ≤ n → ω m ∈ A → ω n ∈ A := by
      intro m hm hmA
      induction n, hm using Nat.le_induction with
      | base => exact hmA
      | succ k _ ih => exact hs k (ih)
    apply propext
    constructor
    · rintro ⟨hn, m, hm⟩
      refine ⟨by simpa using hn, ?_⟩
      have hmn : n ≤ m := by
        by_contra hlt
        exact hn (hmono m (by omega) (hFA hm))
      exact ⟨m - n, by change ω (n + (m - n)) ∈ F; rw [Nat.add_sub_cancel' hmn]; exact hm⟩
    · rintro ⟨h0, k, hk⟩
      exact ⟨by simpa using h0, n + k, hk⟩
  rw [measureReal_congr hae, C.pathLaw_real_shift x n hB]
  simp_rw [pathLaw_real_zero_notMem_inter_enter hFc]
  rw [← Finset.sum_add_sum_compl A]
  have : ∑ y ∈ A, C.stepN n x y * (if y ∈ A then (0 : ℝ) else C.enterProb F y) = 0 :=
    Finset.sum_eq_zero fun y hy => by simp [hy]
  rw [this, zero_add]
  exact Finset.sum_congr rfl fun y hy => by simp only [Finset.mem_compl.1 hy, ↓reduceIte]

theorem lintegral_hitTime_enter (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) {F : Finset S}
    (hFA : F ⊆ A) (hFc : C.IsClosedSet F) (x : S) :
    ∫⁻ ω in {ω | ∃ k, ω k ∈ F}, (hitTime A ω : ℝ≥0∞) ∂C.pathLaw x =
      ENNReal.ofReal (C.potential A (C.enterProb F) x) := by
  have hE := measurableSet_enter_finset F
  have hae : (fun ω : ℕ → S => (hitTime A ω : ℝ≥0∞)) =ᵐ[(C.pathLaw x).restrict {ω | ∃ k, ω k ∈ F}]
      fun ω => ∑' n, Set.indicator {ω : ℕ → S | ω n ∉ A} (fun _ => (1 : ℝ≥0∞)) ω := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_stays_mem hA x] with ω hω
    rw [← pathCost_one_eq_hitTime hω]
    unfold pathCost
    refine tsum_congr fun n => ?_
    by_cases h : ω n ∈ A <;> simp [h]
  rw [lintegral_congr_ae hae, lintegral_tsum]
  · have hterm : ∀ n, ∫⁻ ω in {ω | ∃ k, ω k ∈ F},
        Set.indicator {ω : ℕ → S | ω n ∉ A} (fun _ => (1 : ℝ≥0∞)) ω ∂C.pathLaw x =
        ENNReal.ofReal (∑ y ∈ Aᶜ, C.stepN n x y * C.enterProb F y) := by
      intro n
      have hm : MeasurableSet {ω : ℕ → S | ω n ∉ A} := measurableSet_eval_notMem n
      rw [lintegral_indicator hm, setLIntegral_const, one_mul, Measure.restrict_apply hm,
        ← ENNReal.ofReal_toReal (measure_ne_top (C.pathLaw x) _), ← measureReal_def,
        pathLaw_real_notMem_inter_enter hA hFA hFc x n]
    simp only [hterm]
    rw [potential, ENNReal.ofReal_tsum_of_nonneg
      (fun n => Finset.sum_nonneg fun y _ =>
        mul_nonneg (C.stepN_nonneg n x y) (by
          have := C.enterProb_nonneg F y; exact this))
      (hA.isClosedSet.summable_potential hR _ x)]
  · intro n
    exact (Measurable.indicator measurable_const (measurableSet_eval_notMem n)).aemeasurable

end CondProof

section VarProof

open Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S] {C : FinChain S} {A : Finset S}

theorem summable_weighted_survival (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) (x : S) :
    Summable fun n : ℕ => (2 * (n : ℝ) + 1) * C.survival A n x := by
  obtain ⟨m, hm, c, hc0, hc1, hc⟩ := exists_uniform_survival_bound hA hR
  have hsq : Summable fun q : ℕ => ((q : ℝ) + 1) * c ^ q := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := c)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
    have h2 := summable_geometric_of_lt_one hc0 hc1
    have := h1.add h2
    refine this.congr fun q => ?_
    simp only [pow_one]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hblock : ∀ Q : ℕ, ∑ i ∈ range (m * Q), (2 * (i : ℝ) + 1) * C.survival A i x ≤
      ∑ q ∈ range Q, 2 * (m : ℝ) ^ 2 * (((q : ℝ) + 1) * c ^ q) := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ]
      refine add_le_add ih ?_
      calc ∑ r ∈ range m, (2 * ((m * Q + r : ℕ) : ℝ) + 1) * C.survival A (m * Q + r) x
          ≤ ∑ r ∈ range m, 2 * (m : ℝ) * ((Q : ℝ) + 1) * c ^ Q := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' : (r : ℝ) + 1 ≤ m := by
              have := Finset.mem_range.1 hr
              exact_mod_cast this
            have h1 : (2 * ((m * Q + r : ℕ) : ℝ) + 1) ≤ 2 * (m : ℝ) * ((Q : ℝ) + 1) := by
              push_cast; nlinarith
            exact mul_le_mul h1 (survival_le_pow hA hc0 hc Q r x) (C.survival_nonneg A _ x)
              (by positivity)
        _ = 2 * (m : ℝ) ^ 2 * (((Q : ℝ) + 1) * c ^ Q) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  refine summable_of_sum_range_le (c := ∑' q : ℕ, 2 * (m : ℝ) ^ 2 * (((q : ℝ) + 1) * c ^ q))
    (fun n => mul_nonneg (by positivity) (C.survival_nonneg A n x)) fun n => ?_
  calc ∑ i ∈ range n, (2 * (i : ℝ) + 1) * C.survival A i x
      ≤ ∑ i ∈ range (m * n), (2 * (i : ℝ) + 1) * C.survival A i x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_left n hm))
          fun i _ _ => mul_nonneg (by positivity) (C.survival_nonneg A i x)
    _ ≤ ∑ q ∈ range n, 2 * (m : ℝ) ^ 2 * (((q : ℝ) + 1) * c ^ q) := hblock n
    _ ≤ _ := Summable.sum_le_tsum _ (fun q _ => by positivity) (hsq.mul_left _)

theorem survival_succ_eq (hA : C.IsAbsorbingSet A) (n : ℕ) (x : S) :
    C.survival A (n + 1) x = ∑ y, C.P x y * C.survival A n y := by
  have h := hA.isClosedSet.survival_add 1 n x
  rw [add_comm, h]
  simp only [stepN_one]
  rw [← Finset.sum_add_sum_compl A]
  have : ∑ y ∈ A, C.P x y * C.survival A n y = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [survival_of_mem hA hy, mul_zero]
  rw [this, zero_add]

theorem secondMoment_step (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) {x : S} (hx : x ∉ A) :
    absorbSecondMoment C A x =
      1 + ∑ y, C.P x y * (absorbSecondMoment C A y + 2 * C.absorbTime A y) := by
  have hs := fun y => summable_weighted_survival hA hR y
  have hs1 := fun y => hA.isClosedSet.summable_survival hR y
  have h0 : C.survival A 0 x = 1 := by
    simp [survival, stepN_zero, Matrix.one_apply, hx]
  have hterm : ∀ n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * C.survival A (n + 1) x =
      ∑ y, C.P x y * ((2 * (n : ℝ) + 1) * C.survival A n y + 2 * C.survival A n y) := by
    intro n
    rw [survival_succ_eq hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  have hsumy : ∀ y, Summable fun n : ℕ =>
      (2 * (n : ℝ) + 1) * C.survival A n y + 2 * C.survival A n y := fun y =>
    (hs y).add ((hs1 y).mul_left 2)
  unfold absorbSecondMoment
  rw [(hs x).tsum_eq_zero_add]
  simp only [h0, Nat.cast_zero, mul_zero, zero_add, mul_one]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun y _ => (hsumy y).mul_left (C.P x y))]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_mul_left, (hs y).tsum_add ((hs1 y).mul_left 2), tsum_mul_left]
  rfl

theorem secondMoment_solution (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) :
    IsSecondMomentSolution C A (C.absorbTime A) (absorbSecondMoment C A) := by
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · unfold absorbSecondMoment
    simp [survival_of_mem hA ha]
  · rw [FinChain.expect_apply, secondMoment_step hA hR hx]
    have h1 := hA.isClosedSet.absorbTime_step hR hx
    have : ∑ y, C.P x y * (absorbSecondMoment C A y + 2 * C.absorbTime A y) =
        ∑ y, C.P x y * absorbSecondMoment C A y +
          2 * ∑ y, C.P x y * C.absorbTime A y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this]
    linarith

theorem secondMoment_unique (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) {u : S → ℝ}
    (hu : IsSecondMomentSolution C A (C.absorbTime A) u) : u = absorbSecondMoment C A := by
  have key : ∀ {v : S → ℝ}, IsSecondMomentSolution C A (C.absorbTime A) v →
      v = C.potential A (fun y => 2 * C.absorbTime A y - 1) := by
    intro v hv
    refine hA.isClosedSet.eq_potential_of_step hR hv.1 fun x hx => ?_
    have := hv.2 x hx
    rw [FinChain.expect_apply] at this
    linarith
  rw [key hu, key (secondMoment_solution hA hR)]

end VarProof

section VarLintegral

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {C : FinChain S} {A : Finset S}

theorem sum_range_two_mul_add_one (k : ℕ) : ∑ n ∈ range k, (2 * (n : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem lintegral_hitTime_sq (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) (x : S) :
    ∫⁻ ω, (hitTime A ω : ℝ≥0∞) ^ 2 ∂C.pathLaw x =
      ENNReal.ofReal (absorbSecondMoment C A x) := by
  have hae : (fun ω : ℕ → S => (hitTime A ω : ℝ≥0∞) ^ 2) =ᵐ[C.pathLaw x]
      fun ω => ∑' n, Set.indicator {ω : ℕ → S | ω n ∉ A}
        (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 1)) ω := by
    filter_upwards [ae_stays_mem hA x, ae_hitTime_ne_top hA hR x] with ω hs hne
    have h : ∃ n, ω n ∈ A := by
      by_contra hc
      exact hne (hitTime_eq_top_iff.2 (by simpa using hc))
    obtain ⟨k, hk, hspec, hlt⟩ := hitTime_eq_natCast h
    have hge : ∀ n, k ≤ n → ω n ∈ A := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hspec
      | succ m _ ih => exact hs m ih
    have hterm : ∀ n, Set.indicator {ω : ℕ → S | ω n ∉ A}
        (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 1)) ω =
        if n ∈ Finset.range k then ENNReal.ofReal (2 * (n : ℝ) + 1) else 0 := by
      intro n
      by_cases hn : n < k
      · simp [Set.indicator, hlt n hn, hn]
      · simp [Set.indicator, hge n (not_lt.1 hn), hn]
    simp only [hterm]
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn => by simp [hn])]
    have hsum : ∑ n ∈ Finset.range k,
        (if n ∈ Finset.range k then ENNReal.ofReal (2 * (n : ℝ) + 1) else 0) =
        ∑ n ∈ Finset.range k, ENNReal.ofReal (2 * (n : ℝ) + 1) :=
      Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg
      (fun n _ => by positivity), sum_range_two_mul_add_one, hk]
    simp [ENNReal.ofReal_pow, ENat.toENNReal_coe]
  rw [lintegral_congr_ae hae, lintegral_tsum
    (fun n => (Measurable.indicator measurable_const (measurableSet_eval_notMem n)).aemeasurable)]
  have hterm : ∀ n : ℕ, ∫⁻ ω, Set.indicator {ω : ℕ → S | ω n ∉ A}
      (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 1)) ω ∂C.pathLaw x =
      ENNReal.ofReal ((2 * (n : ℝ) + 1) * C.survival A n x) := by
    intro n
    rw [lintegral_indicator_const (measurableSet_eval_notMem n),
      ← ENNReal.ofReal_toReal (measure_ne_top (C.pathLaw x) _), ← measureReal_def,
      C.pathLaw_real_eval_notMem, ← ENNReal.ofReal_mul (by positivity)]
  simp only [hterm]
  unfold absorbSecondMoment
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (by positivity) (C.survival_nonneg A n x))
    (summable_weighted_survival hA hR x)]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem absorbTime_nonneg (C : FinChain S) (A : Finset S) (x : S) : 0 ≤ C.absorbTime A x :=
  tsum_nonneg fun n => C.survival_nonneg A n x

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem absorbSecondMoment_nonneg (C : FinChain S) (A : Finset S) (x : S) :
    0 ≤ absorbSecondMoment C A x :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (C.survival_nonneg A n x)

omit [DecidableEq S] in
theorem aemeasurable_hitTime (hA : C.IsAbsorbingSet A) (x : S) :
    AEMeasurable (fun ω : ℕ → S => (hitTime A ω : ℝ≥0∞)) (C.pathLaw x) := by
  classical
  have hm : Measurable fun ω : ℕ → S => ∑' n, Set.indicator {ω : ℕ → S | ω n ∉ A}
      (fun _ => (1 : ℝ≥0∞)) ω :=
    Measurable.tsum fun n => Measurable.indicator measurable_const (measurableSet_eval_notMem n)
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_stays_mem hA x] with ω hω
  rw [← pathCost_one_eq_hitTime hω]
  unfold pathCost
  refine tsum_congr fun n => ?_
  by_cases h : ω n ∈ A <;> simp [h, Set.indicator]

theorem variance_hitTime (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) (x : S) :
    ProbabilityTheory.variance (fun ω => (hitTime A ω : ℝ≥0∞).toReal) (C.pathLaw x) =
      absorbSecondMoment C A x - C.absorbTime A x ^ 2 := by
  have hT := aemeasurable_hitTime hA x
  have hfin : ∀ᵐ ω ∂C.pathLaw x, (hitTime A ω : ℝ≥0∞) < ⊤ := by
    filter_upwards [ae_hitTime_ne_top hA hR x] with ω h
    exact lt_top_iff_ne_top.2 (by simpa using h)
  have hT2 : AEMeasurable (fun ω : ℕ → S => (hitTime A ω : ℝ≥0∞) ^ 2) (C.pathLaw x) :=
    hT.pow_const 2
  have hfin2 : ∀ᵐ ω ∂C.pathLaw x, (hitTime A ω : ℝ≥0∞) ^ 2 < ⊤ := by
    filter_upwards [hfin] with ω h
    exact ENNReal.pow_lt_top h
  have hl1 := lintegral_hitTime hA hR x
  have hl2 := lintegral_hitTime_sq hA hR x
  have hX : MeasureTheory.AEStronglyMeasurable (fun ω => (hitTime A ω : ℝ≥0∞).toReal)
      (C.pathLaw x) := (ENNReal.measurable_toReal.comp_aemeasurable hT).aestronglyMeasurable
  have hint2 : MeasureTheory.Integrable (fun ω => ((hitTime A ω : ℝ≥0∞) ^ 2).toReal)
      (C.pathLaw x) :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top hT2 (by
      rw [hl2]; exact ENNReal.ofReal_ne_top)
  have hmem : MeasureTheory.MemLp (fun ω => (hitTime A ω : ℝ≥0∞).toReal) 2 (C.pathLaw x) := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hX]
    refine hint2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [ENNReal.toReal_pow]
  rw [ProbabilityTheory.variance_eq_sub hmem]
  have e1 : ∫ ω, (hitTime A ω : ℝ≥0∞).toReal ∂C.pathLaw x = C.absorbTime A x := by
    rw [MeasureTheory.integral_toReal hT hfin, hl1, ENNReal.toReal_ofReal (absorbTime_nonneg C A x)]
  have e2 : ∫ ω, ((hitTime A ω : ℝ≥0∞).toReal) ^ 2 ∂C.pathLaw x = absorbSecondMoment C A x := by
    have : (fun ω => ((hitTime A ω : ℝ≥0∞).toReal) ^ 2) =
        fun ω => ((hitTime A ω : ℝ≥0∞) ^ 2).toReal := by
      funext ω; simp [ENNReal.toReal_pow]
    rw [this, MeasureTheory.integral_toReal hT2 hfin2, hl2,
      ENNReal.toReal_ofReal (absorbSecondMoment_nonneg C A x)]
  simp only [Pi.pow_apply]
  rw [e2, e1]

end VarLintegral

section Specs

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263. -/
def IsFixationSolution (C : FinChain S) (F L : Finset S) (h : S → ℝ) : Prop :=
  C.IsHarmonic h ∧ (∀ a ∈ F, h a = 1) ∧ ∀ a ∈ L, h a = 0

/-- Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263. -/
def FixationProbSpec [MeasurableSpace S] [DiscreteMeasurableSpace S] (C : FinChain S)
    (F L : Finset S) : Prop :=
  (∀ x, (C.pathLaw x).real {ω | ∃ n, ω n ∈ F} = C.enterProb F x) ∧
    IsFixationSolution C F L (C.enterProb F) ∧
    ∀ h, IsFixationSolution C F L h → h = C.enterProb F

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
def IsMeanTimeSolution (C : FinChain S) (A : Finset S) (t : S → ℝ) : Prop :=
  (∀ a ∈ A, t a = 0) ∧ ∀ x, x ∉ A → C.expect t x - t x = -1

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
def MeanTimeSpec [MeasurableSpace S] [DiscreteMeasurableSpace S] (C : FinChain S)
    (A : Finset S) : Prop :=
  (∀ x, ∫⁻ ω, (hitTime A ω : ℝ≥0∞) ∂(C.pathLaw x) = ENNReal.ofReal (C.absorbTime A x)) ∧
    IsMeanTimeSolution C A (C.absorbTime A) ∧
    ∀ t, IsMeanTimeSolution C A t → t = C.absorbTime A

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
def VarianceSpec [MeasurableSpace S] [DiscreteMeasurableSpace S] (C : FinChain S)
    (A : Finset S) : Prop :=
  (∀ x, ∫⁻ ω, (hitTime A ω : ℝ≥0∞) ^ 2 ∂(C.pathLaw x) =
      ENNReal.ofReal (absorbSecondMoment C A x)) ∧
    IsSecondMomentSolution C A (C.absorbTime A) (absorbSecondMoment C A) ∧
    (∀ u₂, IsSecondMomentSolution C A (C.absorbTime A) u₂ → u₂ = absorbSecondMoment C A) ∧
    ∀ x, ProbabilityTheory.variance (fun ω => (hitTime A ω : ℝ≥0∞).toReal) (C.pathLaw x) =
      absorbSecondMoment C A x - C.absorbTime A x ^ 2

/-- Source: durrett2008, sec. 7.9, eq. 7.54 p. 288; durrett2008, sec. 1.5.1 Thm 1.32 pp. 48–50. -/
def ConditionalTimeSpec [MeasurableSpace S] [DiscreteMeasurableSpace S] (C : FinChain S)
    (F L : Finset S) : Prop :=
  ∀ x, 0 < C.enterProb F x →
    ∫⁻ ω, (hitTime (F ∪ L) ω : ℝ≥0∞) ∂(ProbabilityTheory.cond (C.pathLaw x) {ω | ∃ n, ω n ∈ F}) =
      ENNReal.ofReal ((∑ y ∈ (F ∪ L)ᶜ, (∑' n, C.stepN n x y) * C.enterProb F y) /
        C.enterProb F x)

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {C : FinChain S}

/-- Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263. -/
theorem finchain_fixation_prob {F L : Finset S} (hF : C.IsAbsorbingSet F)
    (hL : C.IsAbsorbingSet L) (hd : Disjoint F L) (hR : C.Reaches (F ∪ L)) :
    FixationProbSpec C F L := by
  have cF := hF.isClosedSet
  have cL := hL.isClosedSet
  refine ⟨fun x => cF.pathLaw_enter_eq_enterProb x,
    ⟨cF.enterProb_isHarmonic, fun a ha => cF.enterProb_of_mem ha,
      fun a ha => cL.enterProb_of_mem_of_disjoint hd ha⟩, fun h hh => ?_⟩
  exact (enterProb_eq_of_harmonicOff cF cL hd hR (fun x _ => congrFun hh.1 x) hh.2.1 hh.2.2).symm

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
theorem finchain_mean_time {A : Finset S} (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) :
    MeanTimeSpec C A := by
  have cA := hA.isClosedSet
  refine ⟨fun x => lintegral_hitTime hA hR x, ⟨fun a ha => cA.absorbTime_of_mem ha, ?_⟩, ?_⟩
  · intro x hx
    rw [FinChain.expect_apply, cA.absorbTime_step hR hx]
    ring
  · intro t ht
    refine cA.eq_absorbTime_of_step hR ht.1 fun x hx => ?_
    have := ht.2 x hx
    rw [FinChain.expect_apply] at this
    linarith

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem finchain_variance {A : Finset S} (hA : C.IsAbsorbingSet A) (hR : C.Reaches A) :
    VarianceSpec C A := by
  exact ⟨lintegral_hitTime_sq hA hR, secondMoment_solution hA hR,
    fun _ hu => secondMoment_unique hA hR hu, variance_hitTime hA hR⟩

/-- Source: durrett2008, sec. 7.9, eq. 7.54 p. 288; durrett2008, sec. 1.5.1 Thm 1.32 pp. 48–50. -/
theorem finchain_conditional_time {F L : Finset S} (hF : C.IsAbsorbingSet F)
    (hL : C.IsAbsorbingSet L) (hR : C.Reaches (F ∪ L)) :
    ConditionalTimeSpec C F L := by
  intro x hx
  have hFc := hF.isClosedSet
  have hA : C.IsAbsorbingSet (F ∪ L) := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h
    exacts [hF a h, hL a h]
  have hFA : F ⊆ F ∪ L := Finset.subset_union_left
  have hμE : (C.pathLaw x) {ω | ∃ n, ω n ∈ F} = ENNReal.ofReal (C.enterProb F x) := by
    rw [← hFc.pathLaw_enter_eq_enterProb x, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : ∀ y ∈ (F ∪ L)ᶜ, Summable fun n => C.stepN n x y * C.enterProb F y := by
    intro y hy
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (C.stepN_nonneg n x y)
      (C.enterProb_nonneg F y)) (fun n => ?_) (hA.isClosedSet.summable_survival hR x)
    calc C.stepN n x y * C.enterProb F y ≤ C.stepN n x y * 1 :=
          mul_le_mul_of_nonneg_left (C.enterProb_le_one F y) (C.stepN_nonneg n x y)
      _ = C.stepN n x y := mul_one _
      _ ≤ C.survival (F ∪ L) n x :=
          Finset.single_le_sum (f := fun z => C.stepN n x z)
            (fun z _ => C.stepN_nonneg n x z) hy
  have hpot : C.potential (F ∪ L) (C.enterProb F) x =
      ∑ y ∈ (F ∪ L)ᶜ, (∑' n, C.stepN n x y) * C.enterProb F y := by
    unfold potential
    rw [Summable.tsum_finsetSum hsum]
    exact Finset.sum_congr rfl fun y _ => tsum_mul_right
  unfold ProbabilityTheory.cond
  rw [lintegral_smul_measure, lintegral_hitTime_enter hA hR hFA hFc x, hμE, ← hpot,
    smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le)]
  congr 1
  rw [div_eq_inv_mul]

end Specs

theorem wfSelectedFrequency_zero (s : ℝ) : wfSelectedFrequency s 0 = 0 := by
  simp [wfSelectedFrequency]

theorem wfSelectedFrequency_one (s : ℝ) : wfSelectedFrequency s 1 = 1 := by
  simp [wfSelectedFrequency, wfSelectionNormalizer, (Real.exp_pos s).ne']

theorem wfSelectedFrequency_pos_lt (s : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < wfSelectedFrequency s x ∧ wfSelectedFrequency s x < 1 := by
  have he := Real.exp_pos s
  have hq : 0 < 1 - x := by linarith
  have hd : 0 < wfSelectionNormalizer s x := by unfold wfSelectionNormalizer; positivity
  unfold wfSelectedFrequency
  refine ⟨by positivity, (div_lt_one hd).2 ?_⟩
  unfold wfSelectionNormalizer
  linarith

theorem binomChain_boundary {N : ℕ} (hN : 0 < N) (C : FinChain (Fin (N + 1))) (φ : ℝ → ℝ)
    (hP : ∀ i j, C.P i j = binomRow N (φ ((i : ℝ) / N)) j) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hpos : ∀ x, 0 < x → x < 1 → 0 < φ x ∧ φ x < 1) :
    C.IsAbsorbingSet (fixationBoundary N) ∧ C.Reaches (fixationBoundary N) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases mem_fixationBoundary.1 ha with rfl | rfl
    · change C.P 0 0 = 1
      rw [hP]
      simp [h0, binomRow]
    · change C.P (Fin.last N) (Fin.last N) = 1
      rw [hP]
      simp [binomRow, div_self hNr, h1]
  · refine FinChain.reaches_of_rank _ _ (fun i => (i : ℕ)) fun i hi => ?_
    obtain ⟨hp, hlt⟩ := pos_and_lt_of_notMem_fixationBoundary hi
    refine ⟨0, ?_, by simpa using hp⟩
    have hx0 : (0 : ℝ) < (i : ℝ) / N := by
      have : (0 : ℝ) < (i : ℕ) := by exact_mod_cast hp
      positivity
    have hx1 : (i : ℝ) / N < 1 := by
      rw [div_lt_one (by exact_mod_cast hN)]
      exact_mod_cast hlt
    have := (hpos _ hx0 hx1).2
    rw [hP]
    simp only [binomRow, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Fin.val_zero]
    exact pow_pos (by linarith) _

theorem boundary_union_eq (N : ℕ) :
    ({Fin.last N} : Finset (Fin (N + 1))) ∪ {0} = fixationBoundary N := by
  ext i
  simp [mem_fixationBoundary, or_comm]

theorem boundary_parts {N : ℕ} {C : FinChain (Fin (N + 1))}
    (hA : C.IsAbsorbingSet (fixationBoundary N)) (hR : C.Reaches (fixationBoundary N)) :
    C.IsAbsorbingSet {Fin.last N} ∧ C.IsAbsorbingSet {0} ∧ C.Reaches ({Fin.last N} ∪ {0}) := by
  refine ⟨fun a ha => hA a (by rw [Finset.mem_singleton.1 ha]; simp [mem_fixationBoundary]),
    fun a ha => hA a (by rw [Finset.mem_singleton.1 ha]; simp [mem_fixationBoundary]), ?_⟩
  rw [boundary_union_eq]; exact hR

theorem disjoint_last_zero {N : ℕ} (hN : 0 < N) :
    Disjoint ({Fin.last N} : Finset (Fin (N + 1))) {0} := by
  rw [Finset.disjoint_singleton]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem fixation_of_boundary {N : ℕ} (hN : 0 < N) {C : FinChain (Fin (N + 1))}
    (hA : C.IsAbsorbingSet (fixationBoundary N)) (hR : C.Reaches (fixationBoundary N)) :
    FixationProbSpec C {Fin.last N} {0} :=
  let h := boundary_parts hA hR
  finchain_fixation_prob h.1 h.2.1 (disjoint_last_zero hN) h.2.2

theorem mean_of_boundary {N : ℕ} {C : FinChain (Fin (N + 1))}
    (hA : C.IsAbsorbingSet (fixationBoundary N)) (hR : C.Reaches (fixationBoundary N)) :
    MeanTimeSpec C (fixationBoundary N) :=
  finchain_mean_time hA hR

theorem variance_of_boundary {N : ℕ} {C : FinChain (Fin (N + 1))}
    (hA : C.IsAbsorbingSet (fixationBoundary N)) (hR : C.Reaches (fixationBoundary N)) :
    VarianceSpec C (fixationBoundary N) :=
  finchain_variance hA hR

theorem conditional_of_boundary {N : ℕ} {C : FinChain (Fin (N + 1))}
    (hA : C.IsAbsorbingSet (fixationBoundary N)) (hR : C.Reaches (fixationBoundary N)) :
    ConditionalTimeSpec C {Fin.last N} {0} :=
  let h := boundary_parts hA hR
  finchain_conditional_time h.1 h.2.1 h.2.2

theorem wfSelectedChain_boundary {N : ℕ} (hN : 0 < N) (s : ℝ) :
    (wfSelectedChain N s).IsAbsorbingSet (fixationBoundary N) ∧
      (wfSelectedChain N s).Reaches (fixationBoundary N) :=
  binomChain_boundary hN _ (wfSelectedFrequency s) (fun _ _ => rfl) (wfSelectedFrequency_zero s)
    (wfSelectedFrequency_one s) fun _ h0 h1 => wfSelectedFrequency_pos_lt s h0 h1

theorem canningsChain_absorbing {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    M.countChain.IsAbsorbingSet (fixationBoundary N) := by
  intro a ha
  rcases mem_fixationBoundary.1 ha with rfl | rfl
  · exact isAbsorbing_zero_of_martingale _ M.countChain_expect_count
  · exact isAbsorbing_last_of_martingale _ M.countChain_expect_count

/-- Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263. -/
theorem fixation_prob_wf_haploid_selection (N : ℕ) (hN : 0 < N) (s : ℝ) :
    FixationProbSpec (wfSelectedChain N s) {Fin.last N} {0} :=
  fixation_of_boundary hN (wfSelectedChain_boundary hN s).1 (wfSelectedChain_boundary hN s).2

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
theorem fixation_time_mean_wf_haploid_selection (N : ℕ) (hN : 0 < N) (s : ℝ) :
    MeanTimeSpec (wfSelectedChain N s) (fixationBoundary N) :=
  mean_of_boundary (wfSelectedChain_boundary hN s).1 (wfSelectedChain_boundary hN s).2

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
theorem fixation_time_mean_cannings_neutral {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (hM : M.NonDegenerate) : MeanTimeSpec M.countChain (fixationBoundary N) :=
  mean_of_boundary (canningsChain_absorbing M) (M.countChain_reaches hM)

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_wf_haploid_neutral (N : ℕ) (hN : 0 < N) :
    VarianceSpec (wfChain N) (fixationBoundary N) :=
  variance_of_boundary (wfChain_isAbsorbingSet hN) (wfChain_reaches N)

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_wf_haploid_selection (N : ℕ) (hN : 0 < N) (s : ℝ) :
    VarianceSpec (wfSelectedChain N s) (fixationBoundary N) :=
  variance_of_boundary (wfSelectedChain_boundary hN s).1 (wfSelectedChain_boundary hN s).2

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_wf_diploid_neutral (N : ℕ) (hN : 0 < N) :
    VarianceSpec (wfChain (2 * N)) (fixationBoundary (2 * N)) :=
  variance_of_boundary (wfChain_isAbsorbingSet (by omega : 0 < 2 * N)) (wfChain_reaches (2 * N))

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_moran_neutral (N : ℕ) :
    VarianceSpec (moranChain N 1 one_pos) (fixationBoundary N) :=
  variance_of_boundary (moranChain_isAbsorbingSet N one_pos) (moranChain_reaches N one_pos)

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_moran_selection (N : ℕ) (r : ℝ) (hr : 0 < r) :
    VarianceSpec (moranChain N r hr) (fixationBoundary N) :=
  variance_of_boundary (moranChain_isAbsorbingSet N hr) (moranChain_reaches N hr)

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.13, pp. 273–276. -/
theorem fixation_time_variance_cannings_neutral {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hM : M.NonDegenerate) :
    VarianceSpec M.countChain (fixationBoundary N) :=
  variance_of_boundary (canningsChain_absorbing M) (M.countChain_reaches hM)

/-- Source: durrett2008, sec. 7.9, eq. 7.54, p. 288; durrett2008, sec. 1.5.1, Thm 1.32, pp. 48–50.
-/
theorem fixation_time_conditional_wf_haploid_neutral (N : ℕ) (hN : 0 < N) :
    ConditionalTimeSpec (wfChain N) {Fin.last N} {0} :=
  conditional_of_boundary (wfChain_isAbsorbingSet hN) (wfChain_reaches N)

/-- Source: durrett2008, sec. 7.9, eq. 7.54, p. 288; durrett2008, sec. 1.5.1, Thm 1.32, pp. 48–50.
-/
theorem fixation_time_conditional_wf_haploid_selection (N : ℕ) (hN : 0 < N) (s : ℝ) :
    ConditionalTimeSpec (wfSelectedChain N s) {Fin.last N} {0} :=
  conditional_of_boundary (wfSelectedChain_boundary hN s).1 (wfSelectedChain_boundary hN s).2

/-- Source: durrett2008, sec. 7.9, eq. 7.54, p. 288; durrett2008, sec. 1.5.1, Thm 1.32, pp. 48–50.
-/
theorem fixation_time_conditional_wf_diploid_neutral (N : ℕ) (hN : 0 < N) :
    ConditionalTimeSpec (wfChain (2 * N)) {Fin.last (2 * N)} {0} :=
  conditional_of_boundary (wfChain_isAbsorbingSet (by omega : 0 < 2 * N))
    (wfChain_reaches (2 * N))

/-- Source: durrett2008, sec. 7.9, eq. 7.54, p. 288; durrett2008, sec. 1.5.1, Thm 1.32, pp. 48–50.
-/
theorem fixation_time_conditional_cannings_neutral {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hM : M.NonDegenerate) :
    ConditionalTimeSpec M.countChain {Fin.last N} {0} :=
  conditional_of_boundary (canningsChain_absorbing M) (M.countChain_reaches hM)

end Rhone.MarkovChain
