/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ExponentialTails
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Poisson counts from independent exponential interarrival times -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal

namespace Rhone.Probability

noncomputable def exponentialClock (rate : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure rate)

instance exponentialClock_isProbability (r : ℝ) [IsProbabilityMeasure (expMeasure r)] :
    IsProbabilityMeasure (exponentialClock r) := by unfold exponentialClock; infer_instance

private def prepend (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | n + 1 => p.2 n

private theorem measurable_prepend : Measurable prepend := by
  apply measurable_pi_iff.mpr
  rintro (_ | n)
  · exact measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

private theorem map_prepend (r : ℝ) [IsProbabilityMeasure (expMeasure r)] :
    ((expMeasure r).prod (exponentialClock r)).map prepend = exponentialClock r := by
  classical
  apply Measure.eq_infinitePi
  intro s A hA
  let u : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hu (k : ℕ) : k ∈ u ↔ k + 1 ∈ s := by simp [u]
  let B := if 0 ∈ s then A 0 else Set.univ
  have hB : MeasurableSet B := by
    by_cases hs : 0 ∈ s <;> simp [B, hs, hA]
  have hrect : prepend ⁻¹' Set.pi (s : Set ℕ) A =
      B ×ˢ Set.pi (u : Set ℕ) (fun k ↦ A (k + 1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, hu]
    constructor
    · intro h
      refine ⟨?_, fun k hk ↦ h (k + 1) hk⟩
      by_cases hs : 0 ∈ s
      · simpa [B, hs, prepend] using h 0 hs
      · simp [B, hs]
    · rintro ⟨h0, h⟩ (_ | k) hk
      · simpa [B, hk, prepend] using h0
      · exact h k hk
  rw [Measure.map_apply measurable_prepend (.pi (Finset.countable_toSet _) fun i _ ↦ hA i),
    hrect, Measure.prod_prod, exponentialClock, Measure.infinitePi_pi _ (fun k _ ↦ hA (k + 1))]
  have hsuc : u.map ⟨Nat.succ, Nat.succ_injective⟩ = s.erase 0 := by
    ext (_ | k) <;> simp [hu]
  have hprod : (∏ k ∈ u, expMeasure r (A (k + 1))) =
      ∏ k ∈ s.erase 0, expMeasure r (A k) := by rw [← hsuc, Finset.prod_map]; rfl
  rw [hprod]
  by_cases hs : 0 ∈ s
  · rw [show B = A 0 by simp [B, hs]]
    exact Finset.mul_prod_erase _ (fun k ↦ expMeasure r (A k)) hs
  · simp [B, hs]

def exponentialArrival (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, w k

theorem measurable_exponentialArrival (n : ℕ) :
    Measurable (fun w ↦ exponentialArrival w n) :=
  Finset.measurable_sum _ (fun k _ ↦ measurable_pi_apply k)

def exponentialCountEvent (t : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | exponentialArrival w n ≤ t ∧ t < exponentialArrival w (n + 1)}

theorem measurableSet_exponentialCountEvent (t : ℝ) (n : ℕ) :
    MeasurableSet (exponentialCountEvent t n) :=
  (measurableSet_le (measurable_exponentialArrival n) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_exponentialArrival (n + 1)))

private theorem arrival_prepend (p : ℝ × (ℕ → ℝ)) (n : ℕ) :
    exponentialArrival (prepend p) (n + 1) = p.1 + exponentialArrival p.2 n := by
  rw [exponentialArrival, Finset.sum_range_succ', add_comm]
  rfl

private theorem countEvent_succ (r t : ℝ) [IsProbabilityMeasure (expMeasure r)] (n : ℕ) :
    exponentialClock r (exponentialCountEvent t (n + 1)) =
      ∫⁻ x, exponentialClock r (exponentialCountEvent (t - x) n) ∂ expMeasure r := by
  conv_lhs => rw [← map_prepend r]
  rw [Measure.map_apply measurable_prepend (measurableSet_exponentialCountEvent _ _),
    Measure.prod_apply (measurable_prepend (measurableSet_exponentialCountEvent _ _))]
  apply lintegral_congr
  intro x
  congr 1
  ext w
  simp only [Set.mem_preimage, exponentialCountEvent, Set.mem_ofPred_eq, arrival_prepend]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith

private theorem expMeasure_density (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

private theorem arrival_count_integral {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ x, (if 0 ≤ t - x then ENNReal.ofReal
       (Real.exp (-(r * (t - x))) * (r * (t - x)) ^ n / n.factorial) else 0)
       ∂expMeasure r) =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ (n + 1) / (n + 1).factorial) := by
  let c : ℝ := Real.exp (-(r * t)) * r ^ (n + 1) / n.factorial
  have hg : Measurable (fun x : ℝ ↦ if 0 ≤ t - x then ENNReal.ofReal
       (Real.exp (-(r * (t - x))) * (r * (t - x)) ^ n / n.factorial) else 0) := by
    apply Measurable.ite
    · exact measurableSet_le measurable_const (measurable_const.sub measurable_id)
    · fun_prop
    · exact measurable_const
  have hpdf : Measurable (exponentialPDF r) := by
    unfold exponentialPDF
    exact (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [expMeasure_density, lintegral_withDensity_eq_lintegral_mul _ hpdf hg]
  have hchange :
      (∫⁻ x, exponentialPDF r x * (if 0 ≤ t - x then ENNReal.ofReal
       (Real.exp (-(r * (t - x))) * (r * (t - x)) ^ n / n.factorial) else 0)) =
      ∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (c * (t - x) ^ n) := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : 0 ≤ x
    · by_cases hxt : x ≤ t
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc 0 t from ⟨hx, hxt⟩),
          ite_eq_left (sub_nonneg.mpr hxt), exponentialPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold c
        calc
          _ = (Real.exp (-(r * x)) * Real.exp (-(r * (t - x)))) *
              (r * (r * (t - x)) ^ n / n.factorial) := by ring
          _ = _ := by
            rw [← Real.exp_add, show -(r * x) + -(r * (t - x)) = -(r * t) by ring,
              mul_pow, pow_succ]
            ring
      · rw [Set.indicator_of_notMem (fun h ↦ hxt h.2),
          ite_eq_right (fun h ↦ hxt (sub_nonneg.mp h)), mul_zero]
    · rw [Set.indicator_of_notMem (fun h ↦ hx h.1),
        exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul]
  rw [Pi.mul_def, hchange]
  have hcont : Continuous (fun x : ℝ ↦ c * (t - x) ^ n) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx ↦
      mul_nonneg (by dsimp [c]; positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ ↦ z ^ n) t,
    sub_self, sub_zero, integral_pow]
  congr 1
  push_cast [Nat.factorial_succ]
  rw [zero_pow (by omega), sub_zero, mul_pow, pow_succ r]
  unfold c
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem ae_exponentialClock_nonneg (r : ℝ) [IsProbabilityMeasure (expMeasure r)] :
    ∀ᵐ w ∂exponentialClock r, ∀ k, 0 ≤ w k := by
  rw [ae_all_iff]
  intro k
  have hm : MeasurePreserving (fun w : ℕ → ℝ ↦ w k) (exponentialClock r) (expMeasure r) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure r) k
  apply hm.quasiMeasurePreserving.ae
  have h : expMeasure r (Set.Iio 0) = 0 := by
    rw [expMeasure_density, withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio ?_
    intro x hx
    exact exponentialPDF_of_neg hx
  rw [ae_iff]
  rw [show {x : ℝ | ¬0 ≤ x} = Set.Iio 0 by ext x; exact not_le]
  exact h

theorem exponentialClock_countEvent {r : ℝ} (hr : 0 < r) (t : ℝ) (n : ℕ) :
    exponentialClock r (exponentialCountEvent t n) =
      if 0 ≤ t then ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ n / n.factorial) else 0 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      have he : exponentialCountEvent t 0 = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi t := by
        ext w
        simp [exponentialCountEvent, exponentialArrival, ht]
      rw [he, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, exponentialClock,
        Measure.infinitePi_map_eval, expMeasure_Ioi hr ht]
      simp
    · rw [ite_eq_right ht, show exponentialCountEvent t 0 = ∅ by
        ext w
        simp [exponentialCountEvent, exponentialArrival, ht], measure_empty]
  | succ n ih =>
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, countEvent_succ]
      simp only [ih]
      exact arrival_count_integral hr ht n
    · rw [ite_eq_right ht]
      have hn : ∀ᵐ w ∂exponentialClock r, w ∉ exponentialCountEvent t (n + 1) := by
        filter_upwards [ae_exponentialClock_nonneg r] with w hw
        exact fun h ↦ ht ((Finset.sum_nonneg fun k _ ↦ hw k).trans h.1)
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hn

private theorem exponentialArrival_mono {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    Monotone (exponentialArrival w) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ ↦ hw k

private theorem countEvent_unique {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {t : ℝ} {i j : ℕ}
    (hi : w ∈ exponentialCountEvent t i) (hj : w ∈ exponentialCountEvent t j) : i = j := by
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hj.2) ((exponentialArrival_mono hw (Nat.succ_le_of_lt h)).trans hi.1)
  · by_contra! h
    exact (not_le_of_gt hi.2) ((exponentialArrival_mono hw (Nat.succ_le_of_lt h)).trans hj.1)

private theorem ae_countEvent_exists {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ w ∂exponentialClock r, ∃ n, w ∈ exponentialCountEvent t n := by
  let hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  let E (n : ℕ) := exponentialCountEvent t n ∩ {w | ∀ k, 0 ≤ w k}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    apply (measurableSet_exponentialCountEvent _ _).inter
    rw [show {w : ℕ → ℝ | ∀ k : ℕ, 0 ≤ w k} = ⋂ k : ℕ, {w : ℕ → ℝ | 0 ≤ w k} by
      ext w; simp]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const (measurable_pi_apply k)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro w hn hm
    exact hnm (countEvent_unique hn.2 hn.1 hm.1)
  have hmass (n : ℕ) : exponentialClock r (E n) = poissonMeasure (r * t) {n} := by
    rw [show exponentialClock r (E n) = exponentialClock r (exponentialCountEvent t n) by
      apply measure_congr
      filter_upwards [ae_exponentialClock_nonneg (r : ℝ)] with w hw
      exact propext (and_iff_left hw),
      exponentialClock_countEvent hreal, ite_eq_left t.coe_nonneg, poissonMeasure_singleton]
    rfl
  have hfull : exponentialClock r (⋃ n, E n) = 1 := by
    rw [measure_iUnion hdisj hE]
    simp only [hmass]
    rw [← measure_iUnion (f := fun n : ℕ ↦ ({n} : Set ℕ))
      (by simp [Pairwise, Function.onFun]) (fun _ ↦ measurableSet_singleton _)]
    have hall : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
    rw [hall, measure_univ]
  have hAE := (ae_mem_iff_measure_eq (MeasurableSet.iUnion hE).nullMeasurableSet).2
    (hfull.trans measure_univ.symm)
  filter_upwards [hAE] with w hw
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
  exact ⟨n, hn.1⟩

def countIndexPredicate (t : ℝ) (w : ℕ → ℝ) (n : ℕ) : Prop :=
  w ∈ exponentialCountEvent t n ∨ (n = 0 ∧ ∀ j, w ∉ exponentialCountEvent t j)

theorem exists_countIndexPredicate (t : ℝ) (w : ℕ → ℝ) :
    ∃ n, countIndexPredicate t w n := by
  by_cases h : ∃ n, w ∈ exponentialCountEvent t n
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, not_exists.mp h⟩⟩

noncomputable instance countIndexPredicate_decidable (t : ℝ) (w : ℕ → ℝ) : DecidablePred (countIndexPredicate t w) :=
  Classical.decPred _

noncomputable def exponentialArrivalCount (t : ℝ) (w : ℕ → ℝ) : ℕ :=
  Nat.find (exists_countIndexPredicate t w)

theorem measurable_exponentialArrivalCount (t : ℝ) : Measurable (exponentialArrivalCount t) := by
  unfold exponentialArrivalCount
  apply measurable_find _
  intro n
  change MeasurableSet (exponentialCountEvent t n ∪
    {w : ℕ → ℝ | n = 0 ∧ ∀ j, w ∉ exponentialCountEvent t j})
  apply (measurableSet_exponentialCountEvent t n).union
  by_cases hn : n = 0
  · rw [show {w | n = 0 ∧ ∀ j, w ∉ exponentialCountEvent t j} =
        ⋂ j, (exponentialCountEvent t j)ᶜ by ext w; simp [hn]]
    exact MeasurableSet.iInter fun j ↦ (measurableSet_exponentialCountEvent t j).compl
  · rw [show {w | n = 0 ∧ ∀ j, w ∉ exponentialCountEvent t j} = ∅ by ext w; simp [hn]]
    exact MeasurableSet.empty

theorem exponentialArrivalCount_ae_bracket {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ w ∂exponentialClock r, w ∈ exponentialCountEvent t (exponentialArrivalCount t w) := by
  filter_upwards [ae_countEvent_exists hr t] with w hw
  unfold exponentialArrivalCount
  rcases Nat.find_spec (exists_countIndexPredicate (t : ℝ) w) with h | h
  · exact h
  · obtain ⟨n, hn⟩ := hw
    exact (h.2 n hn).elim

theorem exponentialArrivalCount_ae_all_brackets {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ w ∂exponentialClock r, ∀ t : ℝ≥0, w ∈ exponentialCountEvent t (exponentialArrivalCount t w) := by
  have hnat : ∀ᵐ w ∂exponentialClock r, ∀ k : ℕ,
      w ∈ exponentialCountEvent (k : ℝ) (exponentialArrivalCount (k : ℝ) w) := by
    rw [ae_all_iff]
    intro k
    exact exponentialArrivalCount_ae_bracket hr (k : ℝ≥0)
  filter_upwards [hnat] with w hw
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
  have hafter : ∃ n, (t : ℝ) < exponentialArrival w (n + 1) :=
    ⟨exponentialArrivalCount (k : ℝ) w, hk.trans (hw k).2⟩
  have hex : ∃ n, w ∈ exponentialCountEvent t n := by
    refine ⟨Nat.find hafter, ?_, Nat.find_spec hafter⟩
    obtain hzero | ⟨n, hn⟩ := Nat.eq_zero_or_pos (Nat.find hafter) |>.elim
      (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)))
    · rw [hzero]
      simpa only [exponentialArrival, Finset.range_zero, Finset.sum_empty] using t.coe_nonneg
    · rw [hn]
      apply le_of_not_gt
      apply Nat.find_min hafter
      omega
  unfold exponentialArrivalCount
  rcases Nat.find_spec (exists_countIndexPredicate (t : ℝ) w) with h | h
  · exact h
  · obtain ⟨n, hn⟩ := hex
    exact (h.2 n hn).elim

theorem map_exponentialArrivalCount {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    (exponentialClock r).map (exponentialArrivalCount t) = poissonMeasure (r * t) := by
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_exponentialArrivalCount _) (measurableSet_singleton _)]
  have hE : exponentialArrivalCount (t : ℝ) ⁻¹' {n} =ᵐ[exponentialClock r]
      exponentialCountEvent (t : ℝ) n := by
    filter_upwards [ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_bracket hr t]
      with w hw hcount
    change (exponentialArrivalCount (t : ℝ) w = n) = (w ∈ exponentialCountEvent (t : ℝ) n)
    exact propext ⟨fun h ↦ h ▸ hcount, fun hn ↦ countEvent_unique hw hcount hn⟩
  rw [measure_congr hE, exponentialClock_countEvent hreal, ite_eq_left t.coe_nonneg,
    poissonMeasure_singleton]
  rfl

private theorem map_exp_residual {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ((expMeasure r).restrict (Set.Ioi a)).map (fun x ↦ x - a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • expMeasure r := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let M := ((expMeasure r).restrict (Set.Ioi a)).map (fun x : ℝ ↦ x - a)
  let N := ENNReal.ofReal (Real.exp (-(r * a))) • expMeasure r
  let _ : IsFiniteMeasure N := (expMeasure r).smul_finite ENNReal.ofReal_ne_top
  have hm : Measurable (fun x : ℝ ↦ x - a) := measurable_id.sub measurable_const
  have htotal : M Set.univ = N Set.univ := by
    simp only [M, N, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      expMeasure_Ioi hr ha, Measure.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
  have htail (z : ℝ) : M (Set.Ioi z) = N (Set.Ioi z) := by
    have hpre : (fun x : ℝ ↦ x - a) ⁻¹' Set.Ioi z = Set.Ioi (z + a) := by
      ext x
      exact lt_sub_iff_add_lt
    simp only [M, N, Measure.map_apply hm measurableSet_Ioi, hpre,
      Measure.restrict_apply measurableSet_Ioi, Measure.smul_apply, smul_eq_mul]
    by_cases hz : 0 ≤ z
    · have hza : a ≤ z + a := by linarith
      rw [Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hza),
        expMeasure_Ioi hr (add_nonneg hz ha),
        expMeasure_Ioi hr hz,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    · have hza : z + a ≤ a := by linarith
      rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hza),
        expMeasure_Ioi hr ha,
        expMeasure_Ioi_of_neg hr (lt_of_not_ge hz),
        mul_one]
  change M = N
  apply Measure.ext_of_Iic
  intro z
  rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), htotal, htail]

def exponentialRestart (t : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => exponentialArrival w (n + 1) - t
  | j + 1 => w (n + 1 + j)

theorem measurable_exponentialRestart (t : ℝ) (n : ℕ) :
    Measurable (exponentialRestart t n) := by
  apply measurable_pi_iff.mpr
  rintro (_ | j)
  · exact (measurable_exponentialArrival (n + 1)).sub measurable_const
  · exact measurable_pi_apply (n + 1 + j)

private theorem restart_prepend (t : ℝ) (n : ℕ) (p : ℝ × (ℕ → ℝ)) :
    exponentialRestart t (n + 1) (prepend p) = exponentialRestart (t - p.1) n p.2 := by
  funext j
  cases j with
  | zero =>
    simp only [exponentialRestart, arrival_prepend]
    ring
  | succ j =>
    simp only [exponentialRestart]
    rw [show (n + 1) + 1 + j = (n + 1 + j) + 1 by omega]
    rfl

private theorem exponentialClock_restart_factor {r : ℝ} (hr : 0 < r) (n : ℕ)
    (t : ℝ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    exponentialClock r (exponentialCountEvent t n ∩ exponentialRestart t n ⁻¹' A) =
      exponentialClock r (exponentialCountEvent t n) * exponentialClock r A := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · conv_lhs => rw [← map_prepend r]
      rw [Measure.map_apply measurable_prepend
        ((measurableSet_exponentialCountEvent _ _).inter (measurable_exponentialRestart _ _ hA))]
      let f : ℝ → ℝ := fun x ↦ x - t
      have hf : Measurable f := measurable_id.sub measurable_const
      have hfp : Measurable (prepend ∘ Prod.map f id) :=
        measurable_prepend.comp (hf.prodMap measurable_id)
      have hpre : prepend ⁻¹' (exponentialCountEvent t 0 ∩ exponentialRestart t 0 ⁻¹' A) =
          (prepend ∘ Prod.map f id) ⁻¹' A ∩ (Set.Ioi t ×ˢ Set.univ) := by
        ext p
        have hzero : exponentialArrival (prepend p) 0 = 0 := by simp [exponentialArrival]
        have hone : exponentialArrival (prepend p) 1 = p.1 := by
          rw [arrival_prepend]
          simp [exponentialArrival]
        have hreset : exponentialRestart t 0 (prepend p) = prepend (f p.1, p.2) := by
          funext j
          cases j with
          | zero => simp [exponentialRestart, prepend, hone, f]
          | succ j =>
            simp only [exponentialRestart]
            rw [show 0 + 1 + j = j + 1 by omega]
            rfl
        simp only [Set.mem_preimage, Set.mem_inter_iff, exponentialCountEvent, Set.mem_ofPred_eq,
          hzero, ht, true_and, hone, hreset, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
        exact and_comm
      rw [hpre, ← Measure.restrict_apply (hfp hA), ← Measure.prod_restrict, Measure.restrict_univ,
        ← Measure.map_apply hfp hA, ← Measure.map_map measurable_prepend (hf.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
        map_exp_residual hr ht, Measure.prod_smul_left, Measure.map_smul _ measurable_prepend.aemeasurable,
        map_prepend r, Measure.smul_apply, smul_eq_mul, exponentialClock_countEvent hr, ite_eq_left ht]
      simp
    · have hzero : exponentialClock r (exponentialCountEvent t 0) = 0 := by
        rw [exponentialClock_countEvent hr, ite_eq_right ht]
      rw [measure_mono_null Set.inter_subset_left hzero, hzero, zero_mul]
  | succ n ih =>
    conv_lhs => rw [← map_prepend r]
    have hE := (measurableSet_exponentialCountEvent t (n + 1)).inter
      (measurable_exponentialRestart t (n + 1) hA)
    rw [Measure.map_apply measurable_prepend hE, Measure.prod_apply (measurable_prepend hE)]
    rw [countEvent_succ, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    apply lintegral_congr
    intro x
    have hsection : (Prod.mk x) ⁻¹'
        (prepend ⁻¹' (exponentialCountEvent t (n + 1) ∩ exponentialRestart t (n + 1) ⁻¹' A)) =
        exponentialCountEvent (t - x) n ∩ exponentialRestart (t - x) n ⁻¹' A := by
      ext w
      simp only [Set.mem_preimage, Set.mem_inter_iff, exponentialCountEvent, Set.mem_ofPred_eq,
        arrival_prepend, restart_prepend]
      constructor <;> rintro ⟨⟨ha, hb⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [hsection, ih (t - x)]

theorem exponentialClock_map_restart {r : ℝ} (hr : 0 < r) (n : ℕ) (t : ℝ) :
    ((exponentialClock r).restrict (exponentialCountEvent t n)).map (exponentialRestart t n) =
      exponentialClock r (exponentialCountEvent t n) • exponentialClock r := by
  ext A hA
  rw [Measure.map_apply (measurable_exponentialRestart t n) hA,
    Measure.restrict_apply (measurable_exponentialRestart t n hA), Set.inter_comm,
    Measure.smul_apply, smul_eq_mul, exponentialClock_restart_factor hr n t hA]

private theorem arrival_succ (w : ℕ → ℝ) (n : ℕ) :
    exponentialArrival w (n + 1) = exponentialArrival w n + w n := by
  exact Finset.sum_range_succ _ _

private theorem restart_arrival_succ (t : ℝ) (n : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    exponentialArrival (exponentialRestart t n w) (k + 1) =
      exponentialArrival w (n + (k + 1)) - t := by
  induction k with
  | zero => simp [exponentialArrival, exponentialRestart]
  | succ k ih =>
    rw [arrival_succ, ih]
    simp only [exponentialRestart]
    rw [show n + (k + 1 + 1) = (n + (k + 1)) + 1 by omega, arrival_succ,
      show n + 1 + k = n + (k + 1) by omega]
    ring

private theorem restart_countEvent_iff {t d : ℝ} (hd : 0 ≤ d) {n k : ℕ} {w : ℕ → ℝ}
    (hn : w ∈ exponentialCountEvent t n) :
    exponentialRestart t n w ∈ exponentialCountEvent d k ↔
      w ∈ exponentialCountEvent (t + d) (n + k) := by
  change (exponentialArrival (exponentialRestart t n w) k ≤ d ∧
    d < exponentialArrival (exponentialRestart t n w) (k + 1)) ↔
    (exponentialArrival w (n + k) ≤ t + d ∧ t + d < exponentialArrival w (n + k + 1))
  rw [restart_arrival_succ, Nat.add_succ]
  cases k with
  | zero =>
    have hzero : exponentialArrival (exponentialRestart t n w) 0 = 0 := by simp [exponentialArrival]
    simp only [hzero, hd, true_and, Nat.add_zero]
    constructor
    · exact fun h ↦ ⟨hn.1.trans (le_add_of_nonneg_right hd), by
        change d < exponentialArrival w (n + 1) - t at h
        linarith⟩
    · exact fun h ↦ by linarith [h.2]
  | succ k =>
    rw [restart_arrival_succ]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

theorem exponentialClock_countEvent_pair {r : ℝ≥0} (hr : 0 < r) (t d : ℝ≥0) (n k : ℕ) :
    exponentialClock r (exponentialCountEvent t n ∩ exponentialCountEvent ((t : ℝ) + d) (n + k)) =
      poissonMeasure (r * t) {n} * poissonMeasure (r * d) {k} := by
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have he : exponentialCountEvent (t : ℝ) n ∩ exponentialCountEvent ((t : ℝ) + d) (n + k) =
      exponentialCountEvent (t : ℝ) n ∩ (exponentialRestart (t : ℝ) n) ⁻¹'
        exponentialCountEvent (d : ℝ) k := by
    ext w
    constructor
    · exact fun h ↦ ⟨h.1, (restart_countEvent_iff d.coe_nonneg h.1).mpr h.2⟩
    · exact fun h ↦ ⟨h.1, (restart_countEvent_iff d.coe_nonneg h.1).mp h.2⟩
  rw [he, exponentialClock_restart_factor hreal n t (measurableSet_exponentialCountEvent d k),
    exponentialClock_countEvent hreal t, exponentialClock_countEvent hreal d,
    ite_eq_left t.coe_nonneg, ite_eq_left d.coe_nonneg, poissonMeasure_singleton, poissonMeasure_singleton]
  rfl

theorem map_exponentialArrivalCount_increment {r : ℝ≥0} (hr : 0 < r) (t d : ℝ≥0) :
    (exponentialClock r).map (fun w ↦
      (exponentialArrivalCount t w, exponentialArrivalCount ((t : ℝ) + d) w - exponentialArrivalCount t w)) =
      (poissonMeasure (r * t)).prod (poissonMeasure (r * d)) := by
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  have hmeas :
      Measurable (fun w ↦ (exponentialArrivalCount t w,
        exponentialArrivalCount ((t : ℝ) + d) w - exponentialArrivalCount t w)) := by
    have hv : Measurable (fun w ↦
        (exponentialArrivalCount t w, exponentialArrivalCount ((t : ℝ) + d) w)) :=
      (measurable_exponentialArrivalCount t).prodMk (measurable_exponentialArrivalCount _)
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 - p.1))).comp hv
  apply Measure.ext_of_singleton
  rintro ⟨n, k⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hev :
      (fun w ↦ (exponentialArrivalCount t w,
        exponentialArrivalCount ((t : ℝ) + d) w - exponentialArrivalCount t w)) ⁻¹' {(n, k)} =ᵐ[exponentialClock r]
      exponentialCountEvent t n ∩ exponentialCountEvent ((t : ℝ) + d) (n + k) := by
    have hbr : ∀ᵐ w ∂exponentialClock r,
        w ∈ exponentialCountEvent ((t : ℝ) + d) (exponentialArrivalCount ((t : ℝ) + d) w) :=
      exponentialArrivalCount_ae_bracket hr (t + d)
    filter_upwards [ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_bracket hr t, hbr]
      with w hw ht hu
    let a := exponentialArrivalCount (t : ℝ) w
    let b := exponentialArrivalCount ((t : ℝ) + d) w
    have hle : a ≤ b := by
      by_contra! h
      have htime : (t : ℝ) + d < exponentialArrival w a :=
        hu.2.trans_le (exponentialArrival_mono hw (Nat.succ_le_of_lt h))
      exact (not_le_of_gt htime) (ht.1.trans (le_add_of_nonneg_right d.coe_nonneg))
    apply propext
    change (a, b - a) = (n, k) ↔
      w ∈ exponentialCountEvent (t : ℝ) n ∧ w ∈ exponentialCountEvent ((t : ℝ) + d) (n + k)
    constructor
    · intro h
      have ha : a = n := congrArg Prod.fst h
      have hba : b - a = k := congrArg Prod.snd h
      have hb : b = n + k := by omega
      exact ⟨ha ▸ ht, hb ▸ hu⟩
    · rintro ⟨hn, hk⟩
      have ha : a = n := countEvent_unique hw ht hn
      have hb : b = n + k := countEvent_unique hw hu hk
      exact Prod.ext ha (by change b - a = k; omega)
  rw [measure_congr hev, exponentialClock_countEvent_pair hr]

def exponentialGridEvent (t : ℝ) (n : ℕ) : List (ℝ≥0 × ℕ) → Set (ℕ → ℝ)
  | [] => Set.univ
  | (d, k) :: rest =>
    exponentialCountEvent (t + d) (n + k) ∩ exponentialGridEvent (t + d) (n + k) rest

theorem measurableSet_exponentialGridEvent (t : ℝ) (n : ℕ) (g : List (ℝ≥0 × ℕ)) :
    MeasurableSet (exponentialGridEvent t n g) := by
  induction g generalizing t n with
  | nil => exact MeasurableSet.univ
  | cons p g ih =>
    obtain ⟨d, k⟩ := p
    exact (measurableSet_exponentialCountEvent _ _).inter (ih _ _)

private theorem restart_gridEvent_iff {t : ℝ} {n : ℕ} {w : ℕ → ℝ}
    (hn : w ∈ exponentialCountEvent t n) (g : List (ℝ≥0 × ℕ))
    (u : ℝ) (hu : 0 ≤ u) (m : ℕ) :
    exponentialRestart t n w ∈ exponentialGridEvent u m g ↔
      w ∈ exponentialGridEvent (t + u) (n + m) g := by
  induction g generalizing u m with
  | nil => simp [exponentialGridEvent]
  | cons p g ih =>
    obtain ⟨d, k⟩ := p
    simp only [exponentialGridEvent, Set.mem_inter_iff]
    rw [restart_countEvent_iff (add_nonneg hu d.coe_nonneg) hn,
      ih (u + d) (add_nonneg hu d.coe_nonneg) (m + k)]
    simp only [add_assoc]

theorem exponentialClock_gridEvent {r : ℝ≥0} (hr : 0 < r) (g : List (ℝ≥0 × ℕ)) :
    exponentialClock r (exponentialGridEvent 0 0 g) =
      (g.map (fun p ↦ poissonMeasure (r * p.1) {p.2})).prod := by
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  induction g with
  | nil => exact measure_univ
  | cons p g ih =>
    obtain ⟨d, k⟩ := p
    have he : exponentialGridEvent 0 0 ((d, k) :: g) =
        exponentialCountEvent (d : ℝ) k ∩ (exponentialRestart (d : ℝ) k) ⁻¹'
          exponentialGridEvent 0 0 g := by
      ext w
      simp only [exponentialGridEvent, zero_add, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h, htail⟩ ↦ ⟨h, (restart_gridEvent_iff h g 0 le_rfl 0).mpr
        (by simpa only [add_zero] using htail)⟩,
        fun ⟨h, htail⟩ ↦ ⟨h, by simpa only [add_zero] using
          (restart_gridEvent_iff h g 0 le_rfl 0).mp htail⟩⟩
    rw [he, exponentialClock_restart_factor hreal k d (measurableSet_exponentialGridEvent _ _ _),
      ih, exponentialClock_countEvent hreal d, ite_eq_left d.coe_nonneg]
    simp only [List.map_cons, List.prod_cons, poissonMeasure_singleton, NNReal.coe_mul]

noncomputable def exponentialGridIncrements (w : ℕ → ℝ) (t : ℝ≥0) : List ℝ≥0 → List ℕ
  | [] => []
  | d :: rest =>
    (exponentialArrivalCount ((t + d : ℝ≥0) : ℝ) w - exponentialArrivalCount t w) ::
      exponentialGridIncrements w (t + d) rest

private theorem gridIncrements_iff (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hb : ∀ t : ℝ≥0, w ∈ exponentialCountEvent t (exponentialArrivalCount t w))
    (g : List (ℝ≥0 × ℕ)) (t : ℝ≥0) (n : ℕ) (hn : exponentialArrivalCount t w = n) :
    exponentialGridIncrements w t (g.map Prod.fst) = g.map Prod.snd ↔
      w ∈ exponentialGridEvent t n g := by
  induction g generalizing t n with
  | nil => simp [exponentialGridIncrements, exponentialGridEvent]
  | cons p g ih =>
    obtain ⟨d, k⟩ := p
    let a := exponentialArrivalCount ((t + d : ℝ≥0) : ℝ) w
    have ha : w ∈ exponentialCountEvent ((t : ℝ) + d) a := hb (t + d)
    have ht := hb t
    have hle : n ≤ a := by
      by_contra! hh
      exact (not_le_of_gt ha.2) (((exponentialArrival_mono hw (Nat.succ_le_of_lt hh)).trans
        (hn ▸ ht.1)).trans (le_add_of_nonneg_right d.coe_nonneg))
    simp only [List.map_cons, exponentialGridIncrements, List.cons.injEq, exponentialGridEvent,
      Set.mem_inter_iff, hn, ← NNReal.coe_add]
    change (a - n = k ∧ _) ↔ _
    constructor
    · rintro ⟨h, htail⟩
      have hcount : a = n + k := by omega
      exact ⟨hcount ▸ ha, (ih (t + d) (n + k) hcount).mp htail⟩
    · rintro ⟨h, htail⟩
      have hcount : a = n + k := countEvent_unique hw ha h
      exact ⟨by omega, (ih (t + d) (n + k) hcount).mpr htail⟩

theorem exponentialArrivalCount_monotone_of_brackets (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hb : ∀ t : ℝ≥0, w ∈ exponentialCountEvent t (exponentialArrivalCount t w)) :
    Monotone (fun t : ℝ≥0 ↦ exponentialArrivalCount t w) := by
  intro s t hst
  by_contra! h
  exact (not_le_of_gt (hb t).2) (((exponentialArrival_mono hw (Nat.succ_le_of_lt h)).trans
    (hb s).1).trans hst)

theorem exponentialArrivalCount_ae_zero {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ w ∂exponentialClock r, exponentialArrivalCount 0 w = 0 := by
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  have hmass : exponentialClock r (exponentialCountEvent 0 0) = 1 := by
    rw [exponentialClock_countEvent hreal]
    simp
  have hzero := (ae_mem_iff_measure_eq (measurableSet_exponentialCountEvent 0 0).nullMeasurableSet).2
    (hmass.trans measure_univ.symm)
  filter_upwards [hzero, ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_bracket hr 0]
    with w hz hw hb
  exact countEvent_unique hw hb hz

theorem exponentialClock_gridIncrements {r : ℝ≥0} (hr : 0 < r) (g : List (ℝ≥0 × ℕ)) :
    exponentialClock r {w | exponentialGridIncrements w 0 (g.map Prod.fst) = g.map Prod.snd} =
      (g.map (fun p ↦ poissonMeasure (r * p.1) {p.2})).prod := by
  rw [← exponentialClock_gridEvent hr]
  apply measure_congr
  have hreal : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hreal
  filter_upwards [exponentialArrivalCount_ae_zero hr, ae_exponentialClock_nonneg (r : ℝ),
    exponentialArrivalCount_ae_all_brackets hr] with w hz hw hb
  exact propext (gridIncrements_iff w hw hb g 0 0 hz)

end Rhone.Probability
