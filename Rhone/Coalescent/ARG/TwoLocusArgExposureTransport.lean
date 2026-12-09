/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusArgSampler
public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContinuation

/-! # The interval ARG first-event equation for two-locus branch exposure -/

@[expose] public section
namespace Rhone.Coalescent.IntervalCounts

open Finset MarkovChain MarkovChain.IntervalProcess MeasureTheory IntervalProcess SmcSupport
open scoped ENNReal

noncomputable def branchExposureCost (a b : ℝ) (s : Counts) : ℝ :=
  marginalContrastCost a (s.1 + s.2.2) + marginalContrastCost b (s.2.1 + s.2.2)

theorem branchExposureCost_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Counts) :
    0 ≤ branchExposureCost a b s := by
  unfold branchExposureCost marginalContrastCost
  split_ifs <;> positivity

noncomputable def branchExposurePotential (ρ : ℝ) (hρ : 0 ≤ ρ) (N : ℕ)
    (a b : ℝ) (s : Counts) : ℝ :=
  boxExt ((countChain ρ hρ N).laplace (fun k => branchExposureCost a b (boxVal k))) s

theorem branchExposurePotential_mem (ρ : ℝ) (hρ : 0 ≤ ρ) (N : ℕ) (a b : ℝ) (s : Counts) :
    0 ≤ branchExposurePotential ρ hρ N a b s ∧ branchExposurePotential ρ hρ N a b s ≤ 1 := by
  unfold branchExposurePotential boxExt
  split_ifs with h
  · exact (countChain ρ hρ N).laplace_mem _ _
  · simp

theorem branchExposurePotential_equation (ρ : ℝ) (hρ : 0 ≤ ρ) {N : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : CountBox N)
    (hx : (boxVal k).1 + (boxVal k).2.2 ≤ N)
    (hy : (boxVal k).2.1 + (boxVal k).2.2 ≤ N) :
    countGen ρ (branchExposurePotential ρ hρ N a b) (boxVal k) =
      branchExposureCost a b (boxVal k) * branchExposurePotential ρ hρ N a b (boxVal k) := by
  let C := countChain ρ hρ N
  let c := fun k' : CountBox N => branchExposureCost a b (boxVal k')
  by_cases hz : C.rate k = 0
  · obtain ⟨hcost,hgen⟩ := countCost_eq_zero_of_rate_eq_zero ρ hρ 1 1 hx hy hz
    rw [hgen]
    have hc : branchExposureCost a b (boxVal k) = 0 := by
      unfold countCost at hcost
      unfold branchExposureCost marginalContrastCost
      split_ifs at hcost ⊢ <;> norm_num at *
    rw [hc, zero_mul]
  · have h := C.mul_laplace_eq_generator
      (c := c) (fun j => branchExposureCost_nonneg ha hb (boxVal j)) hz
    rw [← sum_countChain_Q_mul ρ hρ hx hy (branchExposurePotential ρ hρ N a b)]
    simpa only [C, c, branchExposurePotential, boxExt_boxVal] using h.symm

theorem eventKernel_branchExposure_discount (R : ℝ) (hR : 0 ≤ R) {x y : ℝ} (hxy : x < y)
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : AugmentedState)
    (hzx : carrierCount x z.1 ≤ N) (hzy : carrierCount y z.1 ≤ N) :
    let hρ : 0 ≤ R * (y - x) := mul_nonneg hR (sub_nonneg.mpr hxy.le)
    let ψ (s : State) := branchExposurePotential (R * (y - x)) hρ N a b (typeCounts x y s)
    let c := branchExposureCost a b (typeCounts x y z.1)
    ∫⁻ w, ENNReal.ofReal (Real.exp (-(c * (w.1.1 - z.1.1)))) * ENNReal.ofReal (ψ w.1)
      ∂eventKernel false R z = ENNReal.ofReal (ψ z.1) := by
  classical
  intro hρ ψ c
  have hcm : 0 ≤ c := branchExposureCost_nonneg ha hb _
  have hψm : Measurable ψ := Measurable.of_discrete.comp (typeCounts_measurable x y)
  have hbd (s : State) : 0 ≤ ψ s ∧ ψ s ≤ 1 := branchExposurePotential_mem _ hρ N a b _
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(c * (t - z.1.1)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_id.sub_const _).const_mul c).neg)
  have hg : Measurable fun s : State => ENNReal.ofReal (ψ s) := ENNReal.measurable_ofReal.comp hψm
  by_cases hm : 2 ≤ z.1.2.2.1
  · have ht : 0 < (totalRate false R z.1 : ℝ) := by
      exact_mod_cast unrestricted_totalRate_positive R z.1 hm
    rw [eventKernel_lintegral_time_mul R z hm hf hg (fun t s => rfl),
      lintegral_clockDiscount z.1.1 _ c ht hcm]
    have hint : Integrable (fun w : AugmentedState => ψ w.1) (eventKernel false R z) :=
      (integrable_const (1 : ℝ)).mono' (hψm.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hbd _).1]; exact (hbd _).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => (hbd w.1).1),
      ← ENNReal.ofReal_mul (div_nonneg ht.le (by linarith))]
    congr 1
    have hgen := totalRate_mul_eventKernel_sub_eq_countGen R hR x y hxy z hm
      (branchExposurePotential _ hρ N a b)
      ⟨1, fun k => by
        rw [abs_of_nonneg (branchExposurePotential_mem _ hρ N a b k).1]
        exact (branchExposurePotential_mem _ hρ N a b k).2⟩
    have hx : (boxVal (stateBox hzx hzy)).1 + (boxVal (stateBox hzx hzy)).2.2 ≤ N := by
      rwa [boxVal_stateBox, ← carrierCount_eq_typeCounts_fst]
    have hy : (boxVal (stateBox hzx hzy)).2.1 + (boxVal (stateBox hzx hzy)).2.2 ≤ N := by
      rwa [boxVal_stateBox, ← carrierCount_eq_typeCounts_snd]
    have he := branchExposurePotential_equation _ hρ ha hb (stateBox hzx hzy) hx hy
    rw [boxVal_stateBox] at he
    rw [he] at hgen
    change (totalRate false R z.1 : ℝ) * (∫ w, ψ w.1 ∂eventKernel false R z - ψ z.1) =
      c * ψ z.1 at hgen
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
    linear_combination hgen
  · have hstep : ∀ u, sampleStep false R z.1 u = (z.1, (z.1.1, .inl ())) := fun u => by
      unfold sampleStep
      rw [ite_eq_left (Or.inl (by omega))]
    have hF : Measurable fun w : AugmentedState =>
        ENNReal.ofReal (Real.exp (-(c * (w.1.1 - z.1.1)))) * ENNReal.ofReal (ψ w.1) :=
      (hf.comp measurable_fst.fst).mul (hg.comp measurable_fst)
    have hs : Measurable fun u : Noise => sampleStep false R z.1 u :=
      (sampleStep_measurable false R).comp (measurable_const.prodMk measurable_id)
    rw [eventKernel_apply, lintegral_map hF hs]
    simp only [hstep, sub_self, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      lintegral_const, measure_univ, mul_one]

noncomputable def branchExposureDiscount (x y a b : ℝ) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  ∏ k ∈ range n, ENNReal.ofReal (Real.exp
    (-(branchExposureCost a b (typeCounts x y (ω k).1) * ((ω (k + 1)).1.1 - (ω k).1.1))))

theorem branchExposureDiscount_measurable (x y a b : ℝ) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => branchExposureDiscount x y a b ω n) := by
  have hev : ∀ k ≤ n, Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      fun ω : EventPath => ω k := fun k hk =>
    (DiscreteProcess.measurable_eval_piLE k).mono ((Filtration.piLE
      (X := fun _ : ℕ => AugmentedState)).mono hk) le_rfl
  have hc : Measurable fun s : State => branchExposureCost a b (typeCounts x y s) :=
    (measurable_of_countable (branchExposureCost a b)).comp (typeCounts_measurable x y)
  unfold branchExposureDiscount
  refine Finset.measurable_prod _ fun k hk => ?_
  have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((hc.comp (measurable_fst.comp (hev k (by omega)))).mul
      ((measurable_fst.fst.comp (hev (k + 1) hk')).sub
        (measurable_fst.fst.comp (hev k (by omega))))).neg)

private theorem integrate_finite_sum_step {S J : Type*} [MeasurableSpace S] [Fintype J]
    (P : DiscreteProcess S) (x0 : S) (n : ℕ) {a b : J → S → ℝ≥0∞}
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j)) {W : (ℕ → S) → ℝ≥0∞}
    (hW : Measurable[Filtration.piLE (X := fun _ : ℕ => S) n] W) :
    ∫⁻ ω, W ω * ∑ j, a j (ω n) * b j (ω (n + 1)) ∂P.pathLaw x0 =
      ∫⁻ ω, W ω * ∑ j, a j (ω n) * ∫⁻ v, b j v ∂P.step (ω n) ∂P.pathLaw x0 := by
  have hWm : Measurable W := hW.mono ((Filtration.piLE (X := fun _ : ℕ => S)).le n) le_rfl
  have hWj (j : J) : Measurable[Filtration.piLE (X := fun _ : ℕ => S) n]
      (fun ω => W ω * a j (ω n)) := hW.mul ((ha j).comp (DiscreteProcess.measurable_eval_piLE n))
  have hm1 (j : J) : Measurable (fun ω : ℕ → S => W ω * a j (ω n) * b j (ω (n + 1))) :=
    (hWm.mul ((ha j).comp (measurable_pi_apply n))).mul ((hb j).comp (measurable_pi_apply _))
  have hm2 (j : J) : Measurable (fun ω : ℕ → S =>
      W ω * a j (ω n) * ∫⁻ v, b j v ∂P.step (ω n)) :=
    (hWm.mul ((ha j).comp (measurable_pi_apply n))).mul
      ((hb j).lintegral_kernel.comp (measurable_pi_apply n))
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [lintegral_finsetSum _ fun j _ => hm1 j, lintegral_finsetSum _ fun j _ => hm2 j]
  exact Finset.sum_congr rfl fun j _ => pathLaw_lintegral_mul_eval_succ P x0 n (hb j) (hWj j)

theorem lintegral_branchExposureDiscount_mul_potential (R : ℝ) (hR : 0 ≤ R)
    (qx qy : GenomicProbe) (hxy : qx < qy) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) :
    let x := (qx.val : ℝ)
    let y := (qy.val : ℝ)
    let hρ : 0 ≤ R * (y - x) := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
    let ψ (s : State) := branchExposurePotential (R * (y - x)) hρ N a b (typeCounts x y s)
    ∫⁻ ω, branchExposureDiscount x y a b ω n * ENNReal.ofReal (ψ (ω n).1)
      ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) =
        ENNReal.ofReal (ψ (initialState N)) := by
  classical
  intro x y hρ ψ
  have hxy' : x < y := Rat.cast_lt.mpr hxy
  have hψm : Measurable (fun s => ENNReal.ofReal (ψ s)) :=
    ENNReal.measurable_ofReal.comp ((measurable_of_countable _).comp (typeCounts_measurable x y))
  have hbound (q : GenomicProbe) : ∀ᵐ ω ∂(eventProcess false R).pathLaw
      (initialState N, (0, .inl ())), ∀ k, carrierCount (q.val : ℝ) (ω k).1 ≤ N := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_twoSampleTransition R (initialState N, (0, .inl ())) q] with ω h hq k
    induction k with
    | zero =>
      rw [h.1]
      exact (carrierCount_initialState N _ (by exact_mod_cast q.property.1)
        (by exact_mod_cast q.property.2)).le
    | succ k ih => exact (hq k).2.1.trans ih
  let c (j : CountBox N) := branchExposureCost a b (boxVal j)
  let l (j : CountBox N) (z : AugmentedState) :=
    if typeCounts x y z.1 = boxVal j then ENNReal.ofReal (Real.exp (c j * z.1.1)) else 0
  let r (j : CountBox N) (w : AugmentedState) :=
    ENNReal.ofReal (Real.exp (-(c j * w.1.1))) * ENNReal.ofReal (ψ w.1)
  have hl (j : CountBox N) : Measurable (l j) :=
    Measurable.ite ((typeCounts_measurable x y).comp measurable_fst
      (measurableSet_singleton _))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_fst.fst.const_mul _))) measurable_const
  have hr (j : CountBox N) : Measurable (r j) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_fst.fst.const_mul _).neg)).mul (hψm.comp measurable_fst)
  have hfactor (z w : AugmentedState) (h1 : carrierCount x z.1 ≤ N)
      (h2 : carrierCount y z.1 ≤ N) :
      (∑ j, l j z * r j w) = ENNReal.ofReal
          (Real.exp (-(branchExposureCost a b (typeCounts x y z.1) * (w.1.1 - z.1.1)))) *
        ENNReal.ofReal (ψ w.1) := by
    let j := stateBox h1 h2
    have hj : boxVal j = typeCounts x y z.1 := boxVal_stateBox h1 h2
    rw [sum_eq_single j]
    · rw [show l j z = ENNReal.ofReal (Real.exp (c j * z.1.1)) from ite_eq_left hj.symm]
      unfold r
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      rw [show c j = branchExposureCost a b (typeCounts x y z.1) from
        congrArg (branchExposureCost a b) hj]
      ring
    · intro i _ hi
      have hi' : typeCounts x y z.1 ≠ boxVal i := fun he =>
        hi (boxVal_injective (he.symm.trans hj.symm))
      simp [l, hi']
    · intro h
      exact (h (mem_univ _)).elim
  induction n with
  | zero =>
    simp only [branchExposureDiscount, range_zero, prod_empty, one_mul]
    have e := lintegral_map (μ := (eventProcess false R).pathLaw (initialState N, (0, .inl ())))
      (hψm.comp measurable_fst) (measurable_pi_apply 0)
    rw [(eventProcess false R).map_eval_zero, lintegral_dirac] at e
    exact e.symm
  | succ n ih =>
    have hsplit : ∀ᵐ ω ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())),
        branchExposureDiscount x y a b ω (n + 1) * ENNReal.ofReal (ψ (ω (n + 1)).1) =
          branchExposureDiscount x y a b ω n * ∑ j, l j (ω n) * r j (ω (n + 1)) := by
      filter_upwards [hbound qx,hbound qy] with ω h1 h2
      simp only [branchExposureDiscount, prod_range_succ]
      rw [mul_assoc, hfactor (ω n) (ω (n + 1)) (h1 n) (h2 n)]
    rw [lintegral_congr_ae hsplit,
      integrate_finite_sum_step _ _ n hl hr (branchExposureDiscount_measurable x y a b n)]
    refine (lintegral_congr_ae ?_).trans ih
    filter_upwards [hbound qx,hbound qy] with ω h1 h2
    have he : (∑ j, l j (ω n) * ∫⁻ v, r j v ∂eventKernel false R (ω n)) =
        ∫⁻ v, ∑ j, l j (ω n) * r j v ∂eventKernel false R (ω n) := by
      rw [lintegral_finsetSum univ (f := fun j v => l j (ω n) * r j v)
        (fun j _ => measurable_const.mul (hr j))]
      exact sum_congr rfl fun j _ => (lintegral_const_mul _ (hr j)).symm
    apply congrArg (branchExposureDiscount x y a b ω n * ·)
    change (∑ j, l j (ω n) * ∫⁻ v, r j v ∂eventKernel false R (ω n)) = _
    rw [he]
    refine (lintegral_congr (fun v => hfactor (ω n) v (h1 n) (h2 n))).trans ?_
    exact eventKernel_branchExposure_discount R hR hxy' N ha hb (ω n) (h1 n) (h2 n)

theorem branchExposurePotential_eq_one (ρ : ℝ) (hρ : 0 ≤ ρ) {N : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {j : CountBox N}
    (hx : (boxVal j).1 + (boxVal j).2.2 ≤ 1)
    (hy : (boxVal j).2.1 + (boxVal j).2.2 ≤ 1) :
    branchExposurePotential ρ hρ N a b (boxVal j) = 1 := by
  classical
  rw [branchExposurePotential, boxExt_boxVal]
  apply (countChain ρ hρ N).laplace_eq_one_of_isClosedSet
    (fun k => branchExposureCost_nonneg ha hb (boxVal k))
    (countChain_isClosedSet_cost ρ hρ (lam := 1) (mu := 1) zero_le_one zero_le_one)
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    unfold countCost at hk
    unfold branchExposureCost marginalContrastCost
    split_ifs at hk ⊢ <;> norm_num at *
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold countCost
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

open Filter Topology in
theorem lintegral_iInf_branchExposureDiscount (R : ℝ) (hR : 0 ≤ R)
    (qx qy : GenomicProbe) (hxy : qx < qy) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let x := (qx.val : ℝ)
    let y := (qy.val : ℝ)
    let hρ : 0 ≤ R * (y - x) := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
    ∫⁻ ω, ⨅ n, branchExposureDiscount x y a b ω n
      ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) =
        ENNReal.ofReal (branchExposurePotential (R * (y - x)) hρ N a b
          (typeCounts x y (initialState N))) := by
  classical
  intro x y hρ
  let μ := (eventProcess false R).pathLaw (initialState N, (0, .inl ()))
  let D n ω := branchExposureDiscount x y a b ω n
  let P s := branchExposurePotential (R * (y - x)) hρ N a b (typeCounts x y s)
  let F n := fun ω : EventPath => D n ω * ENNReal.ofReal (P (ω n).1)
  have hFm (n : ℕ) : Measurable (F n) := by
    apply Measurable.mul
    · exact (branchExposureDiscount_measurable x y a b n).mono
        ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).le n) le_rfl
    · exact ENNReal.measurable_ofReal.comp ((measurable_of_countable _).comp
        ((typeCounts_measurable x y).comp (measurable_fst.comp (measurable_pi_apply n))))
  have hfactor (ω : EventPath) (h : ChronologicalAncestryPath N ω) (n : ℕ) :
      ENNReal.ofReal (Real.exp (-(branchExposureCost a b (typeCounts x y (ω n).1) *
        ((ω (n + 1)).1.1 - (ω n).1.1)))) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    exact mul_nonneg (branchExposureCost_nonneg ha hb _) (sub_nonneg.mpr (h.2 n).1)
  have hbd (n : ℕ) : ∀ᵐ ω ∂μ, F n ω ≤ 1 := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω h
    exact mul_le_one' (prod_le_one fun j _ => hfactor ω h j)
      (ENNReal.ofReal_le_one.mpr (branchExposurePotential_mem _ hρ N a b _).2)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (⨅ n, D n ω)) := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_twoSampleTransition R (initialState N, (0, .inl ())) qx,
      eventProcess_twoSampleTransition R (initialState N, (0, .inl ())) qy,
      eventProcess_liveCount_reaches_one N R hR] with ω h hqx hqy hterm
    obtain ⟨K,hK⟩ := hterm
    have hcarrier (q : GenomicProbe) (n : ℕ) :
        carrierCount (q.val : ℝ) (ω n).1 ≤ (ω n).1.2.2.1 := by
      unfold carrierCount materialCount
      exact (card_filter_le _ _).trans (by simp)
    have hcap (q : GenomicProbe) (hq : ∀ k, twoSampleTransition q (ω k, ω (k + 1))) :
        ∀ n, carrierCount (q.val : ℝ) (ω n).1 ≤ N := by
      intro n
      induction n with
      | zero =>
        rw [h.1]
        exact (carrierCount_initialState N _ (by exact_mod_cast q.property.1)
          (by exact_mod_cast q.property.2)).le
      | succ n ih => exact (hq n).2.1.trans ih
    have hroot (n : ℕ) (hn : K ≤ n) :
        branchExposureCost a b (typeCounts x y (ω n).1) = 0 := by
      have hxa := (hcarrier qx n).trans (hK n hn)
      have hya := (hcarrier qy n).trans (hK n hn)
      unfold branchExposureCost marginalContrastCost
      rw [← carrierCount_eq_typeCounts_fst, ← carrierCount_eq_typeCounts_snd]
      have hx' : carrierCount x (ω n).1 ≤ 1 := hxa
      have hy' : carrierCount y (ω n).1 ≤ 1 := hya
      simp [show ¬ 2 ≤ carrierCount x (ω n).1 by omega,
        show ¬ 2 ≤ carrierCount y (ω n).1 by omega]
    have hant : Antitone (fun n => D n ω) := by
      apply antitone_nat_of_succ_le
      intro n
      change branchExposureDiscount x y a b ω (n + 1) ≤ branchExposureDiscount x y a b ω n
      rw [branchExposureDiscount, prod_range_succ]
      exact mul_le_of_le_one_right' (hfactor ω h n)
    have hstay (n : ℕ) (hn : K ≤ n) : D n ω = D K ω := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        change branchExposureDiscount x y a b ω (n + 1) = _
        rw [branchExposureDiscount, prod_range_succ, hroot n hn]
        simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        exact ih
    have hInf : (⨅ n, D n ω) = D K ω := by
      apply le_antisymm (iInf_le _ K)
      apply le_iInf
      intro n
      by_cases hn : K ≤ n
      · rw [hstay n hn]
      · exact hant (by omega)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with n hn
    have hP : P (ω n).1 = 1 := by
      have he := boxVal_stateBox (hcap qx hqx n) (hcap qy hqy n)
      change branchExposurePotential _ hρ N a b (typeCounts x y (ω n).1) = _
      rw [← he]
      apply branchExposurePotential_eq_one _ hρ ha hb <;>
        rw [he]
      · rw [← carrierCount_eq_typeCounts_fst]
        exact (hcarrier qx n).trans (hK n hn)
      · rw [← carrierCount_eq_typeCounts_snd]
        exact (hcarrier qy n).trans (hK n hn)
    simp only [F, hP, ENNReal.ofReal_one, mul_one, hstay n hn, hInf]
  have hT := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (fun _ => (1 : ℝ≥0∞)) hFm hbd (by simp) hlim
  have hI (n : ℕ) : (∫⁻ ω, F n ω ∂μ) = ENNReal.ofReal (P (initialState N)) :=
    lintegral_branchExposureDiscount_mul_potential R hR qx qy hxy N ha hb n
  simp only [hI] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

end Rhone.Coalescent.IntervalCounts
