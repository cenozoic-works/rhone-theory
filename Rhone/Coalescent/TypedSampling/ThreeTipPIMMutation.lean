/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.SmcPrimeTwoLocusMutation

/-! # Stationary parent-independent mutation on a labelled three-tip genealogy -/

@[expose] public section

namespace Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

def pimEdge {K : ℕ} (π : Fin K → ℝ) (p : ℝ) (i j : Fin K) : ℝ :=
  p * (if i = j then 1 else 0) + (1 - p) * π j

private theorem pimEdge_nonneg {K : ℕ} {π : Fin K → ℝ}
    (hπ : ∀ i, 0 ≤ π i) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (i j : Fin K) :
    0 ≤ pimEdge π p i j := by
  unfold pimEdge
  exact add_nonneg (mul_nonneg hp.1 (by split_ifs <;> norm_num))
    (mul_nonneg (sub_nonneg.mpr hp.2) (hπ j))

theorem sum_pimEdge {K : ℕ} (π : Fin K → ℝ) (hs : ∑ j, π j = 1) (p : ℝ) (i : Fin K) :
    ∑ j, pimEdge π p i j = 1 := by
  simp only [pimEdge, sum_add_distrib, ← mul_sum, hs, sum_ite_eq, mem_univ, ite_true,
    mul_one, add_sub_cancel]

theorem pimEdge_stationary {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1) (p : ℝ) (j : Fin K) :
    ∑ i, π i * pimEdge π p i j = π j := by
  have he (i : Fin K) : π i * pimEdge π p i j =
      (if i = j then p * π j else 0) + π i * ((1 - p) * π j) := by
    unfold pimEdge
    split_ifs <;> subst_vars <;> ring
  simp_rw [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hs, one_mul]
  ring

theorem pimEdge_comp {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (p q : ℝ) (i j : Fin K) :
    ∑ k, pimEdge π p i k * pimEdge π q k j = pimEdge π (p * q) i j := by
  have he (k : Fin K) : pimEdge π p i k * pimEdge π q k j =
      (if i = k then p * pimEdge π q i j else 0) +
        (1 - p) * (π k * pimEdge π q k j) := by
    by_cases h : i = k
    · subst k
      simp only [pimEdge, ite_true, mul_one]
      ring
    · simp only [pimEdge, ite_eq_right h, mul_zero, zero_add]
      ring
  simp_rw [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum,
    pimEdge_stationary π hs]
  unfold pimEdge
  ring

noncomputable def threeTipPIMWeight {K : ℕ} (π : Fin K → ℝ)
    (p s : ℝ) (a b c : Fin K) : ℝ :=
  ∑ i, (π i * pimEdge π (s * p) i c) *
    ∑ j, pimEdge π s i j * (pimEdge π p j a * pimEdge π p j b)

private theorem pairWeight_shared_root_edges {K : ℕ} (π : Fin K → ℝ)
    (hs : ∑ i, π i = 1) (p : ℝ) (a b : Fin K) :
    ∑ j, π j * (pimEdge π p j a * pimEdge π p j b) = pimPairWeight π (p ^ 2) a b := by
  rw [pimPairWeight_eq_shared_root π hs p a b]
  simp only [pimEdge, mul_assoc]

theorem threeTipPIMWeight_cherry {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (p s : ℝ) (a b : Fin K) :
    ∑ c, threeTipPIMWeight π p s a b c = pimPairWeight π (p ^ 2) a b := by
  unfold threeTipPIMWeight
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, ← sum_mul, sum_pimEdge π hs, one_mul, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, pimEdge_stationary π hs]
  simpa only [mul_assoc] using pairWeight_shared_root_edges π hs p a b

theorem threeTipPIMWeight_outgroup {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (p s : ℝ) (a c : Fin K) :
    ∑ b, threeTipPIMWeight π p s a b c = pimPairWeight π ((s * p) ^ 2) a c := by
  unfold threeTipPIMWeight
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h (i : Fin K) :
      (∑ b, ∑ j, pimEdge π s i j * (pimEdge π p j a * pimEdge π p j b)) =
        pimEdge π (s * p) i a := by
    rw [sum_comm]
    simp_rw [← mul_assoc, ← mul_sum, sum_pimEdge π hs, mul_one]
    exact pimEdge_comp π hs s p i a
  simp_rw [h]
  rw [← pairWeight_shared_root_edges π hs]
  apply sum_congr rfl
  intro i _
  ring

theorem threeTipPIMWeight_outgroup_second {K : ℕ} (π : Fin K → ℝ) (hs : ∑ i, π i = 1)
    (p s : ℝ) (b c : Fin K) :
    ∑ a, threeTipPIMWeight π p s a b c = pimPairWeight π ((s * p) ^ 2) b c := by
  have he (a : Fin K) : threeTipPIMWeight π p s a b c = threeTipPIMWeight π p s b a c := by
    unfold threeTipPIMWeight
    simp only [mul_comm (pimEdge π p _ a) (pimEdge π p _ b)]
  simp_rw [he]
  exact threeTipPIMWeight_outgroup π hs p s b c

theorem threeTipPIMWeight_star {K : ℕ} (π : Fin K → ℝ) (p : ℝ) (a b c : Fin K) :
    threeTipPIMWeight π p 1 a b c =
      ∑ i, π i * (pimEdge π p i a * pimEdge π p i b * pimEdge π p i c) := by
  unfold threeTipPIMWeight
  simp only [one_mul]
  refine sum_congr rfl fun i _ => ?_
  have he (j : Fin K) : pimEdge π 1 i j = if i = j then 1 else 0 := by
    simp [pimEdge]
  simp only [he, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

private noncomputable def tipRetention (θ t : ℝ) : ℝ := Real.exp (-(θ / 2) * max 0 t)

private theorem tipRetention_mem {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    tipRetention θ t ∈ Set.Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hθ]) (le_max_left _ _)

noncomputable def threeTipTreeWeight {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (h : ℝ × ℝ) (w : Fin K × Fin K × Fin K) : ℝ :=
  threeTipPIMWeight π (Real.exp (-(θ / 2) * max 0 h.1))
    (Real.exp (-(θ / 2) * max 0 h.2)) w.1 w.2.1 w.2.2

private theorem threeTipTreeWeight_nonneg {K : ℕ} {π : Fin K → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {θ : ℝ} (hθ : 0 ≤ θ) (h : ℝ × ℝ) (w : Fin K × Fin K × Fin K) :
    0 ≤ threeTipTreeWeight π θ h w := by
  have hp := tipRetention_mem hθ h.1
  have hs := tipRetention_mem hθ h.2
  have hsp : tipRetention θ h.2 * tipRetention θ h.1 ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hs.1 hp.1, (mul_le_of_le_one_left hp.1 hs.2).trans hp.2⟩
  unfold threeTipTreeWeight threeTipPIMWeight
  exact sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (hπ i) (pimEdge_nonneg hπ hsp i w.2.2))
    (sum_nonneg fun j _ => mul_nonneg (pimEdge_nonneg hπ hs i j)
      (mul_nonneg (pimEdge_nonneg hπ hp j w.1) (pimEdge_nonneg hπ hp j w.2.1)))

noncomputable def threeTipMutationKernel {K : ℕ} (π : Fin K → ℝ) (θ : ℝ) :
    Kernel (ℝ × ℝ) (Fin K × Fin K × Fin K) where
  toFun h := ∑ w, ENNReal.ofReal (threeTipTreeWeight π θ h w) • Measure.dirac w
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    apply Finset.measurable_sum _ fun w _ => Measurable.mul_const ?_ _
    apply Measurable.ennreal_ofReal
    unfold threeTipTreeWeight threeTipPIMWeight pimEdge
    fun_prop

theorem threeTipMutationKernel_isMarkov {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsMarkovKernel (threeTipMutationKernel π θ) := by
  refine ⟨fun h => ⟨?_⟩⟩
  simp only [threeTipMutationKernel, Kernel.coe_mk, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => threeTipTreeWeight_nonneg hπ hθ h w)]
  simp only [Fintype.sum_prod_type, threeTipTreeWeight, threeTipPIMWeight_cherry π hs]
  change ENNReal.ofReal (∑ a, ∑ b,
    π a * pimEdge π (Real.exp (-(θ / 2) * max 0 h.1) ^ 2) a b) = 1
  simp only [← mul_sum, sum_pimEdge π hs, mul_one, hs, ENNReal.ofReal_one]

theorem threeTipMutationKernel_singleton {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (h : ℝ × ℝ) (w : Fin K × Fin K × Fin K) :
    threeTipMutationKernel π θ h {w} = ENNReal.ofReal (threeTipTreeWeight π θ h w) := by
  classical
  rw [threeTipMutationKernel]
  simp [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply',
    Pi.single_apply, mul_ite]

private theorem retention_square (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(θ / 2) * max 0 t) ^ 2 = pimPairPersistence θ (ENNReal.ofReal t) := by
  rw [max_eq_right ht, pow_two, ← Real.exp_add]
  unfold pimPairPersistence
  by_cases hz : θ = 0
  · simp [hz]
  · rw [ite_eq_right hz, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]
    congr 1
    ring

private theorem retention_product_square (θ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.exp (-(θ / 2) * max 0 v) * Real.exp (-(θ / 2) * max 0 u)) ^ 2 =
      pimPairPersistence θ (ENNReal.ofReal (u + v)) := by
  rw [max_eq_right hv, max_eq_right hu, ← Real.exp_add,
    ← retention_square θ (add_nonneg hu hv), max_eq_right (add_nonneg hu hv)]
  congr 2
  ring

theorem threeTipMutationKernel_cherry {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) {θ : ℝ} (hθ : 0 ≤ θ) {u v : ℝ} (hu : 0 ≤ u) (a b : Fin K) :
    (∑ c, threeTipMutationKernel π θ (u, v) {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (ENNReal.ofReal u)) a b) := by
  simp_rw [threeTipMutationKernel_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => threeTipTreeWeight_nonneg hπ hθ (u,v) (a,b,c))]
  simp only [threeTipTreeWeight, threeTipPIMWeight_cherry π hs, retention_square θ hu]

theorem threeTipMutationKernel_outgroup {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) {θ : ℝ} (hθ : 0 ≤ θ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a c : Fin K) :
    (∑ b, threeTipMutationKernel π θ (u, v) {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (ENNReal.ofReal (u + v))) a c) := by
  simp_rw [threeTipMutationKernel_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => threeTipTreeWeight_nonneg hπ hθ (u,v) (a,b,c))]
  simp only [threeTipTreeWeight, threeTipPIMWeight_outgroup π hs, retention_product_square θ hu hv]

theorem threeTipMutationKernel_outgroup_second {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) {θ : ℝ} (hθ : 0 ≤ θ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (b c : Fin K) :
    (∑ a, threeTipMutationKernel π θ (u, v) {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (ENNReal.ofReal (u + v))) b c) := by
  simp_rw [threeTipMutationKernel_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => threeTipTreeWeight_nonneg hπ hθ (u,v) (a,b,c))]
  simp only [threeTipTreeWeight, threeTipPIMWeight_outgroup_second π hs,
    retention_product_square θ hu hv]

open IntervalProcess in
noncomputable def threeTipFieldHeights (q : GenomicProbe) (g : Genealogy 3) : ℝ × ℝ :=
  ((g q 0 1).toReal, (g q 0 2).toReal - (g q 0 1).toReal)

open IntervalProcess in
theorem measurable_threeTipFieldHeights (q : GenomicProbe) :
    Measurable (threeTipFieldHeights q) := by
  have hev (j : Fin 3) : Measurable (fun g : Genealogy 3 => g q 0 j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply 0).comp (measurable_pi_apply q))
  exact (hev 1).ennreal_toReal.prodMk ((hev 2).ennreal_toReal.sub (hev 1).ennreal_toReal)

open IntervalProcess in
noncomputable def threeTipFieldMutationKernel {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (θ : ℝ) : Kernel (Genealogy 3) (Fin K × Fin K × Fin K) :=
  (threeTipMutationKernel π θ).comap (threeTipFieldHeights q) (measurable_threeTipFieldHeights q)

open IntervalProcess in
theorem threeTipFieldMutationKernel_isMarkov {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsMarkovKernel (threeTipFieldMutationKernel q π θ) := by
  let : IsMarkovKernel (threeTipMutationKernel π θ) := threeTipMutationKernel_isMarkov π hπ hs θ hθ
  unfold threeTipFieldMutationKernel
  infer_instance

open IntervalProcess in
theorem threeTipFieldMutationKernel_pair_restrictions {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (g : Genealogy 3) (hfin : g q 0 2 ≠ ⊤) (hcherry : g q 0 1 ≤ g q 0 2)
    (hout : g q 1 2 = g q 0 2) :
    (∀ a b : Fin K, (∑ c, threeTipFieldMutationKernel q π θ g {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (g q 0 1)) a b)) ∧
    (∀ a c : Fin K, (∑ b, threeTipFieldMutationKernel q π θ g {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (g q 0 2)) a c)) ∧
    (∀ b c : Fin K, (∑ a, threeTipFieldMutationKernel q π θ g {(a,b,c)}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (g q 1 2)) b c)) := by
  let u := (g q 0 1).toReal
  let v := (g q 0 2).toReal - u
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hv : 0 ≤ v := sub_nonneg.mpr (ENNReal.toReal_mono hfin hcherry)
  have h01 : ENNReal.ofReal u = g q 0 1 :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin hcherry)
  have h02 : ENNReal.ofReal (u + v) = g q 0 2 := by
    rw [show u + v = (g q 0 2).toReal by dsimp [v]; ring, ENNReal.ofReal_toReal hfin]
  simp only [threeTipFieldMutationKernel, Kernel.comap_apply]
  refine ⟨fun a b => ?_, fun a c => ?_, fun b c => ?_⟩
  · change (∑ c, threeTipMutationKernel π θ (u, v) {(a,b,c)}) = _
    rw [threeTipMutationKernel_cherry π hπ hs hθ hu, h01]
  · change (∑ b, threeTipMutationKernel π θ (u, v) {(a,b,c)}) = _
    rw [threeTipMutationKernel_outgroup π hπ hs hθ hu hv, h02]
  · change (∑ a, threeTipMutationKernel π θ (u, v) {(a,b,c)}) = _
    rw [threeTipMutationKernel_outgroup_second π hπ hs hθ hu hv, h02, hout]

end Rhone.Coalescent.SmcPrime
