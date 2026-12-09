/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationOccupation
public import Rhone.Coalescent.TwoLocus.ZeroMutationFaces
public import Rhone.Diffusion.Boundary.FirstBoundaryTime

/-! # Uniform first-fixation time bounds at zero mutation -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

noncomputable def twoLocusSquaredFrequencyPath {ι : Type*} [Fintype ι]
    (q : ι → MvPolynomial (Fin KA × Fin KB) ℝ) (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => ∑ i, (eval (w t) (q i)) ^ 2,
    continuous_finsetSum _ fun i _ =>
      ((MvPolynomial.continuous_eval (q i)).comp w.continuous).pow _⟩

private theorem continuous_twoLocusSquaredFrequencyPath {ι : Type*} [Fintype ι]
    (q : ι → MvPolynomial (Fin KA × Fin KB) ℝ) :
    Continuous (twoLocusSquaredFrequencyPath q) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (q i)).comp continuous_eval).pow _

noncomputable def twoLocusAFixationTime (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) : ℝ≥0∞ :=
  wfFirstBoundaryTime (twoLocusSquaredFrequencyPath (margA (KB := KB)) w)

noncomputable def twoLocusBFixationTime (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) : ℝ≥0∞ :=
  wfFirstBoundaryTime (twoLocusSquaredFrequencyPath (margB (KA := KA)) w)

theorem measurable_twoLocusAFixationTime :
    Measurable (twoLocusAFixationTime (KA := KA) (KB := KB)) :=
  measurable_wfFirstBoundaryTime.comp
    (continuous_twoLocusSquaredFrequencyPath (margA (KB := KB))).measurable

theorem measurable_twoLocusBFixationTime :
    Measurable (twoLocusBFixationTime (KA := KA) (KB := KB)) :=
  measurable_wfFirstBoundaryTime.comp
    (continuous_twoLocusSquaredFrequencyPath (margB (KA := KA))).measurable

private theorem exists_pos_frequency {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (h₁ : ∑ i, v i = 1) : ∃ i, 0 < v i := by
  by_contra! h
  have hz (i : ι) : v i = 0 := le_antisymm (h i) (hv i)
  simp only [hz, sum_const_zero, zero_ne_one] at h₁

private theorem frequency_rest_eq_zero {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (h₁ : ∑ i, v i = 1) {a : ι}
    (ha : v a = 1) {j : ι} (hj : j ≠ a) : v j = 0 := by
  classical
  have hs := sum_erase_add (s := (univ : Finset ι)) v (mem_univ a)
  rw [ha, h₁] at hs
  have hz : ∑ k ∈ (univ : Finset ι).erase a, v k = 0 := by linarith only [hs]
  have hj' := single_le_sum (s := (univ : Finset ι).erase a) (f := v) (fun k _ => hv k)
    (mem_erase.mpr ⟨hj, mem_univ j⟩)
  exact le_antisymm (hz ▸ hj') (hv j)

private theorem sum_sq_eq_one_iff_exists_frequency_one {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (h₁ : ∑ i, v i = 1) :
    (∑ i, v i ^ 2) = 1 ↔ ∃ i, v i = 1 := by
  classical
  constructor
  · intro hs
    by_contra! h
    obtain ⟨a, ha⟩ := exists_pos_frequency v (fun i => (hv i).1) h₁
    have hlt : v a < 1 := lt_of_le_of_ne (hv a).2 (h a)
    have hle (i : ι) : v i ^ 2 ≤ v i := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right (hv i).2 (hv i).1
    have hstrict : v a ^ 2 < v a := by
      simpa only [pow_two, one_mul] using mul_lt_mul_of_pos_right hlt ha
    have hh : (∑ i, v i ^ 2) < ∑ i, v i :=
      sum_lt_sum (fun i _ => hle i) ⟨a, mem_univ a, hstrict⟩
    rw [hs, h₁] at hh
    exact (lt_irrefl _ hh)
  · rintro ⟨a, ha⟩
    rw [sum_eq_single a, ha, one_pow]
    · intro j _ hj
      rw [frequency_rest_eq_zero v (fun i => (hv i).1) h₁ ha hj, zero_pow (by norm_num)]
    · simp

private theorem squaredFrequencyFirstBoundary_le_iff
    {ι : Type*} [Fintype ι] (q : ι → MvPolynomial (Fin KA × Fin KB) ℝ)
    (w : C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hw : ∀ t, w t ∈ gameteSimplex KA KB)
    (hunit : ∀ (x : gameteSimplex KA KB) i, eval x.val (q i) ∈ Icc (0 : ℝ) 1)
    (hsum : ∀ x : gameteSimplex KA KB, ∑ i, eval x.val (q i) = 1) (T : ℝ≥0) :
    wfFirstBoundaryTime (twoLocusSquaredFrequencyPath q w) ≤ (T : ℝ≥0∞) ↔
      ∃ t ≤ T, ∃ i, eval (w t) (q i) = 1 := by
  rw [wfFirstBoundaryTime_le_iff]
  have hOne (t : ℝ≥0) : twoLocusSquaredFrequencyPath q w t = 1 ↔
      ∃ i, eval (w t) (q i) = 1 :=
    sum_sq_eq_one_iff_exists_frequency_one _ (hunit ⟨w t, hw t⟩) (hsum ⟨w t, hw t⟩)
  constructor
  · rintro (⟨t, _, hzero⟩ | ⟨t, ht, hfreq⟩)
    · obtain ⟨i, hi⟩ := exists_pos_frequency (fun i => eval (w t) (q i))
        (fun i => (hunit ⟨w t, hw t⟩ i).1) (hsum ⟨w t, hw t⟩)
      have hle : (eval (w t) (q i)) ^ 2 ≤ ∑ j, (eval (w t) (q j)) ^ 2 :=
        single_le_sum (f := fun j => eval (w t) (q j) ^ 2)
          (fun j _ => sq_nonneg (eval (w t) (q j))) (mem_univ i)
      change (∑ j, (eval (w t) (q j)) ^ 2) = 0 at hzero
      rw [hzero] at hle
      exact ((not_le_of_gt (pow_pos hi 2)) hle).elim
    · exact ⟨t, ht, (hOne t).1 hfreq⟩
  · rintro ⟨t, ht, hfreq⟩
    exact Or.inr ⟨t, ht, (hOne t).2 hfreq⟩

theorem twoLocusAFixationTime_le_iff
    (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hw : ∀ t, w t ∈ gameteSimplex KA KB) (T : ℝ≥0) :
    twoLocusAFixationTime w ≤ (T : ℝ≥0∞) ↔
      ∃ t ≤ T, ∃ a, eval (w t) (margA (KB := KB) a) = 1 :=
  squaredFrequencyFirstBoundary_le_iff (margA (KB := KB)) w hw
    eval_margA_mem_unitInterval (fun x => sum_eval_margA x.property.2) T

theorem twoLocusBFixationTime_le_iff
    (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hw : ∀ t, w t ∈ gameteSimplex KA KB) (T : ℝ≥0) :
    twoLocusBFixationTime w ≤ (T : ℝ≥0∞) ↔
      ∃ t ≤ T, ∃ b, eval (w t) (margB (KA := KA) b) = 1 :=
  squaredFrequencyFirstBoundary_le_iff (margB (KA := KA)) w hw
    eval_margB_mem_unitInterval (fun x => sum_eval_margB x.property.2) T

private theorem exists_rare_frequency_of_sum_sq_ne_one {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (h₁ : ∑ i, v i = 1)
    (h₂ : (∑ i, v i ^ 2) ≠ 1) : ∃ i, v i ∈ Ioc (0 : ℝ) (1 / 2) := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := exists_pos_frequency v (fun i => (hv i).1) h₁
  have hmore (i : ι) (hi : 0 < v i) : 1 / 2 < v i :=
    lt_of_not_ge (fun hle => h i ⟨hi, hle⟩)
  have hrest (j : ι) (hj : j ≠ a) : v j = 0 := by
    by_contra hn
    have hjpos := lt_of_le_of_ne (hv j).1 (fun hzero => hn hzero.symm)
    have htwo : v a + v j ≤ 1 := by
      have hs := sum_erase_add (s := (univ : Finset ι)) v (mem_univ a)
      rw [h₁] at hs
      have hj' := single_le_sum (s := (univ : Finset ι).erase a) (f := v)
        (fun k _ => (hv k).1) (mem_erase.mpr ⟨hj, mem_univ j⟩)
      linarith only [hs, hj']
    linarith only [hmore a ha, hmore j hjpos, htwo]
  have hv₁ : v a = 1 := by
    rwa [sum_eq_single a (fun j _ hj => hrest j hj) (fun hn => (hn (mem_univ a)).elim)] at h₁
  exact h₂ ((sum_sq_eq_one_iff_exists_frequency_one v hv h₁).2 ⟨a, hv₁⟩)

private theorem volume_restrict_pos_time_lt
    (a : ℝ≥0∞) : (volume.restrict (Ioi (0 : ℝ))) {u | ENNReal.ofReal u < a} = a := by
  have hM : MeasurableSet {u : ℝ | ENNReal.ofReal u < a} :=
    measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const
  rw [Measure.restrict_apply hM]
  by_cases ha : a = ∞
  · subst a
    simp [ENNReal.ofReal_lt_top]
  · lift a to ℝ≥0 using ha with b
    have hS : {u : ℝ | ENNReal.ofReal u < (b : ℝ≥0∞)} ∩ Ioi 0 = Ioo 0 (b : ℝ) := by
      ext u
      constructor
      · rintro ⟨hu, hpos⟩
        exact ⟨hpos, (ENNReal.ofReal_lt_coe_iff hpos.le).1 hu⟩
      · rintro ⟨hpos, hu⟩
        exact ⟨(ENNReal.ofReal_lt_coe_iff hpos.le).2 hu, hpos⟩
    rw [hS, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

private theorem occupation_forever_le_of_finite
    [IsProbabilityMeasure P] (S : Set (ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ))) (hS : MeasurableSet S)
    (R : ℝ≥0∞) (hR : ∀ n : ℕ, twoLocusTimeOccupation P (n : ℝ) S ≤ R) :
    ((volume.restrict (Ioi (0 : ℝ))).prod P) S ≤ R := by
  let E (n : ℕ) := S ∩ (Ioc (0 : ℝ) (n : ℝ) ×ˢ (univ : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)))
  have hmono : Monotone E := by
    intro i j hij
    exact inter_subset_inter_right _
      (prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)) Subset.rfl)
  have hUnion : (⋃ n, E n) = S ∩ (Ioi (0 : ℝ) ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨hn.1, hn.2.1.1, trivial⟩
    · rintro ⟨hz, ht, _⟩
      obtain ⟨n, hn⟩ := exists_nat_ge z.1
      exact mem_iUnion.2 ⟨n, hz, ⟨ht, hn⟩, trivial⟩
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hS, ← hUnion, hmono.measure_iUnion]
  apply iSup_le
  intro n
  have hn := hR n
  rw [twoLocusTimeOccupation, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hS] at hn
  exact hn

private theorem lintegral_squaredFrequencyFirstBoundary_le
    {ι : Type*} [Fintype ι]
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (q : ι → MvPolynomial (Fin KA × Fin KB) ℝ)
    (hunit : ∀ (x : gameteSimplex KA KB) i, eval x.val (q i) ∈ Icc (0 : ℝ) 1)
    (hsum : ∀ x : gameteSimplex KA KB, ∑ i, eval x.val (q i) = 1)
    (R : ℝ≥0∞)
    (hR : ∀ (n : ℕ) i, twoLocusTimeOccupation P (n : ℝ)
      {z | eval (z.2 z.1.toNNReal) (q i) ∈ Ioc (0 : ℝ) (1 / 2)} ≤ R) :
    (∫⁻ w, wfFirstBoundaryTime (twoLocusSquaredFrequencyPath q w) ∂P) ≤
      (Fintype.card ι : ℝ≥0∞) * R := by
  let E := ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let τ (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) := wfFirstBoundaryTime (twoLocusSquaredFrequencyPath q w)
  let M := (volume.restrict (Ioi (0 : ℝ))).prod P
  let x (z : E) := z.2 z.1.toNNReal
  let S (i : ι) : Set E := {z | eval (x z) (q i) ∈ Ioc (0 : ℝ) (1 / 2)}
  let D : Set E := {z | ENNReal.ofReal z.1 < τ z.2}
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hτ : Measurable τ := measurable_wfFirstBoundaryTime.comp
    (continuous_twoLocusSquaredFrequencyPath q).measurable
  have hD : MeasurableSet D := measurableSet_lt
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst) (hτ.comp measurable_snd)
  have hS (i : ι) : MeasurableSet (S i) := by
    have hx : Continuous x :=
      continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
    exact ((MvPolynomial.continuous_eval (q i)).comp hx).measurable measurableSet_Ioc
  have hsupport : ∀ᵐ z ∂M, x z ∈ gameteSimplex KA KB :=
    ((Measure.quasiMeasurePreserving_snd).ae hP.mem).mono fun z hz => hz _
  have hsub : D ≤ᵐ[M] (⋃ i, S i) := by
    filter_upwards [hsupport] with z hz hzD
    have hne : (∑ i, (eval (x z) (q i)) ^ 2) ≠ 1 := by
      intro he
      have hle : τ z.2 ≤ (z.1.toNNReal : ℝ≥0∞) :=
        (wfFirstBoundaryTime_le_iff (twoLocusSquaredFrequencyPath q z.2) z.1.toNNReal).2
          (Or.inr ⟨z.1.toNNReal, le_rfl, he⟩)
      exact (not_le_of_gt hzD) hle
    exact mem_iUnion.2 (exists_rare_frequency_of_sum_sq_ne_one (fun i => eval (x z) (q i))
      (hunit ⟨x z, hz⟩) (hsum ⟨x z, hz⟩) hne)
  have hInt : M D = ∫⁻ w, τ w ∂P := by
    rw [Measure.prod_apply_symm hD]
    exact lintegral_congr fun w => volume_restrict_pos_time_lt (τ w)
  rw [← hInt]
  calc
    _ ≤ M (⋃ i, S i) := measure_mono_ae hsub
    _ ≤ ∑' i, M (S i) := measure_iUnion_le S
    _ ≤ (Fintype.card ι : ℝ≥0∞) * R := by
      rw [tsum_fintype, ← nsmul_eq_mul]
      calc
        _ ≤ ∑ _ : ι, R := sum_le_sum fun i _ =>
          occupation_forever_le_of_finite (S i) (hS i) R (fun n => hR n i)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ]

theorem IsTwoLocusProcessLaw.lintegral_AFixationTime_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hπB : ∑ j, πB j = 1) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2) :
    (∫⁻ w, twoLocusAFixationTime w ∂P) ≤
      (KA : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  simpa only [twoLocusAFixationTime, Fintype.card_fin] using
    lintegral_squaredFrequencyFirstBoundary_le hP (margA (KB := KB))
      eval_margA_mem_unitInterval (fun x => sum_eval_margA x.property.2) _
      (fun m i => hP.rare_locusA_allele_occupation_le_of_zero_mutation hπB i n hn
        (T := (m : ℝ)) (Nat.cast_nonneg m))

theorem IsTwoLocusProcessLaw.lintegral_BFixationTime_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2) :
    (∫⁻ w, twoLocusBFixationTime w ∂P) ≤
      (KB : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  simpa only [twoLocusBFixationTime, Fintype.card_fin] using
    lintegral_squaredFrequencyFirstBoundary_le hP (margB (KA := KA))
      eval_margB_mem_unitInterval (fun x => sum_eval_margB x.property.2) _
      (fun m i => hP.rare_locusB_allele_occupation_le_of_zero_mutation hπA i n hn
        (T := (m : ℝ)) (Nat.cast_nonneg m))

theorem IsTwoLocusProcessLaw.eventually_A_fixed_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∃ (t : ℝ≥0) (a : Fin KA), eval (w t) (margA (KB := KB) a) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |σ|)
  have hn' : |σ| ≤ (n + 1 : ℝ) / 2 := by linarith
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (hP.lintegral_AFixationTime_le_of_zero_mutation hπB n hn')
  filter_upwards [hP.mem, ae_lt_top measurable_twoLocusAFixationTime hfin] with w hw ht
  let u := twoLocusAFixationTime w
  have hu : u ≠ ∞ := ht.ne
  lift u to ℝ≥0 using hu with t ht'
  obtain ⟨s, _, a, ha⟩ := (twoLocusAFixationTime_le_iff w hw t).1 (le_of_eq ht'.symm)
  exact ⟨s, a, ha⟩

theorem IsTwoLocusProcessLaw.eventually_B_fixed_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) :
    ∀ᵐ w ∂P, ∃ (t : ℝ≥0) (a : Fin KB), eval (w t) (margB (KA := KA) a) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |σ|)
  have hn' : |σ| ≤ (n + 1 : ℝ) / 2 := by linarith
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (hP.lintegral_BFixationTime_le_of_zero_mutation hπA n hn')
  filter_upwards [hP.mem, ae_lt_top measurable_twoLocusBFixationTime hfin] with w hw ht
  let u := twoLocusBFixationTime w
  have hu : u ≠ ∞ := ht.ne
  lift u to ℝ≥0 using hu with t ht'
  obtain ⟨s, _, a, ha⟩ := (twoLocusBFixationTime_le_iff w hw t).1 (le_of_eq ht'.symm)
  exact ⟨s, a, ha⟩

end Rhone.Coalescent
