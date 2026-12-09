/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFixationTime

/-! # Pathwise absorption into a fixed-allele face -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem marginal_map_subtype_of_support
    (hP : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex KA KB) (t : ℝ≥0) :
    (twoLocusMarginal P t).map Subtype.val = P.map (fun w => w t) := by
  have hEmb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  rw [twoLocusMarginal, hEmb.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem ((ae_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable isCompact_gameteSimplex.isClosed.measurableSet).2
    (hP.mono fun w hw => hw t))

private theorem measurableSet_path_mem_forall (F : Set (Fin KA × Fin KB → ℝ)) (hF : IsClosed F) :
    MeasurableSet {w : C(ℝ≥0, Fin KA × Fin KB → ℝ) | ∀ t, w t ∈ F} := by
  rw [Set.ofPred_forall]
  exact (isClosed_iInter fun t => hF.preimage (continuous_eval_const t)).measurableSet

private theorem IsTwoLocusProcessLaw.closedFace_absorbing_from_time
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (F : Set (gameteSimplex KA KB)) (hF : IsClosed F)
    (hInvariant : ∀ x ∈ F, ∀ t : ℝ≥0, ∀ᵐ y ∂twoLocusMarginal (κ x) t, y ∈ F) (s : ℝ≥0) :
    ∀ᵐ w ∂P, w s ∈ Subtype.val '' F → ∀ t : ℝ≥0, w (s + t) ∈ Subtype.val '' F := by
  let Ω := C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let B : Set (Fin KA × Fin KB → ℝ) := Subtype.val '' F
  have hB : IsClosed B := (hF.isCompact.image continuous_subtype_val).isClosed
  have hAlways (x : gameteSimplex KA KB) (hx : x ∈ F) : ∀ᵐ w ∂κ x, ∀ t, w t ∈ B := by
    have htime (t : ℝ≥0) : ∀ᵐ w ∂κ x, w t ∈ B := by
      apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable hB.measurableSet).1
      rw [← marginal_map_subtype_of_support (hκ x).mem t]
      exact (ae_map_iff measurable_subtype_coe.aemeasurable hB.measurableSet).2
        ((hInvariant x hx t).mono fun y hy => mem_image_of_mem Subtype.val hy)
    let d := TopologicalSpace.denseSeq (ℝ≥0)
    have hdense := TopologicalSpace.denseRange_denseSeq (ℝ≥0)
    filter_upwards [ae_all_iff.2 (fun n => htime (d n))] with w hw t
    have hsub : range d ⊆ w ⁻¹' B := Set.range_subset_iff.mpr hw
    have hsup := closure_minimal hsub (hB.preimage w.continuous)
    rw [hdense.closure_eq] at hsup
    exact hsup (mem_univ t)
  have hRow (x : gameteSimplex KA KB) : ∀ᵐ w ∂κ x, w 0 ∈ B → ∀ t, w t ∈ B := by
    by_cases hx : x ∈ F
    · exact (hAlways x hx).mono fun _ hw _ => hw
    · have hxB : x.val ∉ B := fun ⟨y, hy, he⟩ => hx (Subtype.ext he ▸ hy)
      have hw0 : ∀ᵐ w ∂κ x, w 0 ∈ Bᶜ := by
        apply (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable hB.measurableSet.compl).1
        rw [(hκ x).initial, Measure.map_dirac' measurable_subtype_coe]
        exact (ae_dirac_iff hB.measurableSet.compl).2 hxB
      exact hw0.mono fun _ hw h0 => (hw h0).elim
  have hEvent : MeasurableSet {w : Ω | w 0 ∈ B → ∀ t, w t ∈ B} := by
    have hset : {w : Ω | w 0 ∈ B → ∀ t, w t ∈ B} =
        {w : Ω | w 0 ∈ B}ᶜ ∪ {w : Ω | ∀ t, w t ∈ B} := by
      ext w
      simp [imp_iff_not_or]
    rw [hset]
    exact ((hB.preimage (continuous_eval_const 0)).measurableSet.compl).union
      (measurableSet_path_mem_forall B hB)
  have hS : Measurable (twoLocusShift (KA := KA) (KB := KB) s) :=
    (ContinuousMap.continuous_precomp _).measurable
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure (twoLocusMarginal P s) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
    rw [marginal_map_subtype_of_support hP.mem s]
    exact (Measure.isProbabilityMeasure_map_iff
      (ContinuousMap.measurable_eval s).aemeasurable).2 inferInstance
  have hEq := (hP.shift s).unique (IsTwoLocusProcessLaw.of_pathKernel κ hκ)
  have hAE : ∀ᵐ w ∂P.map (twoLocusShift s), w 0 ∈ B → ∀ t, w t ∈ B := by
    rw [hEq]
    exact Measure.ae_comp_of_ae_ae hEvent (Eventually.of_forall hRow)
  have hpull := (ae_map_iff hS.aemeasurable hEvent).1 hAE
  filter_upwards [hpull] with w hw
  change w (s + 0) ∈ B → ∀ t : ℝ≥0, w (s + t) ∈ B at hw
  rw [add_zero] at hw
  exact hw

theorem IsTwoLocusProcessLaw.fixedAFace_absorbing_from_time_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπB : ∑ j, πB j = 1) (s : ℝ≥0) (a : Fin KA) :
    ∀ᵐ w ∂P, w s ∈ Subtype.val '' twoLocusFixedAFace a →
      ∀ t : ℝ≥0, w (s + t) ∈ Subtype.val '' twoLocusFixedAFace a :=
  hP.closedFace_absorbing_from_time κ hκ _ (isClosed_twoLocusFixedAFace a)
    (fun x hx t => (hκ x).marginal_fixedAFace_ae_of_zero_mutation hπB a
      ((ae_dirac_iff (isClosed_twoLocusFixedAFace a).measurableSet).2 hx) t) s

theorem IsTwoLocusProcessLaw.fixedBFace_absorbing_from_time_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) (s : ℝ≥0) (b : Fin KB) :
    ∀ᵐ w ∂P, w s ∈ Subtype.val '' twoLocusFixedBFace b →
      ∀ t : ℝ≥0, w (s + t) ∈ Subtype.val '' twoLocusFixedBFace b :=
  hP.closedFace_absorbing_from_time κ hκ _ (isClosed_twoLocusFixedBFace b)
    (fun x hx t => (hκ x).marginal_fixedBFace_ae_of_zero_mutation hπA b
      ((ae_dirac_iff (isClosed_twoLocusFixedBFace b).measurableSet).2 hx) t) s

private theorem exists_small_positive_of_no_unit_frequency {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1)
    (hnone : ∀ i, v i ≠ 1) : ∃ i, v i ∈ Ioc (0 : ℝ) (1 / 2) := by
  classical
  by_contra! h
  have hpos : ∃ a, 0 < v a := by
    by_contra! ht
    have hz (i : ι) : v i = 0 := le_antisymm (ht i) (hv i)
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at hsum
  obtain ⟨a, ha⟩ := hpos
  have hhalf (i : ι) (hi : 0 < v i) : (1 / 2 : ℝ) < v i :=
    lt_of_not_ge fun hle => h i ⟨hi, hle⟩
  have hrest (j : ι) (hj : j ≠ a) : v j = 0 := by
    by_contra hn
    have hjpos := lt_of_le_of_ne (hv j) (fun he => hn he.symm)
    have htwo : v a + v j ≤ 1 := by
      have hs := Finset.sum_erase_add (s := (Finset.univ : Finset ι)) v (Finset.mem_univ a)
      rw [hsum] at hs
      have hj' := Finset.single_le_sum (s := (Finset.univ : Finset ι).erase a) (f := v)
        (fun k _ => hv k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      linarith only [hs, hj']
    linarith only [hhalf a ha, hhalf j hjpos, htwo]
  apply hnone a
  rwa [Finset.sum_eq_single a (fun j _ hj => hrest j hj)
    (fun hn => (hn (Finset.mem_univ a)).elim)] at hsum

private theorem eval_margA_eq_one_mem_fixedAFace
    (x : gameteSimplex KA KB) (a : Fin KA) (ha : eval x.val (margA (KB := KB) a) = 1) :
    x ∈ twoLocusFixedAFace a := by
  classical
  let v (i : Fin KA) := eval x.val (margA (KB := KB) i)
  have hv : ∑ i, v i = 1 := sum_eval_margA x.property.2
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin KA))) v (Finset.mem_univ a)
  have ha' : v a = 1 := ha
  rw [ha', hv] at hs
  have hz : ∑ k ∈ (Finset.univ : Finset (Fin KA)).erase a, v k = 0 := by linarith only [hs]
  intro i hi j
  have hvi := Finset.single_le_sum (s := (Finset.univ : Finset (Fin KA)).erase a) (f := v)
    (fun k _ => (eval_margA_mem_unitInterval x k).1) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hcoord : x.val (i, j) ≤ v i := by
    simpa only [v, margA, map_sum, eval_X] using
      Finset.single_le_sum (f := fun k => x.val (i, k))
        (fun k _ => x.property.1 (i, k)) (Finset.mem_univ j)
  exact le_antisymm (hcoord.trans (hz ▸ hvi)) (x.property.1 _)

private theorem eval_margB_eq_one_mem_fixedBFace
    (x : gameteSimplex KA KB) (a : Fin KB) (ha : eval x.val (margB (KA := KA) a) = 1) :
    x ∈ twoLocusFixedBFace a := by
  classical
  let v (i : Fin KB) := eval x.val (margB (KA := KA) i)
  have hv : ∑ i, v i = 1 := sum_eval_margB x.property.2
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin KB))) v (Finset.mem_univ a)
  have ha' : v a = 1 := ha
  rw [ha', hv] at hs
  have hz : ∑ k ∈ (Finset.univ : Finset (Fin KB)).erase a, v k = 0 := by linarith only [hs]
  intro i hi j
  have hvi := Finset.single_le_sum (s := (Finset.univ : Finset (Fin KB)).erase a) (f := v)
    (fun k _ => (eval_margB_mem_unitInterval x k).1) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hcoord : x.val (j, i) ≤ v i := by
    simpa only [v, margB, map_sum, eval_X] using
      Finset.single_le_sum (f := fun k => x.val (k, i))
        (fun k _ => x.property.1 (k, i)) (Finset.mem_univ j)
  exact le_antisymm (hcoord.trans (hz ▸ hvi)) (x.property.1 _)

private theorem measure_unfixed_le_of_rareOccupation
    {ι : Type*} [Fintype ι]
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (F : ι → Set (Fin KA × Fin KB → ℝ)) (hF : ∀ i, IsClosed (F i))
    (hstay : ∀ (s : ℝ≥0) i, ∀ᵐ w ∂P, w s ∈ F i → ∀ t : ℝ≥0, w (s + t) ∈ F i)
    (q : ι → MvPolynomial (Fin KA × Fin KB) ℝ)
    (hcover : ∀ x : gameteSimplex KA KB,
      x.val ∉ (⋃ i, F i) → ∃ i, eval x.val (q i) ∈ Ioc (0 : ℝ) (1 / 2))
    (R : ℝ≥0∞) (hR : ∀ (T : ℝ≥0) i, twoLocusTimeOccupation P T
      {z | eval (z.2 z.1.toNNReal) (q i) ∈ Ioc (0 : ℝ) (1 / 2)} ≤ R) (t : ℝ≥0) :
    (t : ℝ≥0∞) * P {w | w t ∉ (⋃ i, F i)} ≤ (Fintype.card ι : ℝ≥0∞) * R := by
  let A := ⋃ i, F i
  let U (s : ℝ≥0) : Set C(ℝ≥0, Fin KA × Fin KB → ℝ) := {w | w s ∉ A}
  let M := twoLocusTimeOccupation P t
  let D : Set (ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ)) := {z | z.2 z.1.toNNReal ∉ A}
  have hA : MeasurableSet A := MeasurableSet.iUnion fun i => (hF i).measurableSet
  have hEval : Continuous
      (fun z : ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ) => z.2 z.1.toNNReal) :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  have hD : MeasurableSet D := hA.compl.preimage hEval.measurable
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hmono (s : ℝ≥0) (hst : s ≤ t) : P (U t) ≤ P (U s) := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.2 (hstay s)] with w hw hwt
    intro hws
    obtain ⟨i, hi⟩ := mem_iUnion.1 hws
    apply hwt
    apply mem_iUnion.2
    exact ⟨i, by simpa only [add_tsub_cancel_of_le hst] using hw i hi (t - s)⟩
  have hlower : (t : ℝ≥0∞) * P (U t) ≤ M D := by
    change _ ≤ ((volume.restrict (Ioc 0 (t : ℝ))).prod P) D
    rw [Measure.prod_apply hD]
    calc
      _ = ∫⁻ _ : ℝ, P (U t) ∂(volume.restrict (Ioc 0 (t : ℝ))) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ))
          (b := (t : ℝ)))] with u hu
        exact hmono u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  let S (i : ι) : Set (ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ)) :=
    {z | eval (z.2 z.1.toNNReal) (q i) ∈ Ioc (0 : ℝ) (1 / 2)}
  have hsub : D ≤ᵐ[M] ⋃ i, S i := by
    have hs : ∀ᵐ z ∂M, ∀ u, z.2 u ∈ gameteSimplex KA KB :=
      (Measure.quasiMeasurePreserving_snd).ae hP.mem
    filter_upwards [hs] with z hz hD'
    exact mem_iUnion.2 (hcover ⟨z.2 z.1.toNNReal, hz _⟩ hD')
  refine hlower.trans ((measure_mono_ae hsub).trans ((measure_iUnion_le S).trans ?_))
  rw [tsum_fintype, ← nsmul_eq_mul]
  calc
    _ ≤ ∑ _ : ι, R := Finset.sum_le_sum fun i _ => hR t i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ]

private theorem eventually_forever_mem_face_of_unfixed_bound
    {ι : Type*} [Countable ι] [IsProbabilityMeasure P]
    (F : ι → Set (Fin KA × Fin KB → ℝ))
    (hstay : ∀ (s : ℝ≥0) i, ∀ᵐ w ∂P, w s ∈ F i → ∀ t : ℝ≥0, w (s + t) ∈ F i)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hbound : ∀ t : ℝ≥0, (t : ℝ≥0∞) * P {w | w t ∉ (⋃ i, F i)} ≤ K) :
    ∀ᵐ w ∂P, ∃ (s : ℕ) (i : ι), ∀ t : ℝ≥0, w ((s : ℝ≥0) + t) ∈ F i := by
  let U : Set C(ℝ≥0, Fin KA × Fin KB → ℝ) := {w | ∀ n : ℕ, w (n : ℝ≥0) ∉ (⋃ i, F i)}
  have hU : P U = 0 := by
    by_contra hn
    have hpos : 0 < (P U).toReal := ENNReal.toReal_pos hn (measure_ne_top _ _)
    obtain ⟨n, hn'⟩ := exists_nat_gt (K.toReal / (P U).toReal)
    have hsub : U ⊆ {w | w (n : ℝ≥0) ∉ (⋃ i, F i)} := by
      intro w hw
      exact (show ∀ k : ℕ, w (k : ℝ≥0) ∉ (⋃ i, F i) from hw) n
    have h : (n : ℝ≥0∞) * P U ≤ K :=
      (mul_le_mul_right (measure_mono hsub) _).trans (hbound (n : ℝ≥0))
    have hh := ENNReal.toReal_mono hK h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
    exact (not_lt_of_ge hh) ((div_lt_iff₀ hpos).1 hn')
  have hExist : ∀ᵐ w ∂P, ∃ n : ℕ, w (n : ℝ≥0) ∈ (⋃ i, F i) := by
    have h : ∀ᵐ w ∂P, w ∉ U := by
      apply ae_iff.mpr
      have he : {w | ¬ w ∉ U} = U := by
        ext w
        simp
      rwa [he]
    filter_upwards [h] with w hw
    simpa only [U, mem_ofPred_eq, not_forall, not_not] using hw
  have hStay : ∀ᵐ w ∂P, ∀ (n : ℕ) i,
      w (n : ℝ≥0) ∈ F i → ∀ t : ℝ≥0, w ((n : ℝ≥0) + t) ∈ F i :=
    ae_all_iff.2 fun n => ae_all_iff.2 (hstay (n : ℝ≥0))
  filter_upwards [hExist, hStay] with w hw hs
  obtain ⟨n, hn⟩ := hw
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  exact ⟨n, i, hs n i hi⟩

theorem IsTwoLocusProcessLaw.time_mul_unfixedA_mass_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπB : ∑ j, πB j = 1) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2) (t : ℝ≥0) :
    (t : ℝ≥0∞) * P {w | w t ∉ (⋃ a : Fin KA, Subtype.val '' twoLocusFixedAFace a)} ≤
      (KA : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  simpa only [Fintype.card_fin] using
    measure_unfixed_le_of_rareOccupation hP
      (fun a : Fin KA => Subtype.val '' twoLocusFixedAFace a)
      (fun a => ((isClosed_twoLocusFixedAFace a).isCompact.image continuous_subtype_val).isClosed)
      (hP.fixedAFace_absorbing_from_time_of_zero_mutation κ hκ hπB) (margA (KB := KB))
      (fun x hx => exists_small_positive_of_no_unit_frequency
        (fun i => eval x.val (margA (KB := KB) i))
        (fun i => (eval_margA_mem_unitInterval x i).1) (sum_eval_margA x.property.2)
        (fun i hi => hx (mem_iUnion.2 ⟨i,
          mem_image_of_mem Subtype.val (eval_margA_eq_one_mem_fixedAFace x i hi)⟩)))
      _ (fun s a => hP.rare_locusA_allele_occupation_le_of_zero_mutation hπB a n hn s.2) t

theorem IsTwoLocusProcessLaw.eventually_forever_fixedA_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∃ (s : ℕ) (a : Fin KA), ∀ t : ℝ≥0,
      w ((s : ℝ≥0) + t) ∈ Subtype.val '' twoLocusFixedAFace a := by
  obtain ⟨κ, hMarkov, hκ⟩ :=
    twoLocus_processPathKernel_exists le_rfl hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |σ|)
  have hn' : |σ| ≤ (n + 1 : ℝ) / 2 := by linarith
  apply eventually_forever_mem_face_of_unfixed_bound _
    (hP.fixedAFace_absorbing_from_time_of_zero_mutation κ hκ hπB) _
    (hP.time_mul_unfixedA_mass_le_of_zero_mutation κ hκ hπB n hn')
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

theorem IsTwoLocusProcessLaw.time_mul_unfixedB_mass_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2) (t : ℝ≥0) :
    (t : ℝ≥0∞) * P {w | w t ∉ (⋃ a : Fin KB, Subtype.val '' twoLocusFixedBFace a)} ≤
      (KB : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  simpa only [Fintype.card_fin] using
    measure_unfixed_le_of_rareOccupation hP
      (fun a : Fin KB => Subtype.val '' twoLocusFixedBFace a)
      (fun a => ((isClosed_twoLocusFixedBFace a).isCompact.image continuous_subtype_val).isClosed)
      (hP.fixedBFace_absorbing_from_time_of_zero_mutation κ hκ hπA) (margB (KA := KA))
      (fun x hx => exists_small_positive_of_no_unit_frequency
        (fun i => eval x.val (margB (KA := KA) i))
        (fun i => (eval_margB_mem_unitInterval x i).1) (sum_eval_margB x.property.2)
        (fun i hi => hx (mem_iUnion.2 ⟨i,
          mem_image_of_mem Subtype.val (eval_margB_eq_one_mem_fixedBFace x i hi)⟩)))
      _ (fun s a => hP.rare_locusB_allele_occupation_le_of_zero_mutation hπA a n hn s.2) t

theorem IsTwoLocusProcessLaw.eventually_forever_fixedB_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 ≤ θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∃ (s : ℕ) (a : Fin KB), ∀ t : ℝ≥0,
      w ((s : ℝ≥0) + t) ∈ Subtype.val '' twoLocusFixedBFace a := by
  obtain ⟨κ, hMarkov, hκ⟩ :=
    twoLocus_processPathKernel_exists hθA le_rfl hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |σ|)
  have hn' : |σ| ≤ (n + 1 : ℝ) / 2 := by linarith
  apply eventually_forever_mem_face_of_unfixed_bound _
    (hP.fixedBFace_absorbing_from_time_of_zero_mutation κ hκ hπA) _
    (hP.time_mul_unfixedB_mass_le_of_zero_mutation κ hκ hπA n hn')
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

end Rhone.Coalescent
