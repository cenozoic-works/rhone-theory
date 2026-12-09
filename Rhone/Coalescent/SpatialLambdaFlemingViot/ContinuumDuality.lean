/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumHistory

/-!
# Finite-activity duality at Poisson times in continuous space

Source: barton_etheridge_veber2010_spatial, Definition 2.2, Thm 4.2. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]

abbrev AncestorState (L X : Type*) := Finset L × (L → X)

noncomputable def activeMarkMass (e : EventSpec X) (s : AncestorState L X)
    (A : Finset L) : ℝ :=
  if A ⊆ s.1 then (∏ i ∈ A, hit e (s.2 i)) * ∏ i ∈ s.1 \ A, (1 - hit e (s.2 i)) else 0

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem activeMarkMass_sum (e : EventSpec X) (s : AncestorState L X) :
    ∑ A : Finset L, activeMarkMass e s A = 1 := by
  simp only [activeMarkMass, ← Finset.mem_powerset, Finset.sum_ite_mem_eq]
  rw [← Finset.prod_add]
  simp

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype L] in
theorem activeMarkMass_nonneg (e : EventSpec X) (s : AncestorState L X) (A : Finset L) :
    0 ≤ activeMarkMass e s A := by
  unfold activeMarkMass
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hit_mem e (s.2 i)).1)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hit_mem e (s.2 i)).2)
  · exact le_rfl

theorem measurable_activeMarkMass :
    Measurable (Function.uncurry (fun q : EventSpec X × AncestorState L X ↦ activeMarkMass q.1 q.2)) := by
  apply measurable_from_prod_countable_left
  intro A
  have h (s : Finset L) : Measurable fun q : EventSpec X × (L → X) ↦ activeMarkMass q.1 (s, q.2) A := by
    have hh (i : L) := measurable_hit_comp (X := X)
      (measurable_fst : Measurable (Prod.fst : EventSpec X × (L → X) → EventSpec X))
      ((measurable_pi_apply (X := fun _ : L ↦ X) i).comp measurable_snd)
    by_cases hs : A ⊆ s
    · have hj (i : L) : Measurable fun q : EventSpec X × (L → X) ↦ 1 - hit q.1 (q.2 i) :=
        measurable_const.sub (hh i)
      simp only [activeMarkMass, hs, ite_true]
      exact (Finset.measurable_prod A (fun i _ ↦ hh i)).mul
        (Finset.measurable_prod (s \ A) (fun i _ ↦ hj i))
    · simp [activeMarkMass, hs]
  have hf : Measurable (fun q : (Finset L) × (EventSpec X × (L → X)) ↦
      activeMarkMass q.2.1 (q.1, q.2.2) A) := measurable_from_prod_countable_right h
  exact hf.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

noncomputable def ancestorNext (s : AncestorState L X) (z : X) (A : Finset L) :
    AncestorState L X :=
  if h : A.Nonempty then
    (insert h.choose (s.1 \ A), Function.update s.2 h.choose z)
  else s

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_ancestorNext :
    Measurable (fun q : AncestorState L X × (X × Finset L) ↦ ancestorNext q.1 q.2.1 q.2.2) := by
  have h : Measurable (fun q : (AncestorState L X × X) × Finset L ↦
      ancestorNext q.1.1 q.1.2 q.2) := by
    apply measurable_from_prod_countable_left
    intro A
    change Measurable fun q : AncestorState L X × X ↦ ancestorNext q.1 q.2 A
    by_cases ha : A.Nonempty
    · simp only [ancestorNext, dite_eq_left ha]
      apply Measurable.prodMk
      · exact (Measurable.of_discrete : Measurable (fun s : Finset L ↦ insert ha.choose (s \ A))).comp
          measurable_fst.fst
      · apply Measurable.of_eval
        intro i
        by_cases hi : i = ha.choose
        · subst i
          simpa using (measurable_snd : Measurable (Prod.snd : AncestorState L X × X → X))
        · simpa [Function.update_of_ne hi, Function.comp_def] using
            (measurable_pi_apply (X := fun _ : L ↦ X) i).comp measurable_fst.snd
    · simp only [ancestorNext, dite_eq_right ha]
      exact measurable_fst
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

noncomputable def activeMoment (p : X → ℝ) (s : AncestorState L X) : ℝ :=
  ∏ i ∈ s.1, p (s.2 i)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [DecidableEq L] in
theorem measurable_activeMoment (p : X → ℝ) (hp : Measurable p) :
    Measurable (activeMoment (L := L) p) := by
  apply measurable_from_prod_countable_right
  intro A
  exact Finset.measurable_prod A fun i _ ↦ hp.comp (measurable_pi_apply i)

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype L] [DecidableEq L] in
theorem activeMoment_nonneg (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (s : AncestorState L X) :
    0 ≤ activeMoment p s := Finset.prod_nonneg fun i _ ↦ hp (s.2 i)

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype L] in
private theorem moment_next (p : X → ℝ) (s : AncestorState L X) (z : X) (A : Finset L) :
    activeMoment p (ancestorNext s z A) =
      (∏ i ∈ s.1 \ A, p (s.2 i)) * (if A = ∅ then 1 else p z) := by
  by_cases h : A.Nonempty
  · have ha : A ≠ ∅ := nonempty_iff_ne_empty.mp h
    have hn : h.choose ∉ s.1 \ A := fun hm ↦ (mem_sdiff.mp hm).2 h.choose_spec
    simp only [ancestorNext, dite_eq_left h, activeMoment, ha, ite_false, prod_insert hn,
      Function.update_self]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have hh : i ≠ h.choose := fun he ↦ hn (he ▸ hi)
    rw [Function.update_of_ne hh]
  · have he : A = ∅ := by simpa using h
    subst A
    simp [ancestorNext, activeMoment]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype L] in
private theorem update_expand (p : X → ℝ) (e : EventSpec X) (s : AncestorState L X) (b : Bool) :
    activeMoment (update p e b) s =
      ∑ A ∈ s.1.powerset, (∏ i ∈ A, hit e (s.2 i)) *
        (∏ i ∈ s.1 \ A, (1 - hit e (s.2 i))) * (∏ i ∈ s.1 \ A, p (s.2 i)) *
          (if b then 1 else 0 : ℝ) ^ A.card := by
  unfold activeMoment update
  simp_rw [add_comm ((1 - hit e (s.2 _)) * p (s.2 _))]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro A _
  simp only [prod_mul_distrib, prod_const]
  ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem conditional_active_duality (p : X → ℝ) (e : EventSpec X) (s : AncestorState L X) (z : X) :
    p z * activeMoment (update p e true) s + (1 - p z) * activeMoment (update p e false) s =
      ∑ A : Finset L, activeMarkMass e s A * activeMoment p (ancestorNext s z A) := by
  simp only [update_expand, mul_sum, ← sum_add_distrib]
  simp only [activeMarkMass, ← Finset.mem_powerset, ite_mul, zero_mul, Finset.sum_ite_mem_eq]
  apply sum_congr rfl
  intro A _
  rw [moment_next]
  by_cases h : A = ∅
  · subst A
    simp
    ring
  · have hcard := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp [h, zero_pow hcard]
    ring

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

private theorem lintegral_finiteOutcome {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [Fintype D] [MeasurableSingletonClass D] (w : A → D → ℝ) (hw : Measurable (Function.uncurry w))
    (a : A) {f : D → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ i, f i ∂finiteOutcomeKernel w a) = ∑ i, ENNReal.ofReal (w a i) * f i := by
  rw [finiteOutcomeKernel, Kernel.lintegral_withDensity _ hw.ennreal_ofReal _ hf,
    Kernel.const_apply, lintegral_count, tsum_fintype]

noncomputable def activeMarksKernel : Kernel (EventSpec X × AncestorState L X) (Finset L) :=
  finiteOutcomeKernel (fun q ↦ activeMarkMass q.1 q.2)

instance activeMarksKernel_isMarkov :
    IsMarkovKernel (activeMarksKernel (X := X) (L := L)) :=
  finiteOutcomeKernel_isMarkov _ measurable_activeMarkMass
    (fun q ↦ activeMarkMass_nonneg q.1 q.2) (fun q ↦ activeMarkMass_sum q.1 q.2)

noncomputable def eventAncestorStep : Kernel (EventSpec X × AncestorState L X) (AncestorState L X) :=
  (Kernel.id.prod (((parentKernel μ).comap Prod.fst measurable_fst).prod activeMarksKernel)).map
    (fun q ↦ ancestorNext q.1.2 q.2.1 q.2.2)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_eventAncestorMap :
    Measurable (fun q : (EventSpec X × AncestorState L X) × (X × Finset L) ↦
      ancestorNext q.1.2 q.2.1 q.2.2) :=
  measurable_ancestorNext.comp (measurable_fst.snd.prodMk measurable_snd)

instance eventAncestorStep_isMarkov :
    IsMarkovKernel (eventAncestorStep (X := X) (L := L) μ) :=
  Kernel.IsMarkovKernel.map _ measurable_eventAncestorMap

noncomputable def ancestorStep : Kernel (AncestorState L X) (AncestorState L X) :=
  eventAncestorStep μ ∘ₖ ((Kernel.const (AncestorState L X) ν).prod Kernel.id)

instance ancestorStep_isMarkov : IsMarkovKernel (ancestorStep (X := X) (L := L) μ ν) := by
  unfold ancestorStep
  infer_instance

theorem lintegral_ancestorStep (s : AncestorState L X) {f : AncestorState L X → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z ∂ancestorStep μ ν s) =
      ∫⁻ e, ∫⁻ z, ∑ A : Finset L, ENNReal.ofReal (activeMarkMass e s A) * f (ancestorNext s z A)
        ∂parentKernel μ e ∂ν := by
  rw [ancestorStep, Kernel.lintegral_comp _ _ _ hf,
    Kernel.lintegral_prod_id hf.lintegral_kernel _ _, Kernel.const_apply]
  apply lintegral_congr
  intro e
  have hmp : Measurable (fun q : (EventSpec X × AncestorState L X) × (X × Finset L) ↦
      f (ancestorNext q.1.2 q.2.1 q.2.2)) := hf.comp measurable_eventAncestorMap
  rw [eventAncestorStep, Kernel.lintegral_map _ measurable_eventAncestorMap _ hf,
    Kernel.lintegral_id_prod hmp _ _]
  have hm : Measurable fun q : X × Finset L ↦ f (ancestorNext s q.1 q.2) :=
    hf.comp (measurable_ancestorNext.comp measurable_prodMk_left)
  rw [Kernel.lintegral_prod _ _ _ hm, Kernel.comap_apply]
  apply lintegral_congr
  intro z
  exact lintegral_finiteOutcome _ measurable_activeMarkMass (e, s) (hm.comp measurable_prodMk_left)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_appendTrace (n : ℕ) :
    Measurable (fun q : Trace X n × ((EventSpec X × X) × Bool) ↦
      (Fin.snoc (α := fun _ ↦ EventSpec X × Bool) q.1 (q.2.1.1, q.2.2) : Trace X (n + 1))) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd.fst.fst.prodMk measurable_snd.snd :
      Measurable fun q : Trace X n × ((EventSpec X × X) × Bool) ↦ (q.2.1.1, q.2.2))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply (X := fun _ ↦ EventSpec X × Bool) j).comp
        (measurable_fst : Measurable (Prod.fst : Trace X n × ((EventSpec X × X) × Bool) → Trace X n))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem traceProfile_snoc (p : X → ℝ) (n : ℕ) (h : Trace X n)
    (e : EventSpec X) (b : Bool) (x : X) :
    traceProfile p (n + 1) (Fin.snoc h (e,b)) x = update (traceProfile p n h) e b x := by
  rw [traceProfile]
  simp only [Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]

omit [DecidableEq L] in
private theorem measurable_traceMoment (p : X → ℝ) (hp : Measurable p) (n : ℕ) :
    Measurable (fun q : Trace X n × AncestorState L X ↦
      ENNReal.ofReal (activeMoment (traceProfile p n q.1) q.2)) := by
  have h (A : Finset L) : Measurable (fun q : Trace X n × (L → X) ↦
      ∏ i ∈ A, traceProfile p n q.1 (q.2 i)) := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_traceProfile p hp n).comp
      (measurable_fst.prodMk ((measurable_pi_apply (X := fun _ : L ↦ X) i).comp measurable_snd))
  have hh : Measurable (fun q : Finset L × (Trace X n × (L → X)) ↦
      ∏ i ∈ q.1, traceProfile p n q.2.1 (q.2.2 i)) := measurable_from_prod_countable_right h
  exact (hh.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).ennreal_ofReal

omit [DecidableEq L] in
private theorem measurable_traceMoment_left (p : X → ℝ) (hp : Measurable p)
    (n : ℕ) (s : AncestorState L X) :
    Measurable fun h : Trace X n ↦ ENNReal.ofReal (activeMoment (traceProfile p n h) s) :=
  (measurable_traceMoment p hp n).comp (measurable_id.prodMk measurable_const)

omit [DecidableEq L] in
private theorem measurable_traceMoment_right (p : X → ℝ) (hp : Measurable p)
    (n : ℕ) (h : Trace X n) :
    Measurable fun s : AncestorState L X ↦ ENNReal.ofReal (activeMoment (traceProfile p n h) s) :=
  (measurable_traceMoment p hp n).comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 400000 in
theorem lintegral_traceStep (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) (h : Trace X n)
    {F : Trace X (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ j, F j ∂traceStep μ ν p n h) =
      ∫⁻ e, ∫⁻ z, ∑ b : Bool, ENNReal.ofReal (traceAlleleMass p n (h,(e,z)) b) *
        F (Fin.snoc h (e,b)) ∂parentKernel μ e ∂ν := by
  let η : Kernel (Trace X n × (EventSpec X × X)) Bool :=
    finiteOutcomeKernel (traceAlleleMass p n)
  let _ : IsMarkovKernel η := traceAlleleKernel_isMarkov p hp hp01 n
  let app : Trace X n × ((EventSpec X × X) × Bool) → Trace X (n + 1) :=
    fun q ↦ Fin.snoc q.1 (q.2.1.1, q.2.2)
  have happ : Measurable app := measurable_appendTrace n
  let g : (EventSpec X × X) × Bool → ℝ≥0∞ := fun eb ↦ F (app (h, eb))
  have hg : Measurable g := (hF.comp happ).comp measurable_prodMk_left
  have hmg := hg.lintegral_kernel_prod_right'' (η := η) (a := h)
  change (∫⁻ j, F j ∂((Kernel.id.prod
    ((Kernel.const (Trace X n) (proposal μ ν)).compProd η)).map app) h) = _
  have hfa : Measurable (fun q : Trace X n × ((EventSpec X × X) × Bool) ↦ F (app q)) :=
    hF.comp happ
  rw [Kernel.lintegral_map _ happ _ hF, Kernel.lintegral_id_prod hfa _ _]
  change (∫⁻ eb, g eb ∂((Kernel.const (Trace X n) (proposal μ ν)).compProd η) h) = _
  rw [Kernel.lintegral_compProd _ _ _ hg, Kernel.const_apply, proposal,
    Measure.lintegral_compProd hmg]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro z
  exact lintegral_finiteOutcome _ (measurable_traceAlleleMass p hp n) (h,(e,z))
    (hg.comp measurable_prodMk_left)

theorem traceStep_sample_duality (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) (h : Trace X n) (s : AncestorState L X) :
    (∫⁻ j, ENNReal.ofReal (activeMoment (traceProfile p (n + 1) j) s)
      ∂traceStep μ ν p n h) =
      ∫⁻ a, ENNReal.ofReal (activeMoment (traceProfile p n h) a) ∂ancestorStep μ ν s := by
  rw [lintegral_traceStep μ ν p hp hp01 n h (measurable_traceMoment_left p hp (n + 1) s),
    lintegral_ancestorStep μ ν s (measurable_traceMoment_right p hp n h)]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro z
  let q := traceProfile p n h
  have hprofile (b : Bool) : traceProfile p (n + 1) (Fin.snoc h (e,b)) = update q e b :=
    funext (traceProfile_snoc p n h e b)
  simp only [Fintype.sum_bool, traceAlleleMass, ite_true, Bool.false_eq_true, ite_false, hprofile]
  have hq x := traceProfile_mem p hp01 n h x
  have hpos (b : Bool) : 0 ≤ activeMoment (update q e b) s :=
    activeMoment_nonneg _ (fun x ↦ (update_mem _ hq e b x).1) _
  rw [← ENNReal.ofReal_mul (hq z).1, ← ENNReal.ofReal_mul (sub_nonneg.mpr (hq z).2),
    ← ENNReal.ofReal_add (mul_nonneg (hq z).1 (hpos true))
      (mul_nonneg (sub_nonneg.mpr (hq z).2) (hpos false))]
  rw [conditional_active_duality]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro A _
    exact ENNReal.ofReal_mul (activeMarkMass_nonneg e s A)
  · intro A _
    exact mul_nonneg (activeMarkMass_nonneg e s A)
      (activeMoment_nonneg q (fun x ↦ (hq x).1) _)

noncomputable def ancestorAfter : ℕ → Kernel (AncestorState L X) (AncestorState L X)
  | 0 => Kernel.id
  | n + 1 => ancestorAfter n ∘ₖ ancestorStep μ ν

instance ancestorAfter_isMarkov (n : ℕ) :
    IsMarkovKernel (ancestorAfter (X := X) (L := L) μ ν n) := by
  induction n with
  | zero => rw [ancestorAfter]; infer_instance
  | succ n ih =>
    let _ := ih
    rw [ancestorAfter]
    infer_instance

theorem finite_trace_duality (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) (s : AncestorState L X) :
    (∫⁻ h, ENNReal.ofReal (activeMoment (traceProfile p n h) s) ∂forwardHistory μ ν p n) =
      ∫⁻ a, ENNReal.ofReal (activeMoment p a) ∂ancestorAfter μ ν n s := by
  induction n generalizing s with
  | zero =>
    rw [forwardHistory, ancestorAfter, Kernel.id_apply,
      lintegral_dirac' _ (measurable_traceMoment_left p hp 0 s),
      lintegral_dirac' _ (measurable_activeMoment p hp).ennreal_ofReal]
    rfl
  | succ n ih =>
    let _ := forwardHistory_isProbability μ ν p hp hp01 n
    have hm := measurable_traceMoment (L := L) p hp n
    rw [forwardHistory, Measure.lintegral_bind (Kernel.aemeasurable _)
      (measurable_traceMoment_left p hp (n + 1) s).aemeasurable]
    simp_rw [traceStep_sample_duality μ ν p hp hp01]
    rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable,
      ancestorAfter, Kernel.lintegral_comp _ _ _ (measurable_activeMoment p hp).ennreal_ofReal]
    exact lintegral_congr ih

noncomputable def ancestryAt (s : AncestorState L X) (rate t : ℝ≥0) : Measure (AncestorState L X) :=
  (⟨fun n ↦ ancestorAfter μ ν n s, Measurable.of_discrete⟩ :
    Kernel ℕ (AncestorState L X)) ∘ₘ poissonMeasure (rate * t)

instance ancestryAt_isProbability (s : AncestorState L X) (rate t : ℝ≥0) :
    IsProbabilityMeasure (ancestryAt μ ν s rate t) := by
  let K : Kernel ℕ (AncestorState L X) := ⟨fun n ↦ ancestorAfter μ ν n s, Measurable.of_discrete⟩
  let _ : IsMarkovKernel K := ⟨fun n ↦ inferInstanceAs (IsProbabilityMeasure (ancestorAfter μ ν n s))⟩
  change IsProbabilityMeasure (K ∘ₘ poissonMeasure (rate * t))
  infer_instance

theorem poisson_time_duality (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (s : AncestorState L X) (rate t : ℝ≥0) :
    (∫⁻ f : L → ℝ, ENNReal.ofReal (∏ i ∈ s.1, f i) ∂forwardObservation μ ν p s.2 rate t) =
      ∫⁻ a, ENNReal.ofReal (activeMoment p a) ∂ancestryAt μ ν s rate t := by
  have hf : Measurable (fun f : L → ℝ ↦ ENNReal.ofReal (∏ i ∈ s.1, f i)) :=
    (Finset.measurable_prod s.1 (fun i _ ↦ measurable_pi_apply i)).ennreal_ofReal
  have ha := (measurable_activeMoment (L := L) p hp).ennreal_ofReal
  rw [forwardObservation, ancestryAt,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) ha.aemeasurable]
  apply lintegral_congr
  intro n
  have hobs : Measurable fun h : Trace X n ↦ fun i : L ↦ traceProfile p n h (s.2 i) :=
    Measurable.of_eval fun i ↦ (measurable_traceProfile p hp n).comp
      (measurable_id.prodMk measurable_const)
  change (∫⁻ f : L → ℝ, ENNReal.ofReal (∏ i ∈ s.1, f i) ∂(forwardHistory μ ν p n).map _) = _
  rw [lintegral_map hf hobs]
  exact finite_trace_duality μ ν p hp hp01 n s

end Rhone.Probability.SpatialLambda
