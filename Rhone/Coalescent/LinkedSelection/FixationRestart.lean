/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.FixedBackground
public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Mathlib.Probability.Process.HittingTime
public import Rhone.MarkovChain.SamplingLaws.IidUpdatePathLaw

/-! # Restart of the physical linked pedigree at fixation -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal

variable {N : ℕ}

def fixedGeneration (b : Bool) (p : Fin N → Fin N) : LinkedGeneration N :=
  fun i => (p i,b)

noncomputable def neutralParentMap (hN : 0<N) : Measure (Fin N → Fin N) :=
  Measure.pi (fun _ : Fin N => uniformParent N hN)

instance (hN : 0<N) : IsProbabilityMeasure (neutralParentMap hN) := by
  unfold neutralParentMap
  infer_instance

private noncomputable def neutralMapChain (hN : 0<N) : FinChain (Fin N → Fin N) where
  P _ y := (neutralParentMap hN).real {y}
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum _ := by rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

theorem linkedGenerationRow_fixed (hN : 0<N) (s : ℝ) (r : unitInterval) (b : Bool)
    (p : Fin N → Fin N) :
    linkedGenerationRow hN s r (fixedGeneration b p) = (neutralParentMap hN).map (fixedGeneration b) := by
  change (Measure.pi (fun _ : Fin N => physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r (fun _ => b))) = _
  simp only [physicalLinkedChild_fixed,Measure.prod_dirac]
  exact (Measure.pi_map_pi (f := fun _ : Fin N => fun x : Fin N => (x,b))
    (fun _ => measurable_prodMk_right.aemeasurable)).symm

private theorem neutralMap_lumps (hN : 0<N) (s : ℝ) (r : unitInterval) (b : Bool) :
    (neutralMapChain hN).Lumps (fixedGeneration b) (linkedGenerationChain hN s r) := by
  intro p z
  have he : (↑(univ.filter fun y : Fin N → Fin N => fixedGeneration b y=z) : Set _) =
      fixedGeneration b ⁻¹' {z} := by ext y; simp
  change (∑ y with fixedGeneration b y=z, (neutralParentMap hN).real {y}) = (linkedGenerationRow hN s r _).real {z}
  rw [sum_measureReal_singleton,he,← map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton z),linkedGenerationRow_fixed]

private theorem neutralMap_kernel (hN : 0<N) (p : Fin N → Fin N) :
    (neutralMapChain hN).kernel p = neutralParentMap hN := by
  apply Measure.ext_of_singleton
  intro y
  rw [FinChain.kernel_apply_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem fixedGeneration_future (hN : 0<N) (s : ℝ) (r : unitInterval) (b : Bool) (p : Fin N → Fin N) :
    ((linkedGenerationChain hN s r).pathLaw (fixedGeneration b p)).map (fun ω k => ω (k+1)) =
      (Measure.infinitePi (fun _ : ℕ => neutralParentMap hN)).map (fun maps k => fixedGeneration b (maps k)) := by
  let C := neutralMapChain hN
  let upd := fun (_ u : Fin N → Fin N) => u
  have hu (x : Fin N → Fin N) : Measurable (upd x) := measurable_id
  have hr (x : Fin N → Fin N) : (neutralParentMap hN).map (upd x) = C.kernel x := by
    rw [neutralMap_kernel]
    exact Measure.map_id
  have htrace := C.map_iidUpdateTrace_eq_pathLaw (neutralParentMap hN) upd hu hr p
  have hm := FinChain.measurable_iidUpdateTrace upd hu p
  have hF : Measurable (fun (ω : ℕ → (Fin N → Fin N)) k => fixedGeneration b (ω k)) :=
    measurable_pi_iff.2 fun k => (measurable_of_countable (fixedGeneration (N:=N) b)).comp (measurable_pi_apply k)
  have hS : Measurable (fun (ω : ℕ → LinkedGeneration N) k => ω (k+1)) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  rw [← (neutralMap_lumps hN s r b).map_pathLaw p, ← htrace,
    Measure.map_map hF hm,Measure.map_map hS (hF.comp hm)]
  rfl

theorem linkedGeneration_restart_fixed_state (hN : 0<N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N)
    (b : Bool) (p : Fin N → Fin N) {τ : (ℕ → LinkedGeneration N) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => LinkedGeneration N)) τ)
    {B : Set (ℕ → LinkedGeneration N)} (hB : MeasurableSet[hτ.measurableSpace] B)
    {A : Set (ℕ → LinkedGeneration N)} (hA : MeasurableSet A) :
    (linkedGenerationChain hN s r).pathLaw z {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p ∧
      (fun k => ω (n+(k+1))) ∈ A} =
      (linkedGenerationChain hN s r).pathLaw z {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p} *
      (Measure.infinitePi (fun _ : ℕ => neutralParentMap hN)).map (fun maps k => fixedGeneration b (maps k)) A := by
  let K := linkedGenerationChain hN s r
  let S := fun (ω : ℕ → LinkedGeneration N) k => ω (k+1)
  have hs : Measurable S := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have H := K.toProcess.pathLaw_restart_at_stoppingTime z (fixedGeneration b p) hτ hB (hA.preimage hs)
  rw [← fixedGeneration_future hN s r b p,Measure.map_apply hs hA]
  exact H

noncomputable def linkedFixationTime (N : ℕ) : (ℕ → LinkedGeneration N) → WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → LinkedGeneration N) => ω n) {z | ∃ b, ∀ i, (z i).2=b} 0

theorem linkedFixationTime_stopping (N : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => LinkedGeneration N)) (linkedFixationTime N) :=
  Adapted.isStoppingTime_hittingAfter (fun n => DiscreteProcess.measurable_eval_piLE n)
    ((Set.to_countable _).measurableSet)

theorem linkedGeneration_restart_fixed_allele (hN : 0<N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N)
    (b : Bool) {τ : (ℕ → LinkedGeneration N) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => LinkedGeneration N)) τ)
    {B : Set (ℕ → LinkedGeneration N)} (hB : MeasurableSet[hτ.measurableSpace] B)
    {A : Set (ℕ → LinkedGeneration N)} (hA : MeasurableSet A) :
    (linkedGenerationChain hN s r).pathLaw z {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ (∀ i, (ω n i).2=b) ∧
      (fun k => ω (n+(k+1))) ∈ A} =
      (linkedGenerationChain hN s r).pathLaw z {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ∀ i, (ω n i).2=b} *
      (Measure.infinitePi (fun _ : ℕ => neutralParentMap hN)).map (fun maps k => fixedGeneration b (maps k)) A := by
  let E (p : Fin N → Fin N) : Set (ℕ → LinkedGeneration N) :=
    {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p}
  let F (p : Fin N → Fin N) : Set (ℕ → LinkedGeneration N) :=
    {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p ∧ (fun k => ω (n+(k+1))) ∈ A}
  have hbase := hτ.measurableSpace_le _ hB
  have htime (n : ℕ) : MeasurableSet {ω | τ ω=n} := hτ.measurableSpace_le _ (hτ.measurableSet_eq_of_countable' n)
  have he (p : Fin N → Fin N) : MeasurableSet (E p) := by
    change MeasurableSet (B ∩ {ω | ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p})
    apply hbase.inter
    rw [show {ω | ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p} =
      ⋃ n : ℕ, {ω | τ ω=n ∧ ω n=fixedGeneration b p} by ext; simp]
    exact .iUnion fun n => (htime n).inter ((measurableSet_singleton _).preimage (measurable_pi_apply n))
  have hf (p : Fin N → Fin N) : MeasurableSet (F p) := by
    change MeasurableSet (B ∩ {ω | ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p ∧ (fun k => ω (n+(k+1))) ∈ A})
    apply hbase.inter
    rw [show {ω | ∃ n : ℕ, τ ω=n ∧ ω n=fixedGeneration b p ∧ (fun k => ω (n+(k+1))) ∈ A} =
      ⋃ n : ℕ, {ω | τ ω=n ∧ ω n=fixedGeneration b p ∧ (fun k => ω (n+(k+1))) ∈ A} by ext; simp]
    exact .iUnion fun n => (htime n).inter (((measurableSet_singleton _).preimage (measurable_pi_apply n)).inter
      (hA.preimage (measurable_pi_iff.2 fun k => measurable_pi_apply _)))
  have hd : Pairwise (fun p q => Disjoint (E p) (E q)) := by
    intro p q hp
    rw [Set.disjoint_left]
    rintro ω ⟨_,n,hn,hp'⟩ ⟨_,m,hm,hq'⟩
    have hnm : n=m := WithTop.coe_injective (hn.symm.trans hm)
    subst m
    exact hp (funext fun i => congrArg (fun v : LinkedGeneration N => (v i).1) (hp'.symm.trans hq'))
  have hsub (p : Fin N → Fin N) : F p ⊆ E p := by
    rintro ω ⟨hb,n,hn,hp,_⟩
    exact ⟨hb,n,hn,hp⟩
  have hdf : Pairwise (fun p q => Disjoint (F p) (F q)) := fun _ _ h => (hd h).mono (hsub _) (hsub _)
  have hfixed (v : LinkedGeneration N) (hv : ∀ i, (v i).2=b) : v=fixedGeneration b (fun i => (v i).1) :=
    funext fun i => Prod.ext rfl (hv i)
  have hleft : {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ (∀ i, (ω n i).2=b) ∧ (fun k => ω (n+(k+1))) ∈ A}
      = ⋃ p, F p := by
    ext ω
    simp only [F,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨hb,n,hn,hv,ha⟩
      exact ⟨_,hb,n,hn,hfixed _ hv,ha⟩
    · rintro ⟨p,hb,n,hn,hv,ha⟩
      exact ⟨hb,n,hn,fun i => congrArg (fun v : LinkedGeneration N => (v i).2) hv,ha⟩
  have hright : {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω=n ∧ ∀ i, (ω n i).2=b} = ⋃ p, E p := by
    ext ω
    simp only [E,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨hb,n,hn,hv⟩
      exact ⟨_,hb,n,hn,hfixed _ hv⟩
    · rintro ⟨p,hb,n,hn,hv⟩
      exact ⟨hb,n,hn,fun i => congrArg (fun v : LinkedGeneration N => (v i).2) hv⟩
  rw [hleft,hright,measure_iUnion hdf hf,measure_iUnion hd he,← ENNReal.tsum_mul_right]
  exact tsum_congr fun p => linkedGeneration_restart_fixed_state hN s r z b p hτ hB hA

private theorem linkedRow_fixed_lower (hN : 0<N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N) :
    (1/2 : ℝ)^N ≤ ((linkedGenerationChain hN s r).kernel z).real {v | ∃ b, ∀ i, (v i).2=b} := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r (fun i => (z i).2)
  let U (b : Bool) : Set (Fin N × Bool) := Prod.snd ⁻¹' {b}
  have hU (b) : MeasurableSet (U b) := (measurableSet_singleton _).preimage measurable_snd
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  have hc : U false=(U true)ᶜ := by ext ⟨i,a⟩; cases a <;> simp [U]
  have hp : ∃ b : Bool, (1/2:ℝ) ≤ μ.real (U b) := by
    by_cases h : (1/2:ℝ) ≤ μ.real (U true)
    · exact ⟨true,h⟩
    · refine ⟨false,?_⟩
      rw [hc,probReal_compl_eq_one_sub (hU true)]
      linarith
  obtain ⟨b,hb⟩ := hp
  have hker : (linkedGenerationChain hN s r).kernel z = linkedGenerationRow hN s r z := by
    apply Measure.ext_of_singleton
    intro v
    rw [FinChain.kernel_apply_singleton]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hker]
  change _ ≤ (Measure.pi (fun _ : Fin N => μ)).real _
  have hsub : Set.univ.pi (fun _ : Fin N => U b) ⊆ {v : LinkedGeneration N | ∃ b, ∀ i, (v i).2=b} :=
    fun v hv => ⟨b,fun i => hv i (Set.mem_univ i)⟩
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def,Measure.pi_pi]
  simpa [measureReal_def] using pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hb N

theorem linkedFixationTime_finite (hN : 0<N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N) :
    (linkedGenerationChain hN s r).pathLaw z {ω | linkedFixationTime N ω=⊤} = 0 := by
  let Q : Set (LinkedGeneration N) := {v | ∃ b, ∀ i, (v i).2=b}
  have hset : {ω | linkedFixationTime N ω=⊤} = {ω | ∀ i : ℕ, ω i ∉ Q} := by
    ext ω
    simp [linkedFixationTime,Q,hittingAfter_eq_top_iff]
  rw [hset]
  exact (linkedGenerationChain hN s r).toProcess.pathLaw_avoid_forever_eq_zero z
    ((Set.to_countable _).measurableSet) (q := (1/2:ℝ)^N) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (fun y _ => linkedRow_fixed_lower hN s r y)

end Rhone.MarkovChain.TwoTypeAugmented
