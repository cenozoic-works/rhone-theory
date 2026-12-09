/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.IIDPaintbox
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxRecovery
public import Rhone.External.Exchangeability.DeFinetti.TheoremViaMartingale

/-! # Kingman's ranked paintbox representation and uniqueness -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Function Filter
open ProbabilityTheory
open scoped ENNReal

noncomputable def allDustRankedMass : RankedMass :=
  ⟨PMF.pure 0, by intro a b _; simp⟩

instance rankedMassNonempty : Nonempty RankedMass := ⟨allDustRankedMass⟩

noncomputable def rankedMassRecovery : EInf → RankedMass :=
  measurableEmbedding_rankedMassCoordinates.invFun ∘ rankedMassObservation

theorem measurable_rankedMassRecovery : Measurable rankedMassRecovery :=
  measurableEmbedding_rankedMassCoordinates.measurable_invFun.comp measurable_rankedMassObservation

theorem paintboxLaw_map_rankedMassRecovery (p : RankedMass) :
    (paintboxLaw p.1).map rankedMassRecovery = Measure.dirac p := by
  rw [rankedMassRecovery, ← Measure.map_map
    measurableEmbedding_rankedMassCoordinates.measurable_invFun measurable_rankedMassObservation,
    paintboxLaw_map_rankedMassObservation,
    Measure.map_dirac' measurableEmbedding_rankedMassCoordinates.measurable_invFun,
    measurableEmbedding_rankedMassCoordinates.leftInverse_invFun p]

theorem rankedPaintboxMixture_map_rankedMassRecovery (ν : Measure RankedMass) :
    (rankedPaintboxMixture ν).map rankedMassRecovery = ν := by
  rw [rankedMassRecovery, ← Measure.map_map
    measurableEmbedding_rankedMassCoordinates.measurable_invFun measurable_rankedMassObservation,
    rankedPaintboxMixture_map_rankedMassObservation,
    Measure.map_map measurableEmbedding_rankedMassCoordinates.measurable_invFun
      measurableEmbedding_rankedMassCoordinates.measurable]
  have h : measurableEmbedding_rankedMassCoordinates.invFun ∘ rankedMassCoordinates = id :=
    funext measurableEmbedding_rankedMassCoordinates.leftInverse_invFun
  rw [h, Measure.map_id]

theorem rankedPaintbox_kernel_factorization {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (κ : Kernel Ω EInf)
    (hκ : ∀ ω, ∃ p : RankedMass, κ ω = paintboxLaw p.1) :
    κ ∘ₘ Q = rankedPaintboxMixture ((κ ∘ₘ Q).map rankedMassRecovery) := by
  have hk : rankedPaintboxKernel ∘ₖ (κ.map rankedMassRecovery) = κ := by
    apply Kernel.ext
    intro ω
    obtain ⟨p, hp⟩ := hκ ω
    rw [Kernel.comp_apply, Kernel.map_apply _ measurable_rankedMassRecovery,
      hp, paintboxLaw_map_rankedMassRecovery]
    exact Measure.dirac_bind rankedPaintboxKernel.measurable p
  rw [rankedPaintboxMixture, Measure.map_comp Q κ measurable_rankedMassRecovery,
    Measure.comp_assoc, hk]

theorem measurable_infinitePi_iid {Ω : Type*} [MeasurableSpace Ω]
    (ν : Ω → Measure ℝ) (hνprob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hνmeas : ∀ S, MeasurableSet S → Measurable (fun ω => ν ω S)) :
    Measurable (fun ω => Measure.infinitePi (fun _ : ℕ => ν ω)) := by
  classical
  have : ∀ ω, IsProbabilityMeasure (ν ω) := hνprob
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro A hA
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  have hfin := Rhone.Coalescent.External.measurable_measure_pi (m := Fintype.card I)
    ν hνprob hνmeas
  let e := Fintype.equivFin I
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e.symm
  have hEq (ω : Ω) : (Measure.pi (fun _ : Fin (Fintype.card I) => ν ω)).map E =
      Measure.pi (fun _ : I => ν ω) := by
    exact Measure.pi_map_piCongrLeft e.symm (fun _ : I => ν ω)
  have hmI : Measurable (fun ω => Measure.pi (fun _ : I => ν ω)) := by
    simp_rw [← hEq]
    exact (Measure.measurable_map E E.measurable).comp hfin
  have heq (ω : Ω) :
      Measure.infinitePi (fun _ : ℕ => ν ω) (cylinder I S) =
        Measure.pi (fun _ : I => ν ω) S := by
    change Measure.infinitePi (fun _ : ℕ => ν ω) (I.restrict ⁻¹' S) = _
    rw [← Measure.map_apply (f := I.restrict) (by fun_prop) hS,
      Measure.infinitePi_map_restrict]
  simp_rw [heq]
  exact (Measure.measurable_coe hS).comp hmI

theorem infinitePi_map_prefix (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u => fun i : Fin n => u i.val) =
      Measure.pi (fun _ : Fin n => μ) := by
  have hind : iIndepFun (fun i : Fin n => fun u : ℕ → ℝ => u i.val)
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x)
      (fun _ => measurable_id)).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval _ i.val

theorem conditionallyIID_infinite_law {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hcond : Rhone.Coalescent.External.Exchangeability.ConditionallyIID Q X) :
    ∃ ν : Ω → Measure ℝ,
      (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ S, MeasurableSet S → Measurable (fun ω => ν ω S)) ∧
      Q.map (fun ω i => X i ω) = Q.bind (fun ω => Measure.infinitePi (fun _ : ℕ => ν ω)) := by
  obtain ⟨ν, hνprob, hνmeas, hνfdd⟩ := hcond
  have : ∀ ω, IsProbabilityMeasure (ν ω) := hνprob
  let κ : Kernel Ω (ℕ → ℝ) :=
    ⟨fun ω => Measure.infinitePi (fun _ : ℕ => ν ω), measurable_infinitePi_iid ν hνprob hνmeas⟩
  have : IsMarkovKernel κ := ⟨fun ω => (show IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => ν ω)) from inferInstance)⟩
  have hmX : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have : IsProbabilityMeasure (Q.map (fun ω i => X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  refine ⟨ν, hνprob, hνmeas, ?_⟩
  change Q.map (fun ω i => X i ω) = κ ∘ₘ Q
  apply Rhone.Coalescent.External.Exchangeability.measure_eq_of_fin_marginals_eq
  intro n S hS
  let π := Rhone.Coalescent.External.Exchangeability.prefixProj (α := ℝ) n
  have hπ : Measurable π := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hleft : (Q.map (fun ω i => X i ω)).map π =
      Q.map (fun ω => fun i : Fin n => X i.val ω) :=
    Measure.map_map hπ hmX
  have hright : (κ ∘ₘ Q).map π = Q.bind (fun ω => Measure.pi (fun _ : Fin n => ν ω)) := by
    rw [Measure.map_comp Q κ hπ]
    change Q.bind (fun ω => (κ.map π) ω) = Q.bind (fun ω => Measure.pi (fun _ : Fin n => ν ω))
    congr 1
    funext ω
    rw [Kernel.map_apply _ hπ]
    exact infinitePi_map_prefix (ν ω) n
  change (Q.map (fun ω i => X i ω)).map π S = (κ ∘ₘ Q).map π S
  rw [hleft, hright, hνfdd n (fun i => i.val) (fun _ _ h => h)]

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
theorem kingman_ranked_paintbox_existsUnique (P : Measure EInf) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm ℕ, P.map (permAction σ) = P) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧ rankedPaintboxMixture ρ = P := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have : NullSingletonClass μ := inferInstanceAs
    (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))
  have : StandardBorelSpace EInf := standardBorel_EInf
  let Q : Measure (EInf × (ℕ → ℝ)) := P.prod (Measure.infinitePi (fun _ : ℕ => μ))
  have : IsProbabilityMeasure Q := inferInstanceAs
    (IsProbabilityMeasure (P.prod (Measure.infinitePi (fun _ : ℕ => μ))))
  have hcond := Rhone.Coalescent.External.Exchangeability.DeFinetti.deFinetti
    labelledBlock measurable_labelledBlock (labelledBlock_exchangeable P hP μ)
  obtain ⟨ν, hνprob, hνmeas, hfull⟩ :=
    conditionallyIID_infinite_law Q labelledBlock measurable_labelledBlock hcond
  have : ∀ ω, IsProbabilityMeasure (ν ω) := hνprob
  let K : Kernel (EInf × (ℕ → ℝ)) (ℕ → ℝ) :=
    ⟨fun ω => Measure.infinitePi (fun _ : ℕ => ν ω), measurable_infinitePi_iid ν hνprob hνmeas⟩
  let κ := K.map realEqualityPartition
  have hk : ∀ ω, ∃ p : RankedMass, κ ω = paintboxLaw p.1 := by
    intro ω
    rw [show κ ω = (Measure.infinitePi (fun _ : ℕ => ν ω)).map realEqualityPartition from
      Kernel.map_apply K measurable_realEqualityPartition ω]
    exact iid_realEqualityPartition_ranked_exists (ν ω)
  have hpartition : κ ∘ₘ Q = P := by
    rw [show κ ∘ₘ Q = (K ∘ₘ Q).map realEqualityPartition from
      (Measure.map_comp Q K measurable_realEqualityPartition).symm]
    change (Q.bind (fun ω => Measure.infinitePi (fun _ : ℕ => ν ω))).map
      realEqualityPartition = P
    rw [← hfull]
    exact labelledBlock_recovers_law P μ
  have hfactor := rankedPaintbox_kernel_factorization Q κ hk
  rw [hpartition] at hfactor
  have hρ : IsProbabilityMeasure (P.map rankedMassRecovery) :=
    (Measure.isProbabilityMeasure_map_iff measurable_rankedMassRecovery.aemeasurable).mpr
      inferInstance
  refine ⟨P.map rankedMassRecovery, ⟨hρ, hfactor.symm⟩, ?_⟩
  intro ρ hρ'
  apply rankedPaintboxMixture_injective
  rw [hρ'.2, ← hfactor]

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
theorem kingman_ranked_paintbox_existsUnique_of_finite (P : Measure EInf) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite → P.map (permAction σ) = P) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧ rankedPaintboxMixture ρ = P := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have : NullSingletonClass μ := inferInstanceAs
    (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))
  have : StandardBorelSpace EInf := standardBorel_EInf
  let Q : Measure (EInf × (ℕ → ℝ)) := P.prod (Measure.infinitePi (fun _ : ℕ => μ))
  have : IsProbabilityMeasure Q := inferInstanceAs
    (IsProbabilityMeasure (P.prod (Measure.infinitePi (fun _ : ℕ => μ))))
  have hcond := Rhone.Coalescent.External.Exchangeability.DeFinetti.deFinetti
    labelledBlock measurable_labelledBlock (labelledBlock_exchangeable_of_finite P hP μ)
  obtain ⟨ν, hνprob, hνmeas, hfull⟩ :=
    conditionallyIID_infinite_law Q labelledBlock measurable_labelledBlock hcond
  have : ∀ ω, IsProbabilityMeasure (ν ω) := hνprob
  let K : Kernel (EInf × (ℕ → ℝ)) (ℕ → ℝ) :=
    ⟨fun ω => Measure.infinitePi (fun _ : ℕ => ν ω), measurable_infinitePi_iid ν hνprob hνmeas⟩
  let κ := K.map realEqualityPartition
  have hk : ∀ ω, ∃ p : RankedMass, κ ω = paintboxLaw p.1 := by
    intro ω
    rw [show κ ω = (Measure.infinitePi (fun _ : ℕ => ν ω)).map realEqualityPartition from
      Kernel.map_apply K measurable_realEqualityPartition ω]
    exact iid_realEqualityPartition_ranked_exists (ν ω)
  have hpartition : κ ∘ₘ Q = P := by
    rw [show κ ∘ₘ Q = (K ∘ₘ Q).map realEqualityPartition from
      (Measure.map_comp Q K measurable_realEqualityPartition).symm]
    change (Q.bind (fun ω => Measure.infinitePi (fun _ : ℕ => ν ω))).map
      realEqualityPartition = P
    rw [← hfull]
    exact labelledBlock_recovers_law P μ
  have hfactor := rankedPaintbox_kernel_factorization Q κ hk
  rw [hpartition] at hfactor
  have hρ : IsProbabilityMeasure (P.map rankedMassRecovery) :=
    (Measure.isProbabilityMeasure_map_iff measurable_rankedMassRecovery.aemeasurable).mpr
      inferInstance
  refine ⟨P.map rankedMassRecovery, ⟨hρ, hfactor.symm⟩, ?_⟩
  intro ρ hρ'
  apply rankedPaintboxMixture_injective
  rw [hρ'.2, ← hfactor]

end Rhone.Coalescent.ExchangeablePartition
