/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJointHorizonLimit
public import Rhone.MarkovChain.JumpProcesses.RelabelPathLaw

/-! # Joint compact path limits on arbitrary finite state types -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open External.RandomTrees.Skorokhod

theorem RateChain.uncappedJumpHoldPath_relabel {A B S : Type*} [Fintype A] [Fintype B]
    [TopologicalSpace S] {T : ℝ} (R : RateChain A) (e : B ≃ A) (hT : 0 < T)
    (label : A → S) (p : (ℕ → B) × (ℕ → ℝ)) :
    (R.relabel e).uncappedJumpHoldPath hT (label ∘ e) p =
      R.uncappedJumpHoldPath hT label (Prod.map (fun w j => e (w j)) id p) := rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_integerGridPath_family_uncapped_of_finite
    {H A ι S : Type*} [Countable H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {l : Filter ι} [l.IsCountablyGenerated]
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (T : H → ℝ) (hT : ∀ h, 0 < T h) {C : ι → FinChain A} {c : ι → ℝ} {R : RateChain A}
    (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q)) (x : A) (label : A → S) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution (fun m w h => integerGridPath (c m) (hT h) (label ∘ w)) l
      (fun p h => R.uncappedJumpHoldPath (hT h) label p)
      (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) := by
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  have hCard : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hCard.ne'
  let e : Fin (n + 1) ≃ A := (finCongr hn.symm).trans (Fintype.equivFin A).symm
  let F (m : ι) (w : ℕ → A) (h : H) := integerGridPath (c m) (hT h) (label ∘ w)
  let Z (p : (ℕ → A) × (ℕ → ℝ)) (h : H) := R.uncappedJumpHoldPath (hT h) label p
  let E (w : ℕ → Fin (n + 1)) (j : ℕ) := e (w j)
  let L : ((ℕ → Fin (n + 1)) × (ℕ → ℝ)) → (ℕ → A) × (ℕ → ℝ) := Prod.map E id
  have hE : Measurable E :=
    Measurable.of_eval fun j => (Measurable.of_discrete (f := (e : Fin (n + 1) → A))).comp
      (measurable_pi_apply j)
  have hL : Measurable L := hE.prodMap measurable_id
  have hF (m : ι) : Measurable (F m) :=
    measurable_integerGridPath_family T hT (c m) label Measurable.of_discrete
  have hZ : Measurable Z := R.measurable_uncappedJumpHoldPath_family T hT label
  have hG' : Tendsto
      (fun m => fun i j => (((C m).relabel e).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 (R.relabel e).Q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [FinChain.relabel, RateChain.relabel, Matrix.of_apply, e.apply_eq_iff_eq] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG (e i)) (e j)
  have hFin := tendstoInDistribution_integerGridPath_family_uncapped
    T hT hc hc0 hG' (e.symm x) (label ∘ e)
  have hGridMap (m : ι) :
      (((C m).relabel e).pathLaw (e.symm x)).map (F m ∘ E) = ((C m).pathLaw x).map (F m) := by
    rw [← Measure.map_map (hF m) hE, (C m).map_relabel_pathLaw e (e.symm x), e.apply_symm_apply]
  have hLimitMap :
      ((R.relabel e).jumpHoldLaw (e.symm x)).map (Z ∘ L) = (R.jumpHoldLaw x).map Z := by
    rw [← Measure.map_map hZ hL, R.map_relabel_jumpHoldLaw e (e.symm x), e.apply_symm_apply]
  change TendstoInDistribution F l Z (fun m => (C m).pathLaw x) (R.jumpHoldLaw x)
  refine ⟨fun m => (hF m).aemeasurable, hZ.aemeasurable, ?_⟩
  have hLimit := hFin.tendsto
  let Z' (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) (h : H) :=
    (R.relabel e).uncappedJumpHoldPath (hT h) (label ∘ e) p
  have hZ' : Measurable Z' := (R.relabel e).measurable_uncappedJumpHoldPath_family T hT (label ∘ e)
  have hEq : Z' = Z ∘ L := funext fun p => funext fun h =>
    R.uncappedJumpHoldPath_relabel e (hT h) label p
  have hTarget :
      (⟨((R.relabel e).jumpHoldLaw (e.symm x)).map Z', inferInstance⟩ :
        ProbabilityMeasure (∀ h, D (T h) S)) =
      (⟨(R.jumpHoldLaw x).map Z, inferInstance⟩ : ProbabilityMeasure (∀ h, D (T h) S)) :=
    ProbabilityMeasure.toMeasure_injective (hEq.symm ▸ hLimitMap)
  rw [hTarget] at hLimit
  apply hLimit.congr
  intro m
  apply ProbabilityMeasure.toMeasure_injective
  exact hGridMap m

end Rhone.MarkovChain
