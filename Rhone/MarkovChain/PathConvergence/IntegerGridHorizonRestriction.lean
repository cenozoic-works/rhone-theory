/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.SkorokhodMonotoneSupport
public import Rhone.Probability.Skorokhod.HorizonRestriction

/-! # Horizon restriction commutes with a fixed discrete grid -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory External.RandomTrees.Skorokhod

private theorem integerGridPath_apply_of_nonpos {T step : ℝ} {O : Type*}
    [TopologicalSpace O] (hs : step ≤ 0) (hT : 0 < T) (v : ℕ → O)
    (t : Set.Icc (0 : ℝ) T) : integerGridPath step hT v t = v 0 := by
  have hk : ⌊T / step⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos hT.le hs)
  let p : Fin (⌊T / step⌋₊ + 1) := ⟨0, Nat.succ_pos _⟩
  have hempty (i : Fin ⌊T / step⌋₊) : False :=
    (not_lt_of_ge (hk.trans_le (Nat.zero_le i.val))) i.isLt
  unfold integerGridPath
  exact finiteArrivalPath_apply_of_latest hT _ (fun i _ _ => (hempty i).elim)
    (fun i => (hempty i).elim) (fun i _ _ _ => (hempty i).elim) t p
    (fun i => (hempty i).elim)

theorem skorokhodHorizonRestrict_integerGridPath {T U : ℝ} {O : Type*}
    [TopologicalSpace O] (hT : 0 < T) (hTU : T ≤ U) (step : ℝ) (v : ℕ → O) :
    skorokhodHorizonRestrict hTU (integerGridPath step (hT.trans_le hTU) v) =
      integerGridPath step hT v := by
  apply External.RandomTrees.Skorokhod.ext
  intro t
  rw [skorokhodHorizonRestrict_apply]
  by_cases hs : 0 < step
  · rw [integerGridPath_apply hs, integerGridPath_apply hs]
    rfl
  · rw [integerGridPath_apply_of_nonpos (le_of_not_gt hs),
      integerGridPath_apply_of_nonpos (le_of_not_gt hs)]

theorem map_integerGridPath_horizonRestrict {T U : ℝ} {O Ω : Type*}
    [MetricSpace O] [Finite O] [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    [MeasurableSpace (D T O)] [BorelSpace (D T O)]
    [MeasurableSpace (D U O)] [BorelSpace (D U O)] [MeasurableSpace Ω]
    (hT : 0 < T) (hTU : T ≤ U) (step : ℝ) (μ : Measure Ω)
    (v : Ω → ℕ → O) (hv : Measurable v) :
    (μ.map (integerGridPath step (hT.trans_le hTU) ∘ v)).map (skorokhodHorizonRestrict hTU) =
      μ.map (integerGridPath step hT ∘ v) := by
  let G := integerGridPath (S := O) step (hT.trans_le hTU)
  let S := Set.range G
  have hfinite : S.Finite := finite_integerGridPath_range (hT.trans_le hTU) step
  have hS : MeasurableSet S := hfinite.measurableSet
  have : Fintype S := hfinite.fintype
  let H := skorokhodHorizonRestrict (S := O) hTU
  obtain ⟨H', hH', heq⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend
    (measurable_of_countable (H ∘ (Subtype.val : S → D U O))) (fun x => ⟨H x⟩)
  have hG : Measurable (G ∘ v) := (measurable_integerGridPath _ _).comp hv
  have hs : ∀ᵐ x ∂μ.map (G ∘ v), x ∈ S :=
    (ae_map_iff hG.aemeasurable hS).2 (Filter.Eventually.of_forall fun y => ⟨v y, rfl⟩)
  have hh : H =ᵐ[μ.map (G ∘ v)] H' := hs.mono fun x hx =>
    (congrFun heq ⟨x, hx⟩).symm
  have ha : AEMeasurable H (μ.map (G ∘ v)) := hH'.aemeasurable.congr hh.symm
  change (μ.map (G ∘ v)).map H = _
  rw [AEMeasurable.map_map_of_aemeasurable ha hG.aemeasurable]
  congr 1
  funext x
  exact skorokhodHorizonRestrict_integerGridPath hT hTU step (v x)

end Rhone.MarkovChain
