module

public import Rhone.Coalescent.Structured.IslandLinkedPair
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.IslandLinkedPair

open MeasureTheory Set
open Rhone.MarkovChain Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {d : ℕ} {H : ℝ}
variable [MetricSpace (IslandPair.State d)]

def censoredHeight (p : D H (IslandPair.State d)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if h : (q : ℝ) ∈ Icc 0 H then
    if p ⟨(q : ℝ),h⟩ = none then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal H
    else ENNReal.ofReal H

theorem censoredHeight_le (p : D H (IslandPair.State d)) :
    censoredHeight p ≤ ENNReal.ofReal H := by
  apply (iInf_le _ (0 : ℚ)).trans
  split_ifs with h h'
  · exact ENNReal.ofReal_le_ofReal h.2
  · exact le_rfl
  · exact le_rfl

variable [MeasurableSpace (IslandPair.State d)] [DiscreteMeasurableSpace (IslandPair.State d)]
variable [MeasurableSpace (D H (IslandPair.State d))] [BorelSpace (D H (IslandPair.State d))]

theorem measurable_censoredHeight : Measurable (censoredHeight (d := d) (H := H)) := by
  unfold censoredHeight
  refine Measurable.iInf fun q => ?_
  by_cases h : (q : ℝ) ∈ Icc 0 H
  · simp only [h, ↓reduceDIte]
    exact Measurable.ite ((measurable_skorokhod_eval_finite ⟨(q:ℝ),h⟩)
      (measurableSet_singleton _)) measurable_const measurable_const
  · simp [h, measurable_const]

def censoredLength (p : D H (IslandPair.State d)) : ℝ≥0∞ := 2 * censoredHeight p

theorem measurable_censoredLength : Measurable (censoredLength (d := d) (H := H)) :=
  measurable_const.mul measurable_censoredHeight

variable [MetricSpace (State d)]
variable [MeasurableSpace (State d)] [DiscreteMeasurableSpace (State d)]
variable [MeasurableSpace (D H (State d))] [BorelSpace (D H (State d))]

theorem censored_statistic_law (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : Site) (s : State d) (hH : 0 < H)
    {Z : Type*} [MeasurableSpace Z] (f : D H (IslandPair.State d) → Z) (hf : Measurable f) :
    let A := chain d m c ρ hm hc hρ
    let C := IslandPair.chain d m c hm hc
    (A.jumpHoldLaw s).map (fun p =>
      f (skorokhodStateMap (T := H) (continuous_of_discreteTopology : Continuous (observe l))
        (A.uncappedJumpHoldPath hH id p))) =
      (C.jumpHoldLaw (observe l s)).map (fun p => f (C.uncappedJumpHoldPath hH id p)) := by
  intro A C
  let G := skorokhodStateMap (T := H) (continuous_of_discreteTopology : Continuous (observe (d := d) l))
  have hG : Measurable G :=
    (continuous_skorokhodStateMap_finite hH.le (observe (d := d) l)).measurable
  change (A.jumpHoldLaw s).map ((f ∘ G) ∘ A.uncappedJumpHoldPath hH id) =
    (C.jumpHoldLaw (observe l s)).map (f ∘ C.uncappedJumpHoldPath hH id)
  rw [← Measure.map_map (hf.comp hG) (A.measurable_uncappedJumpHoldPath hH id),
    ← Measure.map_map hf hG, locus_path m c ρ hm hc hρ l s hH,
    Measure.map_map hf (C.measurable_uncappedJumpHoldPath hH id)]

theorem censored_height_law (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : Site) (s : State d) (hH : 0 < H) :
    let A := chain d m c ρ hm hc hρ
    let C := IslandPair.chain d m c hm hc
    (A.jumpHoldLaw s).map (fun p =>
      censoredHeight (skorokhodStateMap (T := H) (continuous_of_discreteTopology : Continuous (observe l))
        (A.uncappedJumpHoldPath hH id p))) =
      (C.jumpHoldLaw (observe l s)).map (fun p => censoredHeight (C.uncappedJumpHoldPath hH id p)) :=
  censored_statistic_law m c ρ hm hc hρ l s hH _ measurable_censoredHeight

theorem censored_length_law (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : Site) (s : State d) (hH : 0 < H) :
    let A := chain d m c ρ hm hc hρ
    let C := IslandPair.chain d m c hm hc
    (A.jumpHoldLaw s).map (fun p =>
      censoredLength (skorokhodStateMap (T := H) (continuous_of_discreteTopology : Continuous (observe l))
        (A.uncappedJumpHoldPath hH id p))) =
      (C.jumpHoldLaw (observe l s)).map (fun p => censoredLength (C.uncappedJumpHoldPath hH id p)) :=
  censored_statistic_law m c ρ hm hc hρ l s hH _ measurable_censoredLength

end Rhone.Coalescent.IslandLinkedPair
