/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Relative entropy under initial-density tilts of Markov observations -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

theorem map_initialDensity {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) {F : Ω → A} {f : A → ℝ≥0∞} (hF : Measurable F) (hf : Measurable f) :
    (P.withDensity (f ∘ F)).map F = (P.map F).withDensity f := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hF]
  rfl

theorem klDiv_map_initialDensity_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X₀ Xs Xt : Ω → ℝ}
    (h₀ : Measurable X₀) (hs : Measurable Xs) (ht : Measurable Xt)
    (hindep : CondIndepFun (MeasurableSpace.comap Xs inferInstance) hs.comap_le X₀ Xt P)
    (density : ℝ → ℝ≥0∞) (hd : Measurable density)
    [IsFiniteMeasure (P.withDensity (density ∘ X₀))] :
    klDiv ((P.withDensity (density ∘ X₀)).map Xt) (P.map Xt) ≤
      klDiv ((P.withDensity (density ∘ X₀)).map Xs) (P.map Xs) := by
  let Q := P.withDensity (density ∘ X₀)
  let F : Ω → ℝ × ℝ := fun ω => (Xs ω, X₀ ω)
  let κ := condDistrib Xt Xs P
  have hF : Measurable F := hs.prodMk h₀
  have hpair : P.map (fun ω => (F ω, Xt ω)) = (P.map F) ⊗ₘ κ.prodMkRight ℝ := by
    apply (condDistrib_ae_eq_iff_measure_eq_compProd hF.aemeasurable ht.aemeasurable _).mp
    exact (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight ht h₀ hs).mp hindep
  have htilt : Q.map (fun ω => (F ω, Xt ω)) = (Q.map F) ⊗ₘ κ.prodMkRight ℝ := by
    calc
      _ = (P.map (fun ω => (F ω, Xt ω))).withDensity (fun p => density p.1.2) :=
        map_initialDensity P (hF.prodMk ht) (hd.comp (measurable_snd.comp measurable_fst))
      _ = ((P.map F) ⊗ₘ κ.prodMkRight ℝ).withDensity (fun p => density p.1.2) := by
        rw [hpair]
      _ = ((P.map F).withDensity (fun p => density p.2)) ⊗ₘ κ.prodMkRight ℝ :=
        (Measure.withDensity_compProd (hd.comp measurable_snd)).symm
      _ = _ := congrArg (fun μ => μ ⊗ₘ κ.prodMkRight ℝ)
        (map_initialDensity P hF (hd.comp measurable_snd)).symm
  have htQ : Q.map Xt = κ.prodMkRight ℝ ∘ₘ (Q.map F) := by
    rw [← Measure.snd_map_prodMk hF ht, htilt, Measure.snd_compProd]
  have hcompQ : κ.prodMkRight ℝ ∘ₘ (Q.map F) = κ ∘ₘ (Q.map Xs) := by
    rw [← Measure.fst_map_prodMk hs h₀]
    ext s hm
    rw [Measure.bind_apply hm (Kernel.aemeasurable _), Measure.bind_apply hm κ.aemeasurable]
    change (∫⁻ p, κ p.1 s ∂Q.map F) = ∫⁻ x, κ x s ∂(Q.map F).map Prod.fst
    exact (lintegral_map (κ.measurable_coe hm) measurable_fst).symm
  change klDiv (Q.map Xt) (P.map Xt) ≤ klDiv (Q.map Xs) (P.map Xs)
  rw [htQ, hcompQ, ← condDistrib_comp_map hs.aemeasurable ht.aemeasurable]
  exact klDiv_comp_right_le _ _ κ

end Rhone.Probability
