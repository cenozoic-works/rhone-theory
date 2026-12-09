/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairClockGenerator
public import Rhone.Coalescent.ARG.SampledPairLaplace
public import Rhone.Coalescent.TwoLocus.PairLaplace

/-! # The discounted one-step law for the physical selected clocks -/

@[expose] public section

namespace Rhone.Coalescent.IntervalCounts

open SelectedPairClockState Rhone.MarkovChain.ClosedForms

noncomputable def selectedPairClockPotential (a b ρ : ℝ) (hρ : 0 ≤ ρ) :
    SelectedPairClockState → ℝ
  | disjoint => boxExt (countPsi ρ hρ 2 a b) (2,2,0)
  | oneShared => boxExt (countPsi ρ hρ 2 a b) (1,1,1)
  | twoShared => boxExt (countPsi ρ hρ 2 a b) (0,0,2)
  | leftOnly => (1 + a)⁻¹
  | rightOnly => (1 + b)⁻¹
  | done => 1

theorem selectedPairClockPotential_mem {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (z : SelectedPairClockState) :
    0 ≤ selectedPairClockPotential a b ρ hρ z ∧ selectedPairClockPotential a b ρ hρ z ≤ 1 := by
  cases z
  · exact boxExt_countPsi_mem_Icc ρ hρ 2 a b _
  · exact boxExt_countPsi_mem_Icc ρ hρ 2 a b _
  · exact boxExt_countPsi_mem_Icc ρ hρ 2 a b _
  · exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  · exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  · norm_num [selectedPairClockPotential]

theorem selectedPairClockPotential_generator {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (s : SelectedPairClockState) :
    selectedPairClockCost a b s * selectedPairClockPotential a b ρ hρ s =
      selectedPairClockGenerator ρ (selectedPairClockPotential a b ρ hρ) s := by
  have hs := (twoLocus_pair_countPsi_same_and_crossed ρ hρ ha hb).2.2
  exact (selectedPairClockSystem_iff_generator ha hb _ rfl rfl rfl).mp hs s

end Rhone.Coalescent.IntervalCounts

namespace Rhone.Coalescent.IntervalProcess

open MeasureTheory ProbabilityTheory SmcSupport IntervalCounts SelectedPairClockState
open scoped ENNReal

theorem measurable_selectedPairClockValue (s : State) (x y : GenomicProbe)
    (a b : Fin 2 → ℕ) (f : SelectedPairClockState → ℝ) :
    Measurable fun e : Event => f (selectedPairClockState
      (fun i => ancestorStep s e x (a i)) (fun i => ancestorStep s e y (b i))) := by
  have h (q : GenomicProbe) (v : Fin 2 → ℕ) :
      Measurable (fun e : Event => fun i => ancestorStep s e q (v i)) :=
    measurable_pi_iff.mpr fun i => (ancestorStep_measurable q).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (measurable_of_countable
    (fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) => f (selectedPairClockState p.1 p.2))).comp
    ((h x a).prodMk (h y b))

set_option maxHeartbeats 1000000 in
theorem eventKernel_selectedPairClock_discount (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (z : AugmentedState) (hv : Valid z.1)
    (u v : Fin 2 → ℕ) (hu : ∀ i, ancestorCarried z.1 (x.val : ℝ) (u i))
    (hv' : ∀ i, ancestorCarried z.1 (y.val : ℝ) (v i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
    let hρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
    let ψ := selectedPairClockPotential a b ρ hρ
    let s := selectedPairClockState u v
    ∫⁻ w, ENNReal.ofReal (Real.exp (-(selectedPairClockCost a b s * (w.1.1 - z.1.1)))) *
        ENNReal.ofReal (ψ (selectedPairClockState
          (fun i => ancestorStep z.1 w.2.2 x (u i)) (fun i => ancestorStep z.1 w.2.2 y (v i))))
      ∂eventKernel false R z = ENNReal.ofReal (ψ s) := by
  classical
  dsimp only
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  let ψ := selectedPairClockPotential a b ρ hρ
  let s := selectedPairClockState u v
  let c := selectedPairClockCost a b s
  let F (e : Event) := ψ (selectedPairClockState
    (fun i => ancestorStep z.1 e x (u i)) (fun i => ancestorStep z.1 e y (v i)))
  have hF : Measurable F := measurable_selectedPairClockValue z.1 x y u v ψ
  have hnon (e : Event) : 0 ≤ F e := (selectedPairClockPotential_mem ha hb hρ _).1
  have hle (e : Event) : F e ≤ 1 := (selectedPairClockPotential_mem ha hb hρ _).2
  have hcost (t : SelectedPairClockState) : 0 ≤ selectedPairClockCost a b t := by
    cases t <;> simp [selectedPairClockCost, ha, hb, add_nonneg ha hb]
  have hc : 0 ≤ c := hcost s
  change (∫⁻ w, ENNReal.ofReal (Real.exp (-(c * (w.1.1 - z.1.1)))) *
      ENNReal.ofReal (F w.2.2) ∂eventKernel false R z) = ENNReal.ofReal (ψ s)
  by_cases hu' : Function.Injective u ∨ Function.Injective v
  · have hm : 2 ≤ z.1.2.2.1 := by
      have hcar {q : GenomicProbe} (l : Fin 2 → ℕ)
          (hl : ∀ i, ancestorCarried z.1 (q.val : ℝ) (l i))
          (hinj : Function.Injective l) : 2 ≤ z.1.2.2.1 := by
        obtain ⟨i,hi,-⟩ := hl 0
        obtain ⟨j,hj,-⟩ := hl 1
        have hne : i.val ≠ j.val := by
          intro h
          exact (by decide : (0 : Fin 2) ≠ 1)
            (hinj (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1) (Fin.ext h)).trans hj)))
        have := i.isLt
        have := j.isLt
        omega
      exact hu'.elim (hcar u hu) (hcar v hv')
    let lam : ℝ := totalRate false R z.1
    have hl : 0 < lam := by exact_mod_cast unrestricted_totalRate_positive R z.1 hm
    have htime : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(c * (t - z.1.1)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_id.sub_const _).const_mul c).neg)
    rw [eventKernel_lintegral_time_mul_marker R z hm htime hF.ennreal_ofReal,
      IntervalCounts.lintegral_clockDiscount _ lam c hl hc]
    have hfi : Integrable (fun w : AugmentedState => F w.2.2) (eventKernel false R z) :=
      Integrable.of_bound (hF.comp measurable_snd.snd).aestronglyMeasurable 1
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnon _)]
          exact hle _)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun w => hnon w.2.2),
      ← ENNReal.ofReal_mul (div_nonneg hl.le (by positivity))]
    congr 1
    have hgen := totalRate_mul_eventKernel_sub_eq_selectedPairClockGenerator R hR x y hxy z
      hm hv u v hu hv' ψ
    change lam * ((∫ w, F w.2.2 ∂eventKernel false R z) - ψ s) =
      selectedPairClockGenerator ρ ψ s at hgen
    rw [← selectedPairClockPotential_generator ha hb hρ s] at hgen
    change lam * ((∫ w, F w.2.2 ∂eventKernel false R z) - ψ s) = c * ψ s at hgen
    have hden : lam + c ≠ 0 := (add_pos_of_pos_of_nonneg hl hc).ne'
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    nlinarith only [hgen]
  · have hU : ¬ Function.Injective u := fun h => hu' (Or.inl h)
    have hV : ¬ Function.Injective v := fun h => hu' (Or.inr h)
    have hconst {j : Fin 2 → ℕ} (h : ¬ Function.Injective j) (g : ℕ → ℕ) :
        ¬ Function.Injective (fun i => g (j i)) := by
      intro h'
      apply h
      intro i k he
      exact h' (congrArg g he)
    have hs : s = done := by
      simp [s, selectedPairClockState, selectedCarrierIds_card_eq_two_iff, hU, hV]
    have hF0 (e : Event) : F e = 1 := by
      simp [F, ψ, selectedPairClockState, selectedPairClockPotential,
        selectedCarrierIds_card_eq_two_iff, hconst hU, hconst hV]
    simp [c, hs, hF0, ψ, selectedPairClockCost, selectedPairClockPotential]

end Rhone.Coalescent.IntervalProcess
