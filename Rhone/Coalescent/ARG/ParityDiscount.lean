/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.ParityGenerator
public import Rhone.Coalescent.ARG.TwoLocusParityPotential

/-! # The discounted one-step law for two-probe parity counts -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset FiniteLaminarParity ParityCount MeasureTheory ProbabilityTheory SmcSupport
open scoped ENNReal

private theorem two_le_lineages_of_two_carried (q : GenomicProbe) (z : AugmentedState)
    (S : Finset ℕ) (hS : ∀ u ∈ S, ancestorCarried z.1 (q.val : ℝ) u) (h : 2 ≤ S.card) :
    2 ≤ z.1.2.2.1 := by
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨i,hi,_⟩ := hS u hu
  obtain ⟨j,hj,_⟩ := hS v hv
  have hij : i.val ≠ j.val := fun e =>
    huv (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1) (Fin.ext e)).trans hj))
  have := i.isLt
  have := j.isLt
  omega

set_option maxHeartbeats 800000 in
theorem eventKernel_oddParityCount_discount (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (z : AugmentedState) (hv : Valid z.1)
    (A B : Finset ℕ) (hA : ∀ u ∈ A, ancestorCarried z.1 (x.val : ℝ) u)
    (hB : ∀ v ∈ B, ancestorCarried z.1 (y.val : ℝ) v)
    {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ψ : ParityCount.State → ℝ}
    (hψ : IsSolution N (R * ((y.val : ℝ) - (x.val : ℝ))) a b ψ)
    (hbound : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) (hbox : inBox N (fromOddIds A B)) :
    (∫⁻ w, pairDiscount (cost a b (fromOddIds A B)) z.1.1 w.1.1 *
      ENNReal.ofReal (ψ (fromOddIds (oddFiberValues A (ancestorStep z.1 w.2.2 x))
        (oddFiberValues B (ancestorStep z.1 w.2.2 y)))) ∂eventKernel false R z) =
      ENNReal.ofReal (ψ (fromOddIds A B)) := by
  classical
  have hpar : Even A.card ∧ Even B.card := by
    simpa only [inBox, fromOddIds_leftCount, fromOddIds_rightCount] using hbox.2.2
  by_cases hzero : A = ∅ ∧ B = ∅
  · obtain ⟨rfl,rfl⟩ := hzero
    simp [fromOddIds, oddFiberValues, pairDiscount, cost, leftCount, rightCount, hψ.1]
  have hsize : 2 ≤ A.card ∨ 2 ≤ B.card := by
    by_contra! hlt
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hpar
    exact hzero ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  have hm : 2 ≤ z.1.2.2.1 :=
    hsize.elim (two_le_lineages_of_two_carried x z A hA) (two_le_lineages_of_two_carried y z B hB)
  let lam : ℝ := totalRate false R z.1
  let s := fromOddIds A B
  let c := cost a b s
  let F (e : Event) := ψ (fromOddIds (oddFiberValues A (ancestorStep z.1 e x))
    (oddFiberValues B (ancestorStep z.1 e y)))
  have hF : Measurable F := by
    have hM (q : GenomicProbe) (D : Finset ℕ) :
        Measurable (fun e : Event => oddFiberValues D (ancestorStep z.1 e q)) := by
      let proj (e : Event) : (State × Event) × Finset ℕ := ((z.1,e),D)
      have hm : Measurable proj := (measurable_const.prodMk measurable_id).prodMk measurable_const
      change Measurable ((fun p : (State × Event) × Finset ℕ =>
        oddFiberValues p.2 (ancestorStep p.1.1 p.1.2 q)) ∘ proj)
      exact (oddFiberValues_ancestorStep_measurable q).comp hm
    exact (measurable_of_countable (fun p : Finset ℕ × Finset ℕ =>
      ψ (fromOddIds p.1 p.2))).comp ((hM x A).prodMk (hM y B))
  have hnon (e : Event) : 0 ≤ F e := (hbound _).1
  have hl : 0 < lam := by exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  have hc : 0 ≤ c := by unfold c cost; positivity
  have htime : Measurable (pairDiscount c z.1.1) :=
    pairDiscount_measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hfi : Integrable (fun w : AugmentedState => F w.2.2) (eventKernel false R z) :=
    Integrable.of_bound (hF.comp measurable_snd.snd).aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnon _)]
        exact (hbound _).2)
  change (∫⁻ w, pairDiscount c z.1.1 w.1.1 * ENNReal.ofReal (F w.2.2)
      ∂eventKernel false R z) = ENNReal.ofReal (ψ s)
  rw [eventKernel_lintegral_time_mul_marker R z hm htime hF.ennreal_ofReal]
  simp only [pairDiscount]
  rw [IntervalCounts.lintegral_clockDiscount _ lam c hl hc,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun w => hnon w.2.2),
    ← ENNReal.ofReal_mul (div_nonneg hl.le (add_nonneg hl.le hc))]
  congr 1
  have hgen := eventKernel_oddParityCount_generator R hR x y hxy z hv hm A B hA hB ψ
  change lam * (∫ w, (F w.2.2 - ψ s) ∂eventKernel false R z) = _ at hgen
  rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul,
    hψ.2 _ hbox] at hgen
  change lam * ((∫ w, F w.2.2 ∂eventKernel false R z) - ψ s) = c * ψ s at hgen
  rw [div_mul_eq_mul_div, div_eq_iff (add_pos_of_pos_of_nonneg hl hc).ne']
  nlinarith only [hgen]

end Rhone.Coalescent.IntervalProcess
