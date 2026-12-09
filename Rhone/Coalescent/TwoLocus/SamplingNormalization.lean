/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusSampling
public import Rhone.Coalescent.TypedAncestralChain.Tail

/-! # Normalization of the typed sampling recursion at any finite sample size -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

set_option maxHeartbeats 800000 in
open MeasureTheory Filter Topology MarkovChain in
open scoped ENNReal in
theorem sum_qProb_cSample_eq_one {n KA KB : ℕ} {a b ρ : ℝ}
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (h : Adm a b ρ πA πB)
    (ha : 0 < a) (hb : 0 < b) :
    (∑ w : (Fin n → Fin KA) × (Fin n → Fin KB), qProb a b ρ πA πB (cSample w.1 w.2)) = 1 := by
  classical
  let s₀ : TS n KA KB := ⟨initT n KA KB⟩
  let C := argChainT (n := n) a b ρ πA πB h
  let μ := C.pathLaw s₀
  let W : Finset (TS n KA KB) := univ.filter (fun t => WFT t.st)
  let Pattern := (Fin n → Fin KA) × (Fin n → Fin KB)
  let final (w : Pattern) : TSt n KA KB :=
    (∅,fun i => some (w.1 i),fun i => some (w.2 i))
  have hclosed : C.IsClosedSet W := argChainT_isClosedSet_wft h
  have hinit : s₀ ∈ W := mem_filter.mpr ⟨mem_univ _,initT_wft⟩
  have hW (k : ℕ) : ∀ᵐ ω ∂μ, WFT (ω k).st := by
    have hz : μ.real {ω | ω k ∈ Wᶜ} = 0 := by
      unfold μ
      rw [FinChain.pathLaw_real_eval_mem]
      exact sum_eq_zero fun _ hr => hclosed.stepN_eq_zero k hinit (mem_compl.mp hr)
    have hz' := (measureReal_eq_zero_iff (measure_ne_top μ _)).1 hz
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hz'
    exact Finset.mem_compl.2 fun hc => hω (Finset.mem_filter.1 hc).2
  have hfin (t : TSt n KA KB) (ht : WFT t) (he : t.1 = ∅) :
      ∃ w : Pattern, t = final w := by
    have hA (i : Fin n) : ∃ x, t.2.1 i = some x := by
      cases hx : t.2.1 i with
      | none => simpa [he] using (ht.resA i).mp hx
      | some x => exact ⟨x,rfl⟩
    have hB (i : Fin n) : ∃ x, t.2.2 i = some x := by
      cases hx : t.2.2 i with
      | none => simpa [he] using (ht.resB i).mp hx
      | some x => exact ⟨x,rfl⟩
    exact ⟨(fun i => (hA i).choose,fun i => (hB i).choose),
      Prod.ext he (Prod.ext (funext fun i => (hA i).choose_spec)
        (funext fun i => (hB i).choose_spec))⟩
  have hfit (k : ℕ) (w : Pattern) :
      hitS w.1 w.2 a b ρ πA πB k s₀ = fitN a b ρ πA πB k (cSample w.1 w.2) := by
    unfold hitS
    rw [hitNT_eq ha hb h.rho k initT_wft, ite_eq_left initT_fits]
    change hitN w.1 w.2 a b ρ πA πB k (fullState n) = _
    rw [hitN_eq_fitN k fullState_wf fullState_clean, cfg_fullState]
  have hsum (k : ℕ) :
      (∑ w : Pattern, fitN a b ρ πA πB k (cSample w.1 w.2)) = absN a b ρ k (fullState n) := by
    let E (w : Pattern) : Set (ℕ → TS n KA KB) := {ω | (ω k).st = final w}
    have hm (w : Pattern) : MeasurableSet (E w) := by
      change MeasurableSet ((fun ω : ℕ → TS n KA KB => ω k) ⁻¹' {t | t.st = final w})
      exact (measurable_pi_apply k) MeasurableSet.of_discrete
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset Pattern)) E := by
      intro u _ v _ huv
      apply Set.disjoint_left.mpr
      intro ω h1 h2
      have heq : final u = final v := (h1 : (ω k).st = final u).symm.trans h2
      apply huv
      exact Prod.ext (funext fun i => Option.some.inj (congrFun (congrArg (fun t => t.2.1) heq) i))
        (funext fun i => Option.some.inj (congrFun (congrArg (fun t => t.2.2) heq) i))
    have hunion : (⋃ w ∈ (univ : Finset Pattern), E w) =ᵐ[μ] {ω | (ω k).st.1 = ∅} := by
      filter_upwards [hW k] with ω hw
      apply propext
      change ω ∈ (⋃ w ∈ (univ : Finset Pattern), E w) ↔ (ω k).st.1 = ∅
      simp only [Set.mem_iUnion, mem_univ, exists_true_left]
      exact ⟨fun ⟨w,he⟩ => congrArg Prod.fst he, hfin (ω k).st hw⟩
    have hex (w : Pattern) : μ (E w) = ENNReal.ofReal (fitN a b ρ πA πB k (cSample w.1 w.2)) := by
      rw [← hfit]
      have he : E w =ᵐ[μ] {ω | ω k ∈ TFin w.1 w.2} := by
        filter_upwards [hW k] with ω hω
        change ((ω k).st = final w) = (ω k ∈ TFin w.1 w.2)
        rw [eq_iff_iff,mem_TFin_iff hω]
        constructor
        · intro hw
          rw [hw]
          exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
        · rintro ⟨he,hA,hB⟩
          exact Prod.ext he (Prod.ext (funext hA) (funext hB))
      rw [measure_congr he]
      exact measure_eval_mem h k s₀
    have ht : μ {ω | (ω k).st.1 = ∅} = ENNReal.ofReal (absN a b ρ k (fullState n)) :=
      measure_eval_absorbed h ha hb fullState_wf k
    have he := measure_biUnion_finset (μ := μ) hdisj (fun w _ => hm w)
    rw [measure_congr hunion, ht] at he
    simp only [hex] at he
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ =>
      fitN_nonneg ha hb h.rho h.piA h.piB _ _)] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (sum_nonneg fun w _ =>
      fitN_nonneg ha hb h.rho h.piA h.piB _ _)
      (absN_nonneg ha hb h.rho k fullState_wf)).mp he.symm
  have hsumlim : Tendsto (fun k => ∑ w : Pattern, fitN a b ρ πA πB k (cSample w.1 w.2))
      atTop (𝓝 (∑ w : Pattern, qProb a b ρ πA πB (cSample w.1 w.2))) :=
    tendsto_finsetSum _ fun w _ => tendsto_fitN ha hb h.rho h.piA h.sumA h.piB h.sumB _
  have habs : Tendsto (fun k => absN a b ρ k (fullState n)) atTop (𝓝 1) := by
    have hh := tendsto_atTop_ciSup (fun i j hij => absN_mono_le ha hb h.rho hij fullState_wf)
      (show BddAbove (Set.range (fun k => absN a b ρ k (fullState n))) from
        ⟨1,by rintro _ ⟨k,rfl⟩; exact absN_le_one ha hb h.rho k fullState_wf⟩)
    rwa [absProb_eq_one ha hb h.rho fullState_wf] at hh
  simp_rw [hsum] at hsumlim
  exact tendsto_nhds_unique hsumlim habs

end Rhone.Coalescent.TypedAncestralChain
