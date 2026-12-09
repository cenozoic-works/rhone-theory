/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.TypedParityGenerator
public import Rhone.Coalescent.ARG.TwoLocusParityPotential

/-! # The parity potential for the finite typed sampling law -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy TypedAncestralChain ParityCount

variable {n : ℕ}

private theorem even_margins_transitions_iff {s : State} {j : Fin 7} (h : active s j) :
    (Even (leftCount (transitions s j)) ∧ Even (rightCount (transitions s j))) ↔
      (Even (leftCount s) ∧ Even (rightCount s)) := by
  rcases s with ⟨u,v,w⟩
  fin_cases j <;>
    simp [active, transitions, leftCount, rightCount, Nat.even_iff] at h ⊢ <;> omega

def evenParityExtension (ψ : State → ℝ) (s : State) : ℝ :=
  if Even (leftCount s) ∧ Even (rightCount s) then ψ s else 0

theorem generator_evenParityExtension {ρ a b : ℝ} {ψ : State → ℝ}
    (hψ : IsSolution n ρ a b ψ) {s : State} (hA : leftCount s ≤ n) (hB : rightCount s ≤ n) :
    generator ρ (evenParityExtension ψ) s = cost a b s * evenParityExtension ψ s := by
  unfold evenParityExtension
  by_cases h : Even (leftCount s) ∧ Even (rightCount s)
  · have hc : inBox n s := ⟨hA,hB,h.1,h.2⟩
    rw [ite_eq_left h, ← hψ.2 s hc]
    apply sum_congr rfl
    intro j _
    by_cases hr : rate ρ s j = 0
    · rw [hr, zero_mul, zero_mul]
    · have hj := (even_margins_transitions_iff (active_of_rate_ne_zero hr)).mpr h
      simp [h, hj]
  · rw [ite_eq_right h, mul_zero]
    apply sum_eq_zero
    intro j _
    by_cases hr : rate ρ s j = 0
    · rw [hr, zero_mul]
    · have hj : ¬(Even (leftCount (transitions s j)) ∧ Even (rightCount (transitions s j))) :=
        fun he => h ((even_margins_transitions_iff (active_of_rate_ne_zero hr)).mp he)
      simp only [h, hj, ite_false, sub_self, mul_zero]

theorem centered_stepT_evenParityPotential {a b ρ : ℝ} {ψ : State → ℝ}
    (hψ : IsSolution n ρ a b ψ) (S T : Finset (Fin n)) (s : TSt n 2 2) (hw : WF s.1) :
    stepT a b ρ (fun _ => 1/2) (fun _ => 1/2)
      (fun t => typedParityPayoff S T (evenParityExtension ψ) t -
        typedParityPayoff S T (evenParityExtension ψ) s) s = 0 := by
  rw [centered_stepT_typedParityPayoff _ _ _ _ _ _ _ hw]
  have hS : leftCount (typedParityState S T s.1) ≤ n := by
    rw [typedParityState, fromOddIds_leftCount]
    exact (typedOddA_card_bound_parity S _ hw).1.trans (by simpa using card_le_univ S)
  have hT : rightCount (typedParityState S T s.1) ≤ n := by
    rw [typedParityState, fromOddIds_rightCount]
    exact (typedOddB_card_bound_parity T _ hw).1.trans (by simpa using card_le_univ T)
  rw [generator_evenParityExtension hψ hS hT, sub_self, mul_zero]

private theorem typedParityState_full (S T : Finset (Fin n)) :
    typedParityState S T (fullState n) = fromOddIds S T := by
  let f (k : Fin n) : Lin n := ({k},{k})
  have hA : typedOddA S (fullState n) = S.image f := by
    ext p
    rw [typedOddA, mem_filter, mem_image]
    constructor
    · rintro ⟨hp,ho⟩
      obtain ⟨k,rfl⟩ := mem_fullState.mp hp
      refine ⟨k, ?_, rfl⟩
      by_contra h
      simp [inter_singleton_of_notMem h] at ho
    · rintro ⟨k,hk,rfl⟩
      exact ⟨mem_fullState.mpr ⟨k,rfl⟩, by simp [f, inter_singleton_of_mem hk]⟩
  have hB : typedOddB T (fullState n) = T.image f := by
    ext p
    rw [typedOddB, mem_filter, mem_image]
    constructor
    · rintro ⟨hp,ho⟩
      obtain ⟨k,rfl⟩ := mem_fullState.mp hp
      refine ⟨k, ?_, rfl⟩
      by_contra h
      simp [inter_singleton_of_notMem h] at ho
    · rintro ⟨k,hk,rfl⟩
      exact ⟨mem_fullState.mpr ⟨k,rfl⟩, by simp [f, inter_singleton_of_mem hk]⟩
  rw [typedParityState, hA, hB]
  exact fromOddIds_image_injOn S T f singleton_pair_injective.injOn

private theorem typedResolvedWeight_init (S T : Finset (Fin n)) :
    typedResolvedWeight S T (initT n 2 2) = 1 := by
  have hA : coverA (fullState n) = univ := by
    apply eq_univ_of_forall
    intro i
    exact (initT_wft (n := n) (KA := 2) (KB := 2)).resA i |>.mp rfl
  have hB : coverB (fullState n) = univ := by
    apply eq_univ_of_forall
    intro i
    exact (initT_wft (n := n) (KA := 2) (KB := 2)).resB i |>.mp rfl
  simp [typedResolvedWeight, typedSign, initT, hA, hB,
    sdiff_eq_empty_iff_subset.mpr (subset_univ _)]

theorem qProb_signMoment_eq_parityPotential {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (S T : Finset (Fin n))
    (hS : Even S.card) (hT : Even T.card) {ψ : State → ℝ} (hψ : IsSolution n ρ a b ψ) :
    (∑ w : (Fin n → Fin 2) × (Fin n → Fin 2),
      qProb a b ρ (fun _ => 1/2) (fun _ => 1/2) (cSample w.1 w.2) *
        (subsetSign S w.1 * subsetSign T w.2)) = ψ (fromOddIds S T) := by
  classical
  let π : Fin 2 → ℝ := fun _ => 1/2
  let G := typedParityPayoff S T (evenParityExtension ψ)
  have hπ : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  have h : Adm a b ρ π π :=
    ⟨ha.le,hb.le,hρ,fun _ => by norm_num [π],fun _ => by norm_num [π],hπ,hπ⟩
  have hfix (s : TS n 2 2) (hs : WFT s.st) :
      (∑ t, transS a b ρ π π s t * G t.st) = G s.st :=
    fix_of_centered_stepT h ha hb G
      (fun t ht => centered_stepT_evenParityPotential hψ S T t ht) s hs.wf
  have hterm (s : TS n 2 2) (hs : WFT s.st) (he : s.st.1 = ∅) :
      G s.st = ∑ x : (Fin n → Fin 2) × (Fin n → Fin 2),
        (subsetSign S x.1 * subsetSign T x.2) * indT x.1 x.2 s := by
    let x : (Fin n → Fin 2) × (Fin n → Fin 2) :=
      (fun i => (s.st.2.1 i).getD 0, fun i => (s.st.2.2 i).getD 0)
    have hA (i : Fin n) : s.st.2.1 i = some (x.1 i) := by
      cases h : s.st.2.1 i with
      | none => simpa [he] using (hs.resA i).mp h
      | some a => simp [x, h]
    have hB (i : Fin n) : s.st.2.2 i = some (x.2 i) := by
      cases h : s.st.2.2 i with
      | none => simpa [he] using (hs.resB i).mp h
      | some b => simp [x, h]
    have hf (y : (Fin n → Fin 2) × (Fin n → Fin 2)) : Fits y.1 y.2 s.st ↔ y = x := by
      rw [fits_iff_eq hs he]
      constructor
      · intro hh
        exact Prod.ext (funext fun i => Option.some.inj ((hh.1 i).symm.trans (hA i)))
          (funext fun i => Option.some.inj ((hh.2 i).symm.trans (hB i)))
      · rintro rfl
        exact ⟨hA,hB⟩
    simp only [indT, he, true_and, hf, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    simp [G, typedParityPayoff, typedParityState, typedOddA, typedOddB, fromOddIds,
      evenParityExtension, leftCount, rightCount, hψ.1, typedResolvedWeight,
      typedSign, he, hA, hB, subsetSign]
  have hm := weighted_qProb_eq_of_harmonic_terminal h ha hb G
      (fun w => subsetSign S w.1 * subsetSign T w.2) hfix hterm
  have hi : G (initT n 2 2) = ψ (fromOddIds S T) := by
    unfold G typedParityPayoff
    rw [typedResolvedWeight_init, one_mul]
    change evenParityExtension ψ (typedParityState S T (fullState n)) = _
    rw [typedParityState_full, evenParityExtension, fromOddIds_leftCount, fromOddIds_rightCount]
    exact ite_eq_left ⟨hS,hT⟩
  simpa only [hi, π, mul_comm] using hm

end Rhone.Coalescent.BiallelicObservation
