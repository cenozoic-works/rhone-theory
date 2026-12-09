/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedLabelSampling

/-! # Configuration sampling probabilities for selected observations -/

@[expose] public section

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy Filter Topology

variable {n KA KB : ℕ} {a b ρ : ℝ}
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}

private noncomputable def terminalHit (σ : Fin n → Fin KA) (τ : Fin n → Fin KB)
    (a b ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (s : TSt n KA KB) : ℝ :=
  ⨆ k, hitS σ τ a b ρ πA πB k ⟨s⟩

private theorem terminalHit_aeq (h : Adm a b ρ πA πB) (ha : 0 < a) (hb : 0 < b)
    (σ : Fin n → Fin KA) (τ : Fin n → Fin KB) {s : TSt n KA KB} (hs : WFT s) :
    terminalHit σ τ a b ρ πA πB s =
      if Fits σ τ s then hitProb σ τ a b ρ πA πB s.1 else 0 := by
  unfold terminalHit
  simp only [hitS, hitNT_eq ha hb h.rho _ hs]
  by_cases he : Fits σ τ s <;> simp [he, hitProb]

private theorem terminalHit_harmonic (h : Adm a b ρ πA πB) (ha : 0 < a) (hb : 0 < b)
    (σ : Fin n → Fin KA) (τ : Fin n → Fin KB) {s : TS n KA KB} (hs : WFT s.st) :
    ∑ t, transS a b ρ πA πB s t * terminalHit σ τ a b ρ πA πB t.st =
      terminalHit σ τ a b ρ πA πB s.st := by
  have hlim (u : TS n KA KB) (hu : WFT u.st) :
      Tendsto (fun k => hitS σ τ a b ρ πA πB k u) atTop
        (𝓝 (terminalHit σ τ a b ρ πA πB u.st)) := by
    have hmono : Monotone (fun k => hitS σ τ a b ρ πA πB k u) :=
      monotone_nat_of_le_succ fun k => hitS_mono ha hb h.rho h.piA h.piB k hu
    apply tendsto_atTop_ciSup hmono
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hitS_le_one ha hb h.rho h.piA h.sumA h.piB h.sumB k hu
  have hsum : Tendsto (fun k => ∑ t, transS a b ρ πA πB s t * hitS σ τ a b ρ πA πB k t)
      atTop (𝓝 (∑ t, transS a b ρ πA πB s t * terminalHit σ τ a b ρ πA πB t.st)) := by
    apply tendsto_finsetSum _ fun t _ => ?_
    by_cases ht : WFT t.st
    · exact tendsto_const_nhds.mul (hlim t ht)
    · simp only [transS_eq_zero_of_not_wft h hs ht, zero_mul]
      exact tendsto_const_nhds
  have hsuc : Tendsto (fun k => hitS σ τ a b ρ πA πB (k+1) s) atTop
      (𝓝 (terminalHit σ τ a b ρ πA πB s.st)) := (hlim s hs).comp (tendsto_add_atTop_nat 1)
  simp_rw [hitS_succ_eq_sum] at hsuc
  exact tendsto_nhds_unique hsum hsuc

private theorem terminalHit_centered (h : Adm a b ρ πA πB) (ha : 0 < a) (hb : 0 < b)
    (σ : Fin n → Fin KA) (τ : Fin n → Fin KB) {s : TSt n KA KB} (hs : WFT s) :
    stepT a b ρ πA πB
      (fun t => terminalHit σ τ a b ρ πA πB t - terminalHit σ τ a b ρ πA πB s) s = 0 := by
  by_cases he : s.1 = ∅
  · simp [stepT, he, carA, carB, carC]
  · have hd := dtot_pos ha hb h.rho hs.wf (Finset.nonempty_iff_ne_empty.mpr he)
    have hh := terminalHit_harmonic h ha hb σ τ (s := ⟨s⟩) hs
    have hc := sum_transS_mul_eq_stepT_div (πA := πA) (πB := πB) (⟨s⟩ : TS n KA KB)
      (fun t => terminalHit σ τ a b ρ πA πB t - terminalHit σ τ a b ρ πA πB s) hd
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_transS h.sumA h.sumB, one_mul, hh, sub_self] at hc
    exact (div_eq_zero_iff.mp hc.symm).resolve_right hd.ne'

private def padAssignment {K : ℕ} (S : Finset (Fin n)) (σ : Fin n → Fin K)
    (t : Fin n → Option (Fin K)) : Fin n → Option (Fin K) :=
  fun i => if i ∈ S then t i else some (σ i)

private theorem padAssignment_setT {K : ℕ} (S P : Finset (Fin n)) (h : P ⊆ S)
    (σ : Fin n → Fin K) (t : Fin n → Option (Fin K)) (x : Fin K) :
    padAssignment S σ (setT t P x) = setT (padAssignment S σ t) P x := by
  funext i
  by_cases hi : i ∈ P
  · simp [padAssignment, setT, hi, h hi]
  · simp [padAssignment, setT, hi]

private def padState (A B : Finset (Fin n)) (σ : Fin n → Fin KA) (τ : Fin n → Fin KB)
    (s : TSt n KA KB) : TSt n KA KB :=
  (s.1, padAssignment A σ s.2.1, padAssignment B τ s.2.2)

private theorem padState_restrict_wft (A B : Finset (Fin n)) (σ : Fin n → Fin KA)
    (τ : Fin n → Fin KB) {s : TSt n KA KB} (hs : WFT s) :
    WFT (padState A B σ τ (restrictTypedState A B s)) := by
  refine ⟨hs.wf.restrictState A B, fun i => ?_, fun i => ?_⟩
  · change padAssignment A σ _ i = none ↔ i ∈ coverA (restrictState A B s.1)
    rw [coverA_restrictState]
    by_cases hi : i ∈ A <;>
      simp [padAssignment, restrictTypedState, restrictAssignment, hi, hs.resA]
  · change padAssignment B τ _ i = none ↔ i ∈ coverB (restrictState A B s.1)
    rw [coverB_restrictState]
    by_cases hi : i ∈ B <;>
      simp [padAssignment, restrictTypedState, restrictAssignment, hi, hs.resB]

private theorem stepT_padState (A B : Finset (Fin n)) (σ : Fin n → Fin KA)
    (τ : Fin n → Fin KB) (s : TSt n KA KB)
    (hA : coverA s.1 ⊆ A) (hB : coverB s.1 ⊆ B) (g : TSt n KA KB → ℝ) :
    stepT a b ρ πA πB (fun t => g (padState A B σ τ t)) s =
      stepT a b ρ πA πB g (padState A B σ τ s) := by
  unfold stepT
  have hA' (p : Lin n) (hp : p ∈ carA s.1) : p.1 ⊆ A := fun i hi =>
    hA (mem_coverA.mpr ⟨p, (mem_carA.mp hp).1, hi⟩)
  have hB' (p : Lin n) (hp : p ∈ carB s.1) : p.2 ⊆ B := fun i hi =>
    hB (mem_coverB.mpr ⟨p, (mem_carB.mp hp).1, hi⟩)
  suffices hu : (∑ p ∈ carA s.1, ∑ i, πA i *
        g (padState A B σ τ (mutAL s.1 p, setT s.2.1 p.1 i, s.2.2))) =
      ∑ p ∈ carA s.1, ∑ i, πA i *
        g (mutAL s.1 p, setT (padAssignment A σ s.2.1) p.1 i, padAssignment B τ s.2.2) by
    suffices hv : (∑ p ∈ carB s.1, ∑ j, πB j *
          g (padState A B σ τ (mutBL s.1 p, s.2.1, setT s.2.2 p.2 j))) =
        ∑ p ∈ carB s.1, ∑ j, πB j *
          g (mutBL s.1 p, padAssignment A σ s.2.1, setT (padAssignment B τ s.2.2) p.2 j) by
      rw [hu, hv]
      rfl
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_
    simp only [padState, padAssignment_setT B p.2 (hB' p hp)]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun i _ => ?_
  simp only [padState, padAssignment_setT A p.1 (hA' p hp)]

theorem sum_qProb_restrict_pattern_eq_cfg (h : Adm a b ρ πA πB)
    (ha : 0 < a) (hb : 0 < b) (A B : Finset (Fin n))
    (σ : Fin n → Fin KA) (τ : Fin n → Fin KB) :
    (∑ w : (Fin n → Fin KA) × (Fin n → Fin KB),
      (if (∀ i ∈ A, w.1 i = σ i) ∧ (∀ i ∈ B, w.2 i = τ i) then 1 else 0) *
        qProb a b ρ πA πB (cSample w.1 w.2)) =
      qProb a b ρ πA πB (cfg σ τ (restrictState A B (fullState n))) := by
  classical
  let H := terminalHit σ τ a b ρ πA πB
  let P := padState A B σ τ
  let M := restrictTypedState (KA := KA) (KB := KB) A B
  let G : TSt n KA KB → ℝ := fun s => H (P (M s))
  let weight (w : (Fin n → Fin KA) × (Fin n → Fin KB)) : ℝ :=
    if (∀ i ∈ A, w.1 i = σ i) ∧ (∀ i ∈ B, w.2 i = τ i) then 1 else 0
  have hcen (s : TSt n KA KB) (hs : WFT s) :
      stepT a b ρ πA πB (fun t => G t - G s) s = 0 := by
    have hA : coverA (M s).1 ⊆ A := by
      change coverA (restrictState A B s.1) ⊆ A
      rw [coverA_restrictState]
      exact Finset.inter_subset_right
    have hB : coverB (M s).1 ⊆ B := by
      change coverB (restrictState A B s.1) ⊆ B
      rw [coverB_restrictState]
      exact Finset.inter_subset_right
    calc
      _ = stepT a b ρ πA πB (fun t => H (P t) - H (P (M s))) (M s) :=
        centered_stepT_restrictTypedState A B s hs.wf (fun u => H (P u)) a b ρ πA πB
      _ = stepT a b ρ πA πB (fun t => H t - H (P (M s))) (P (M s)) :=
        stepT_padState A B σ τ (M s) hA hB (fun t => H t - H (P (M s)))
      _ = 0 := terminalHit_centered h ha hb σ τ (padState_restrict_wft A B σ τ hs)
  have hfix (s : TS n KA KB) (hs : WFT s.st) :
      (∑ t, transS a b ρ πA πB s t * G t.st) = G s.st := by
    by_cases he : s.st.1 = ∅
    · exact sum_transS_of_not_transient hs.wf (fun ht => ht.2 he) (fun t => G t.st)
    · have hd := dtot_pos ha hb h.rho hs.wf (Finset.nonempty_iff_ne_empty.mpr he)
      have hz := sum_transS_mul_eq_stepT_div (πA := πA) (πB := πB) s (fun t => G t - G s.st) hd
      rw [hcen _ hs, zero_div] at hz
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_transS h.sumA h.sumB, one_mul] at hz
      exact sub_eq_zero.mp hz
  have hterm (t : TS n KA KB) (ht : WFT t.st) (he : t.st.1 = ∅) :
      G t.st = ∑ w, weight w * indT w.1 w.2 t := by
    have hA (i : Fin n) : ∃ x, t.st.2.1 i = some x := by
      cases hx : t.st.2.1 i with
      | none => simpa [he] using (ht.resA i).mp hx
      | some x => exact ⟨x,rfl⟩
    have hB (i : Fin n) : ∃ x, t.st.2.2 i = some x := by
      cases hx : t.st.2.2 i with
      | none => simpa [he] using (ht.resB i).mp hx
      | some x => exact ⟨x,rfl⟩
    let w : (Fin n → Fin KA) × (Fin n → Fin KB) :=
      (fun i => (hA i).choose, fun i => (hB i).choose)
    have hwa (i : Fin n) : t.st.2.1 i = some (w.1 i) := (hA i).choose_spec
    have hwb (i : Fin n) : t.st.2.2 i = some (w.2 i) := (hB i).choose_spec
    have hx (v : (Fin n → Fin KA) × (Fin n → Fin KB)) : Fits v.1 v.2 t.st ↔ v = w := by
      constructor
      · rintro ⟨hvA, hvB⟩
        exact Prod.ext (funext fun i => hvA i _ (hwa i)) (funext fun i => hvB i _ (hwb i))
      · rintro rfl
        exact ⟨fun i j hj => Option.some.inj ((hwa i).symm.trans hj),
          fun i j hj => Option.some.inj ((hwb i).symm.trans hj)⟩
    have hp : (P (M t.st)).1 = ∅ := restrictTypedState_eq_empty_of_empty A B he
    have hfit : Fits σ τ (P (M t.st)) ↔
        ((∀ i ∈ A, w.1 i = σ i) ∧ (∀ i ∈ B, w.2 i = τ i)) := by
      change FitsT σ (padAssignment A σ (restrictAssignment A t.st.2.1)) ∧
        FitsT τ (padAssignment B τ (restrictAssignment B t.st.2.2)) ↔ _
      constructor
      · intro hf
        exact ⟨fun i hi => (hf.1 i _ (by simp [padAssignment, restrictAssignment, hi, hwa])).symm,
          fun i hi => (hf.2 i _ (by simp [padAssignment, restrictAssignment, hi, hwb])).symm⟩
      · rintro ⟨ha,hb⟩
        constructor
        · intro i j hj
          by_cases hi : i ∈ A
          · simpa [padAssignment, restrictAssignment, hi, hwa, ha i hi] using hj
          · simpa [padAssignment, hi] using hj
        · intro i j hj
          by_cases hi : i ∈ B
          · simpa [padAssignment, restrictAssignment, hi, hwb, hb i hi] using hj
          · simpa [padAssignment, hi] using hj
    simp only [indT, he, true_and, hx, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change H (P (M t.st)) = weight w
    unfold H weight
    rw [terminalHit_aeq h ha hb σ τ (padState_restrict_wft A B σ τ ht), hp]
    have hdone : hitProb σ τ a b ρ πA πB (∅ : Finset (Lin n)) = 1 := by simp [hitProb]
    change (if Fits σ τ (P (M t.st)) then hitProb σ τ a b ρ πA πB ∅ else 0) = _
    by_cases hm : (∀ i ∈ A, w.1 i = σ i) ∧ (∀ i ∈ B, w.2 i = τ i)
    · rw [ite_eq_left (hfit.mpr hm), ite_eq_left hm, hdone]
    · rw [ite_eq_right (fun h => hm (hfit.mp h)), ite_eq_right hm]
  have hs₀ := weighted_qProb_eq_of_harmonic_terminal h ha hb G weight hfix hterm
  rw [hs₀]
  change H (P (M (initT n KA KB))) = _
  unfold H
  rw [terminalHit_aeq h ha hb σ τ (padState_restrict_wft A B σ τ initT_wft)]
  have hfit₀ : Fits σ τ (P (M (initT n KA KB))) := by
    constructor
    · intro i j hj
      by_cases hi : i ∈ A
      · simp [P, M, padState, restrictTypedState, padAssignment, restrictAssignment, hi,
          initT, noneT] at hj
      · simpa [P, M, padState, padAssignment, hi] using hj
    · intro i j hj
      by_cases hi : i ∈ B
      · simp [P, M, padState, restrictTypedState, padAssignment, restrictAssignment, hi,
          initT, noneT] at hj
      · simpa [P, M, padState, padAssignment, hi] using hj
  rw [ite_eq_left hfit₀]
  apply hitProb_eq_qProb (fullState_wf.restrictState A B)
  intro p hp
  obtain ⟨_, q, hq, rfl⟩ := mem_restrictState.mp hp
  obtain ⟨i, rfl⟩ := mem_fullState.mp hq
  constructor
  · intro x hx y hy
    have hx' := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    have hy' := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    rw [hx', hy']
  · intro x hx y hy
    have hx' := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    have hy' := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    rw [hx', hy']

end Rhone.Coalescent.TypedAncestralChain
