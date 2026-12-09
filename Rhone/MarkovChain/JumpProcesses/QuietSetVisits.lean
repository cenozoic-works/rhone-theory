/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSetTrace

/-! # Repeated returns to a quiet set -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section

variable {S : Type*}

local notation "hit" => hittingAfter (fun i (ω : ℕ → S) => ω i)

private theorem hit_eq_nat_iff (Q : Set S) (ω : ℕ → S) (a b : ℕ) :
    hit Q a ω = b ↔ a ≤ b ∧ ω b ∈ Q ∧ ∀ i, a ≤ i → i < b → ω i ∉ Q := by
  constructor
  · intro h
    have hle : (a : WithTop ℕ) ≤ hit Q a ω := le_hittingAfter ω
    rw [h] at hle
    have hmem := hittingAfter_mem_set_of_ne_top (u := fun i (w : ℕ → S) => w i)
      (s := Q) (n := a) (ω := ω) (by rw [h]; exact WithTop.coe_ne_top)
    change ω (hit Q a ω).untopA ∈ Q at hmem
    rw [h] at hmem
    refine ⟨WithTop.coe_le_coe.mp hle, hmem, ?_⟩
    intro i hi hib
    exact notMem_of_lt_hittingAfter (by rw [h]; exact WithTop.coe_lt_coe.mpr hib) hi
  · rintro ⟨hab, hb, hbefore⟩
    have hle : hit Q a ω ≤ (b : WithTop ℕ) := hittingAfter_le_of_mem hab hb
    rcases ht : hit Q a ω with _ | k
    · rw [ht] at hle
      change (⊤ : WithTop ℕ) ≤ (b : WithTop ℕ) at hle
      exact (not_le_of_gt (WithTop.coe_lt_top b) hle).elim
    · have hkb : k ≤ b := by
        rw [ht] at hle
        exact WithTop.coe_le_coe.mp hle
      have hak' : (a : WithTop ℕ) ≤ hit Q a ω := le_hittingAfter ω
      rw [ht] at hak'
      have hak : a ≤ k := WithTop.coe_le_coe.mp hak'
      have hmem := hittingAfter_mem_set_of_ne_top (u := fun i (w : ℕ → S) => w i)
        (s := Q) (n := a) (ω := ω) (by rw [ht]; exact WithTop.coe_ne_top)
      change ω (hit Q a ω).untopA ∈ Q at hmem
      rw [ht] at hmem
      have hk : k = b := le_antisymm hkb (le_of_not_gt fun hlt => hbefore k hak hlt hmem)
      exact congrArg (fun k : ℕ => (k : WithTop ℕ)) hk

private theorem hit_shift_eq_iff (Q : Set S) (ω : ℕ → S) (n j : ℕ) :
    hit Q (n + 1) ω = (n + j : ℕ) ↔
      quietReturnTime Q (fun i => ω (n + i)) = j := by
  rw [quietReturnTime, hit_eq_nat_iff, hit_eq_nat_iff]
  constructor
  · rintro ⟨h, hmem, hbefore⟩
    refine ⟨by omega, hmem, fun i hi hij => hbefore (n + i) (by omega) (by omega)⟩
  · rintro ⟨h, hmem, hbefore⟩
    refine ⟨by omega, hmem, ?_⟩
    intro i hi hij
    have hh := hbefore (i - n) (by omega) (by omega)
    rwa [show n + (i - n) = i by omega] at hh

def quietNextVisitTime (Q : Set S) (τ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) : WithTop ℕ :=
  match τ ω with
  | ⊤ => ⊤
  | (n : ℕ) => hit Q (n + 1) ω

theorem le_quietNextVisitTime (Q : Set S) (τ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) :
    τ ω ≤ quietNextVisitTime Q τ ω := by
  rcases ht : τ ω with _ | n
  · rw [quietNextVisitTime, ht]
    exact le_rfl
  · rw [quietNextVisitTime, ht]
    change (n : WithTop ℕ) ≤ hit Q (n + 1) ω
    exact (WithTop.coe_le_coe.mpr (Nat.le_succ n)).trans (le_hittingAfter ω)

private theorem quietNextVisitTime_endpoint_iff (Q : Set S) (τ : (ℕ → S) → WithTop ℕ)
    (ω : ℕ → S) (y : S) :
    (∃ j : ℕ, quietNextVisitTime Q τ ω = j ∧ ω j = y) ↔
      ∃ n : ℕ, τ ω = n ∧ (fun i => ω (n + i)) ∈ quietReturnEvent Q y := by
  constructor
  · rintro ⟨j, hj, hy⟩
    rcases ht : τ ω with _ | n
    · simp [quietNextVisitTime, ht] at hj
    · have hj' : hit Q (n + 1) ω = j := by
        rwa [quietNextVisitTime, ht] at hj
      have hnj := (hit_eq_nat_iff Q ω (n + 1) j).mp hj'
      have heq : n + (j - n) = j := by omega
      refine ⟨n, rfl, j - n, (hit_shift_eq_iff Q ω n (j - n)).mp ?_, ?_⟩
      · rwa [heq]
      · change ω (n + (j - n)) = y
        rwa [heq]
  · rintro ⟨n, ht, j, hj, hy⟩
    refine ⟨n + j, ?_, hy⟩
    rw [quietNextVisitTime, ht]
    exact (hit_shift_eq_iff Q ω n j).mpr hj

def quietVisitTime (Q : Set S) : ℕ → (ℕ → S) → WithTop ℕ
  | 0 => fun _ => 0
  | i + 1 => quietNextVisitTime Q (quietVisitTime Q i)

theorem quietVisitTime_mono (Q : Set S) (ω : ℕ → S) :
    Monotone (fun j => quietVisitTime Q j ω) :=
  monotone_nat_of_le_succ fun i => le_quietNextVisitTime Q (quietVisitTime Q i) ω

variable [MeasurableSpace S]

theorem quietNextVisitTime_isStoppingTime {Q : Set S} (hQ : MeasurableSet Q)
    {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) τ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) (quietNextVisitTime Q τ) := by
  intro k
  have heq : {ω | quietNextVisitTime Q τ ω ≤ k} =
      ⋃ n : ℕ, ⋃ (_ : n ≤ k), {ω | τ ω = n} ∩ {ω | hit Q (n + 1) ω ≤ k} := by
    ext ω
    constructor
    · intro hω
      rcases ht : τ ω with _ | n
      · simp [quietNextVisitTime, ht] at hω
      · have hle : hit Q (n + 1) ω ≤ k := by
          simpa only [Set.mem_ofPred_eq, quietNextVisitTime, ht] using hω
        have hnk : n ≤ k := WithTop.coe_le_coe.mp ((WithTop.coe_le_coe.mpr
          (Nat.le_succ n)).trans ((le_hittingAfter ω).trans hle))
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnk, ht, hle⟩⟩
    · intro hω
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
      obtain ⟨_, ht, hle⟩ := Set.mem_iUnion.mp hn
      change quietNextVisitTime Q τ ω ≤ (k : WithTop ℕ)
      rw [quietNextVisitTime, ht]
      exact hle
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] {ω | quietNextVisitTime Q τ ω ≤ k}
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn =>
    ((Filtration.piLE (X := fun _ : ℕ => S)).mono hn _ (hτ.measurableSet_eq n)).inter
      ((Adapted.isStoppingTime_hittingAfter (fun i => measurable_eval_piLE i) hQ) k)

theorem quietVisitTime_isStoppingTime {Q : Set S} (hQ : MeasurableSet Q) (i : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) (quietVisitTime Q i) := by
  induction i with
  | zero => exact isStoppingTime_const _ 0
  | succ i ih => exact quietNextVisitTime_isStoppingTime hQ ih

variable [MeasurableSingletonClass S]

def quietVisitAt (Q : Set S) (i : ℕ) (y : S) : Set (ℕ → S) :=
  {ω | ∃ n : ℕ, quietVisitTime Q i ω = n ∧ ω n = y}

theorem quietVisitAt_measurableSet {Q : Set S} (hQ : MeasurableSet Q) (i : ℕ) (y : S) :
    MeasurableSet[(quietVisitTime_isStoppingTime hQ i).measurableSpace] (quietVisitAt Q i y) := by
  let hτ := quietVisitTime_isStoppingTime hQ i
  have heq : quietVisitAt Q i y =
      ⋃ n : ℕ, ((fun ω => ω n) ⁻¹' {y}) ∩ {ω | quietVisitTime Q i ω = n} := by
    ext ω
    simp [quietVisitAt, and_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (hτ.measurableSet_inter_eq_iff ((fun ω => ω n) ⁻¹' {y}) n).2
      ((measurable_eval_piLE n (measurableSet_singleton y)).inter (hτ.measurableSet_eq n))

def quietVisitCylinder (Q : Set S) (z : ℕ → Q) (m : ℕ) : Set (ℕ → S) :=
  {ω | ∀ i ≤ m, ω ∈ quietVisitAt Q i (z i)}

theorem quietVisitCylinder_measurableSet {Q : Set S} (hQ : MeasurableSet Q) (z : ℕ → Q) (m : ℕ) :
    MeasurableSet[(quietVisitTime_isStoppingTime hQ m).measurableSpace]
      (quietVisitCylinder Q z m) := by
  have heq : quietVisitCylinder Q z m = ⋂ i, ⋂ (_ : i ≤ m), quietVisitAt Q i (z i) := by
    ext ω
    simp [quietVisitCylinder]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun h =>
    (IsStoppingTime.measurableSpace_mono (quietVisitTime_isStoppingTime hQ i)
      (quietVisitTime_isStoppingTime hQ m) (fun ω => quietVisitTime_mono Q ω h)) _
        (quietVisitAt_measurableSet hQ i (z i))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem quietVisitCylinder_succ {Q : Set S} (z : ℕ → Q) (m : ℕ) :
    quietVisitCylinder Q z (m + 1) =
      {ω | ω ∈ quietVisitCylinder Q z m ∧ ∃ n : ℕ,
        quietVisitTime Q m ω = n ∧ ω n = (z m : S) ∧
        (fun k => ω (n + k)) ∈ quietReturnEvent Q (z (m + 1))} := by
  ext ω
  constructor
  · intro h
    have hprior : ω ∈ quietVisitCylinder Q z m := fun i hi => h i (Nat.le_succ_of_le hi)
    have hlast := (quietNextVisitTime_endpoint_iff Q (quietVisitTime Q m) ω
      (z (m + 1))).mp (h (m + 1) le_rfl)
    obtain ⟨n, hn, hl⟩ := hlast
    obtain ⟨j, hj, hy⟩ := hprior m le_rfl
    have heq : n = j := WithTop.coe_injective (hn.symm.trans hj)
    subst j
    exact ⟨hprior, n, hn, hy, hl⟩
  · intro h
    rcases h with ⟨hprior, n, hn, _, hl⟩
    intro i hi
    rcases Nat.le_or_eq_of_le_succ hi with hlt | rfl
    · exact hprior i hlt
    · exact (quietNextVisitTime_endpoint_iff Q (quietVisitTime Q m) ω
        (z (m + 1))).mpr ⟨n, hn, hl⟩

variable [Countable S] (P : DiscreteProcess S)

theorem pathLaw_real_quietVisitCylinder_succ {Q : Set S} (hQ : MeasurableSet Q)
    (x : S) (z : ℕ → Q) (m : ℕ) :
    (P.pathLaw x).real (quietVisitCylinder Q z (m + 1)) =
      (P.pathLaw x).real (quietVisitCylinder Q z m) * P.quietReturnProb Q (z m) (z (m + 1)) := by
  rw [quietVisitCylinder_succ]
  have h := P.pathLaw_quietReturn_after_stoppingTime x (z m) (z (m + 1)) hQ
    (quietVisitTime_isStoppingTime hQ m) (quietVisitCylinder_measurableSet hQ z m)
  rw [h]
  have heq : {ω | ω ∈ quietVisitCylinder Q z m ∧ ∃ n : ℕ,
      quietVisitTime Q m ω = n ∧ ω n = (z m : S)} = quietVisitCylinder Q z m := by
    ext ω
    exact ⟨And.left, fun hω => ⟨hω, hω m le_rfl⟩⟩
  rw [heq]

theorem pathLaw_real_quietVisitCylinder [DecidableEq S] {Q : Set S} (hQ : MeasurableSet Q)
    (x : S) (z : ℕ → Q) (m : ℕ) :
    (P.pathLaw x).real (quietVisitCylinder Q z m) =
      (if x = (z 0 : S) then 1 else 0) *
        ∏ i ∈ range m, P.quietReturnProb Q (z i) (z (i + 1)) := by
  classical
  induction m with
  | zero =>
    have heq : quietVisitCylinder Q z 0 = (fun ω => ω 0) ⁻¹' {(z 0 : S)} := by
      ext ω
      simp only [quietVisitCylinder, quietVisitAt, Set.mem_ofPred_eq, Nat.le_zero, forall_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hn, hy⟩
        have hz : n = 0 := WithTop.coe_injective hn.symm
        simpa only [hz] using hy
      · intro h
        exact ⟨0, rfl, h⟩
    rw [heq, P.pathLaw_real_eval_zero_singleton, prod_range_zero, mul_one]
  | succ m ih =>
    rw [P.pathLaw_real_quietVisitCylinder_succ hQ x z m, ih, prod_range_succ, mul_assoc]

theorem pathLaw_real_quietVisitCylinder_eq_trace {Q : Set S} [Fintype Q]
    (hQ : MeasurableSet Q) (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0)
    (x : Q) (z : ℕ → Q) (m : ℕ) :
    (P.pathLaw x).real (quietVisitCylinder Q z m) =
      ((P.quietTrace Q hQ hreturn).pathLaw x).real {w | ∀ i ≤ m, w i = z i} := by
  classical
  rw [P.pathLaw_real_quietVisitCylinder hQ (x : S) z m, FinChain.pathLaw_real_cylinder]
  simp only [quietTrace]
  by_cases h : x = z 0
  · simp [h]
  · have h' : (x : S) ≠ (z 0 : S) := fun heq => h (Subtype.ext heq)
    simp [h, h']

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
private theorem quietVisitAt_unique {Q : Set S} {ω : ℕ → S} {i : ℕ} {x y : S}
    (hx : ω ∈ quietVisitAt Q i x) (hy : ω ∈ quietVisitAt Q i y) : x = y := by
  obtain ⟨n, hn, hx'⟩ := hx
  obtain ⟨m, hm, hy'⟩ := hy
  have heq : n = m := WithTop.coe_injective (hn.symm.trans hm)
  subst m
  exact hx'.symm.trans hy'

theorem pathLaw_ae_quietVisitAt {Q : Set S} [Finite Q] (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0)
    (x : Q) (m : ℕ) :
    ∀ᵐ ω ∂P.pathLaw x, ∃ y : Q, ω ∈ quietVisitAt Q m y := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let Z (u : Fin (m + 1) → Q) (i : ℕ) : Q := u ⟨min i m, by omega⟩
  let A (u : Fin (m + 1) → Q) := quietVisitCylinder Q (Z u) m
  let B (u : Fin (m + 1) → Q) : Set (ℕ → Q) := {w | ∀ i ≤ m, w i = Z u i}
  have hZ (u : Fin (m + 1) → Q) (i : Fin (m + 1)) : Z u i = u i := by
    have hi : (i : ℕ) ≤ m := by omega
    unfold Z
    congr 1
    exact Fin.ext (min_eq_left hi)
  have hA u : MeasurableSet (A u) :=
    (quietVisitTime_isStoppingTime hQ m).measurableSpace_le _
      (quietVisitCylinder_measurableSet hQ (Z u) m)
  have hB u : MeasurableSet (B u) := FinChain.measurableSet_cylinder_eq (Z u) m
  have hdA : Pairwise (fun u v => Disjoint (A u) (A v)) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro ω hu hv
    apply huv
    funext i
    have hi : (i : ℕ) ≤ m := by omega
    have heq : Z u i = Z v i :=
      Subtype.ext (quietVisitAt_unique (hu i hi) (hv i hi))
    simpa only [hZ] using heq
  have hdB : Pairwise (fun u v => Disjoint (B u) (B v)) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro w hu hv
    apply huv
    funext i
    have hi : (i : ℕ) ≤ m := by omega
    have heq : Z u i = Z v i := (hu i hi).symm.trans (hv i hi)
    simpa only [hZ] using heq
  have hU : (⋃ u, B u) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    refine Set.mem_iUnion.mpr ⟨fun i => w i, ?_⟩
    intro i hi
    change w i = w (min i m)
    rw [min_eq_left hi]
  have hmass : (P.pathLaw x).real (⋃ u, A u) = 1 := by
    rw [measureReal_iUnion_fintype hdA hA]
    calc
      _ = ∑ u, ((P.quietTrace Q hQ hreturn).pathLaw x).real (B u) :=
        sum_congr rfl fun u _ => P.pathLaw_real_quietVisitCylinder_eq_trace hQ hreturn x (Z u) m
      _ = _ := by rw [← measureReal_iUnion_fintype hdB hB, hU, probReal_univ]
  have hone := congrArg ENNReal.ofReal hmass
  unfold Measure.real at hone
  rw [ENNReal.ofReal_toReal (measure_ne_top (P.pathLaw x) _), ENNReal.ofReal_one] at hone
  have hconull : (P.pathLaw x) (⋃ u, A u)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hA)).2 hone
  rw [ae_iff]
  apply measure_mono_null _ hconull
  intro ω hω hu
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hu
  exact hω ⟨Z u m, hu m le_rfl⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
open Classical in
def quietTracePath (Q : Set S) (x : Q) (ω : ℕ → S) (i : ℕ) : Q :=
  if h : ∃ y : Q, ω ∈ quietVisitAt Q i y then h.choose else x

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem quietTracePath_eq_of_quietVisitAt {Q : Set S} (x : Q) {ω : ℕ → S} {i : ℕ} {y : Q}
    (hy : ω ∈ quietVisitAt Q i y) : quietTracePath Q x ω i = y := by
  classical
  have h : ∃ y : Q, ω ∈ quietVisitAt Q i y := ⟨y, hy⟩
  rw [quietTracePath, dite_eq_left h]
  exact Subtype.ext (quietVisitAt_unique h.choose_spec hy)

theorem measurable_quietTracePath {Q : Set S} (hQ : MeasurableSet Q) (x : Q) :
    Measurable (quietTracePath Q x) := by
  classical
  apply measurable_pi_iff.2
  intro i
  apply measurable_to_countable'
  intro y
  let A (z : Q) := quietVisitAt Q i (z : S)
  have hA (z : Q) : MeasurableSet (A z) :=
    (quietVisitTime_isStoppingTime hQ i).measurableSpace_le _ (quietVisitAt_measurableSet hQ i z)
  have heq : (fun ω => quietTracePath Q x ω i) ⁻¹' {y} =
      A y ∪ (if x = y then (⋃ z, A z)ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases h : ∃ z : Q, ω ∈ A z
    · obtain ⟨z, hz⟩ := h
      have hnot : ω ∉ (if x = y then (⋃ z, A z)ᶜ else ∅) := by
        split_ifs
        · exact fun hh => hh (Set.mem_iUnion.mpr ⟨z, hz⟩)
        · simp
      rw [or_iff_left (by exact hnot), quietTracePath_eq_of_quietVisitAt x hz]
      exact ⟨fun hh => hh ▸ hz, fun hy => Subtype.ext (quietVisitAt_unique hz hy)⟩
    · have hno : ¬∃ z : Q, ω ∈ quietVisitAt Q i z := h
      have hy : ω ∉ A y := fun h' => h ⟨y, h'⟩
      have hn : ω ∈ (⋃ z, A z)ᶜ := fun h' => h (Set.mem_iUnion.mp h')
      rw [quietTracePath, dite_eq_right hno]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, or_iff_right hy]
        exact ⟨fun _ => hn, fun _ => hxy⟩
      · simp [hxy, hy]
  rw [heq]
  apply (hA y).union
  split_ifs
  · exact (MeasurableSet.iUnion hA).compl
  · exact MeasurableSet.empty

theorem pathLaw_map_quietTracePath {Q : Set S} [Fintype Q] (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) (x : Q) :
    (P.pathLaw x).map (quietTracePath Q x) = (P.quietTrace Q hQ hreturn).pathLaw x := by
  classical
  apply measure_ext_of_cylinder
  intro m z
  have hmeas := FinChain.measurableSet_cylinder_eq z m
  rw [Measure.map_apply (measurable_quietTracePath hQ x) hmeas]
  have hg : ∀ᵐ ω ∂P.pathLaw x, ∀ i, ∃ y : Q, ω ∈ quietVisitAt Q i y :=
    ae_all_iff.2 (fun i => P.pathLaw_ae_quietVisitAt hQ hreturn x i)
  have heq : (quietTracePath Q x) ⁻¹' {w | ∀ i ≤ m, w i = z i} =ᵐ[P.pathLaw x]
      quietVisitCylinder Q z m := by
    filter_upwards [hg] with ω hω
    apply propext
    constructor
    · intro h i hi
      obtain ⟨y, hy⟩ := hω i
      have he : y = z i := (quietTracePath_eq_of_quietVisitAt x hy).symm.trans (h i hi)
      exact he ▸ hy
    · exact fun h i hi => quietTracePath_eq_of_quietVisitAt x (h i hi)
  rw [measure_congr heq]
  have h := P.pathLaw_real_quietVisitCylinder_eq_trace hQ hreturn x z m
  unfold Measure.real at h
  have h' := congrArg ENNReal.ofReal h
  rwa [ENNReal.ofReal_toReal (measure_ne_top (P.pathLaw x) _),
    ENNReal.ofReal_toReal (measure_ne_top ((P.quietTrace Q hQ hreturn).pathLaw x) _)] at h'

section Clock

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
open Classical in
def quietVisitCount (Q : Set S) (ω : ℕ → S) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω (k + 1) ∈ Q then quietVisitCount Q ω k + 1 else quietVisitCount Q ω k

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem quietVisitCount_le (Q : Set S) (ω : ℕ → S) (k : ℕ) :
    quietVisitCount Q ω k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [quietVisitCount]
    split_ifs <;> omega

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
private theorem quietVisitCount_invariant (Q : Set S) (ω : ℕ → S) (k : ℕ) :
    ∃ j ≤ k, quietVisitTime Q (quietVisitCount Q ω k) ω = j ∧
      ∀ i, j < i → i ≤ k → ω i ∉ Q := by
  classical
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, fun i hi hle => by omega⟩
  | succ k ih =>
    obtain ⟨j, hj, htime, hafter⟩ := ih
    rw [quietVisitCount]
    by_cases hk : ω (k + 1) ∈ Q
    · rw [ite_eq_left hk, quietVisitTime, quietNextVisitTime, htime]
      have h : hit Q (j + 1) ω = (k + 1 : ℕ) := by
        apply (hit_eq_nat_iff Q ω (j + 1) (k + 1)).2
        exact ⟨by omega, hk, fun i hi hlt => hafter i (by omega) (by omega)⟩
      exact ⟨k + 1, le_rfl, h, fun i hi hle => by omega⟩
    · rw [ite_eq_right hk]
      refine ⟨j, Nat.le_succ_of_le hj, htime, ?_⟩
      intro i hi hle
      rcases Nat.le_or_eq_of_le_succ hle with h | rfl
      · exact hafter i hi h
      · exact hk

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem quietVisitTime_at_count {Q : Set S} {ω : ℕ → S} {k : ℕ} (hquiet : ω k ∈ Q) :
    quietVisitTime Q (quietVisitCount Q ω k) ω = (k : WithTop ℕ) := by
  obtain ⟨j, hj, ht, hafter⟩ := quietVisitCount_invariant Q ω k
  have heq : j = k := le_antisymm hj (le_of_not_gt (fun h => hafter k h le_rfl hquiet))
  rwa [heq] at ht

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem quietLostTime_eq_sum_indicator (Q : Set S) (ω : ℕ → S) (k : ℕ) :
    ((k - quietVisitCount Q ω k : ℕ) : ℝ) =
      ∑ i ∈ range k, {w : ℕ → S | w (i + 1) ∉ Q}.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  induction k with
  | zero => simp [quietVisitCount]
  | succ k ih =>
    rw [quietVisitCount, sum_range_succ, ← ih]
    by_cases hk : ω (k + 1) ∈ Q
    · rw [ite_eq_left hk, show k + 1 - (quietVisitCount Q ω k + 1) = k - quietVisitCount Q ω k
        by omega]
      simp [Set.indicator, hk]
    · have hcount := quietVisitCount_le Q ω k
      rw [ite_eq_right hk, show k + 1 - quietVisitCount Q ω k = (k - quietVisitCount Q ω k) + 1
        by omega]
      simp [Set.indicator, hk]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem originalClock_eq_quietVisit_of_constant_window {Q : Set S} {ω : ℕ → S}
    (v : ℕ → Q) {k d : ℕ} (hquiet : ω k ∈ Q) (hloss : k - quietVisitCount Q ω k ≤ d)
    (hvalid : ∀ i ≤ k, ω ∈ quietVisitAt Q i (v i))
    (hwindow : ∀ i ∈ Icc (k - d) k, v i = v (k - d)) :
    ω k = (v (k - d) : S) := by
  let j := quietVisitCount Q ω k
  have hj : j ≤ k := quietVisitCount_le Q ω k
  have hj' : k - d ≤ j := by
    change k - j ≤ d at hloss
    omega
  obtain ⟨n, hn, hval⟩ := hvalid j hj
  have heq : n = k :=
    WithTop.coe_injective (hn.symm.trans (quietVisitTime_at_count hquiet))
  have hsame := hwindow j (mem_Icc.mpr ⟨hj', hj⟩)
  rw [heq, hsame] at hval
  exact hval

end Clock

end

end Rhone.MarkovChain.DiscreteProcess
