/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaPrefixTV
public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Rhone.Statistics.DependentPairedTest.FiniteProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Pedigree breakdown dichotomy for linked multi-locus inference -/

@[expose] public section

open scoped BigOperators
open Filter Topology MeasureTheory

namespace Rhone.Statistics.InformationLimits

open Rhone.Coalescent.PedigreeConditioning
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest

inductive MatingSystem where
  | selfing (N : ℕ)
  | monoecy (N : ℕ)
  | twoSex (Nf Nm : ℕ)
  deriving DecidableEq, Repr

def MatingSystem.Valid : MatingSystem → Prop
  | .selfing N => 0 < N
  | .monoecy N => 0 < N
  | .twoSex Nf Nm => 0 < Nf ∧ 0 < Nm

noncomputable def effectiveSize : MatingSystem → ℝ
  | .selfing N => (N : ℝ)
  | .monoecy N => (N : ℝ)
  | .twoSex Nf Nm => 4 * (Nf : ℝ) * (Nm : ℝ) / ((Nf : ℝ) + (Nm : ℝ))

def censusSize : MatingSystem → ℕ
  | .selfing N => N
  | .monoecy N => N
  | .twoSex Nf Nm => Nf + Nm

theorem effectiveSize_pos {m : MatingSystem} (hm : m.Valid) : 0 < effectiveSize m := by
  cases m with
  | selfing N =>
    exact Nat.cast_pos.mpr hm
  | monoecy N =>
    exact Nat.cast_pos.mpr hm
  | twoSex Nf Nm =>
    have hf : (0 : ℝ) < (Nf : ℝ) := Nat.cast_pos.mpr hm.1
    have hm' : (0 : ℝ) < (Nm : ℝ) := Nat.cast_pos.mpr hm.2
    unfold effectiveSize
    positivity

theorem effectiveSize_le_censusSize (m : MatingSystem) :
    effectiveSize m ≤ (censusSize m : ℝ) := by
  cases m with
  | selfing N =>
    exact le_rfl
  | monoecy N =>
    exact le_rfl
  | twoSex Nf Nm =>
    simp only [effectiveSize, censusSize, Nat.cast_add]
    by_cases hsum : (Nf : ℝ) + (Nm : ℝ) = 0
    · rw [hsum, div_zero]
    · have hpos : 0 < (Nf : ℝ) + (Nm : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hsum)
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg ((Nf : ℝ) - (Nm : ℝ))]

theorem effectiveSize_twoSex_eq_census_iff (Nf Nm : ℕ) :
    effectiveSize (.twoSex Nf Nm) = (censusSize (.twoSex Nf Nm) : ℝ) ↔ Nf = Nm := by
  simp only [effectiveSize, censusSize, Nat.cast_add]
  constructor
  · intro h
    by_cases hsum : (Nf : ℝ) + (Nm : ℝ) = 0
    · have hf : Nf = 0 := by
        have h0 : (Nf : ℝ) = 0 := by
          linarith [show (0 : ℝ) ≤ (Nf : ℝ) by positivity,
            show (0 : ℝ) ≤ (Nm : ℝ) by positivity]
        exact_mod_cast h0
      have hm : Nm = 0 := by
        have h0 : (Nm : ℝ) = 0 := by
          linarith [show (0 : ℝ) ≤ (Nf : ℝ) by positivity,
            show (0 : ℝ) ≤ (Nm : ℝ) by positivity]
        exact_mod_cast h0
      rw [hf, hm]
    · have hpos : 0 < (Nf : ℝ) + (Nm : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hsum)
      have hmul : 4 * (Nf : ℝ) * (Nm : ℝ) = ((Nf : ℝ) + (Nm : ℝ)) * ((Nf : ℝ) + (Nm : ℝ)) :=
        (div_eq_iff (ne_of_gt hpos)).mp h
      have hsq : ((Nf : ℝ) - (Nm : ℝ)) ^ 2 = 0 := by linarith
      have hsub : (Nf : ℝ) - (Nm : ℝ) = 0 := sq_eq_zero_iff.mp hsq
      have heq : (Nf : ℝ) = (Nm : ℝ) := sub_eq_zero.mp hsub
      exact_mod_cast heq
  · rintro rfl
    by_cases h0 : (Nf : ℝ) = 0
    · simp [h0]
    · field_simp [h0]
      ring

section FiniteTV

variable {Y : Type*} [Fintype Y]

theorem totalVariation_nonneg (P Q : Law Y) : 0 ≤ totalVariation P Q := by
  unfold totalVariation
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem totalVariation_le_one (P Q : Law Y) : totalVariation P Q ≤ 1 := by
  unfold totalVariation
  have hsum : ∑ x : Y, |P.mass x - Q.mass x| ≤ 2 := by
    calc
      ∑ x : Y, |P.mass x - Q.mass x|
          ≤ ∑ x : Y, (P.mass x + Q.mass x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc
              |P.mass x - Q.mass x| ≤ |P.mass x| + |Q.mass x| := abs_sub _ _
              _ = P.mass x + Q.mass x := by
                rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)]
      _ = (∑ x : Y, P.mass x) + ∑ x : Y, Q.mass x := Finset.sum_add_distrib
      _ = 2 := by rw [P.total, Q.total]; norm_num
  linarith

theorem totalVariation_triangle (P Q R : Law Y) :
    totalVariation P R ≤ totalVariation P Q + totalVariation Q R := by
  unfold totalVariation
  have hsum :
      ∑ x : Y, |P.mass x - R.mass x| ≤
        (∑ x : Y, |P.mass x - Q.mass x|) + ∑ x : Y, |Q.mass x - R.mass x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le (P.mass x) (Q.mass x) (R.mass x)
  linarith

theorem probability_eq_rejection_indicator (P : Law Y) (E : Y → Prop) :
    probability P E = rejection P (fun y => by classical exact if E y then 1 else 0) := by
  classical
  unfold probability rejection
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : E y <;> simp [h]

theorem probability_nonneg (P : Law Y) (E : Y → Prop) : 0 ≤ probability P E := by
  classical
  unfold probability
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact P.nonneg y
  · exact le_rfl

theorem probability_le_one (P : Law Y) (E : Y → Prop) : probability P E ≤ 1 := by
  have hcomp := probability_complement P E
  have hnn := probability_nonneg P (fun y => ¬ E y)
  linarith

theorem abs_probability_sub_le_totalVariation (P Q : Law Y) (E : Y → Prop) :
    |probability P E - probability Q E| ≤ totalVariation P Q := by
  classical
  rw [probability_eq_rejection_indicator P E, probability_eq_rejection_indicator Q E]
  refine rejection_difference_le P Q (fun y => if E y then 1 else 0) fun y => ?_
  split_ifs <;> norm_num

theorem probability_sub_le_totalVariation (P Q : Law Y) (E : Y → Prop) :
    probability P E - probability Q E ≤ totalVariation P Q :=
  (le_abs_self _).trans (abs_probability_sub_le_totalVariation P Q E)

end FiniteTV

theorem pedigree_pair_two_locus_prefix_tv_le
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (s : MendelReplicaState I (Fin 2) (Fin 2)) (T : ℕ)
    (event : Set (Fin T → Setoid (Fin 2) × Setoid (Fin 2))) :
    |((mendelReplicaChain I (Fin 2) (Fin 2)).pathLaw s).real
        {w | (fun i : Fin T => mendelReplicaPartition (w i.val)) ∈ event} -
      ((mendelIndependentReplicaChain I (Fin 2) (Fin 2)).pathLaw s).real
        {w | (fun i : Fin T => mendelReplicaPartition (w i.val)) ∈ event}| ≤
      (8 / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount s + 4 * (T : ℝ) / (Fintype.card I : ℝ)) := by
  have h := abs_mendelReplica_partition_prefix_probability_sub_independent_le s T event
  refine h.trans_eq ?_
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

theorem multilocus_tv_telescoping_le {Y : Type*} [Fintype Y] :
    ∀ (L : ℕ) (H : Fin (L + 1) → Law Y) {ε : Fin L → ℝ},
      (∀ i : Fin L, totalVariation (H i.castSucc) (H i.succ) ≤ ε i) →
      totalVariation (H 0) (H (Fin.last L)) ≤ ∑ i : Fin L, ε i
  | 0, H, _, _ => by
    simp [totalVariation]
  | L + 1, H, ε, hstep => by
    have ih := multilocus_tv_telescoping_le L (fun j => H j.castSucc)
      (ε := fun j => ε j.castSucc) (fun j => hstep j.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have hlast : totalVariation (H (Fin.last L).castSucc) (H (Fin.last (L + 1))) ≤
        ε (Fin.last L) := by
      simpa using hstep (Fin.last L)
    have htri := totalVariation_triangle (H 0) (H (Fin.last L).castSucc) (H (Fin.last (L + 1)))
    rw [Fin.sum_univ_castSucc]
    linarith

theorem pedigree_tv_upper_of_small_L_log_N {Y : Type*} [Fintype Y]
    (L : ℕ) (P_ped P_indep : Law Y) (H : Fin (L + 1) → Law Y)
    {C N N_e : ℝ}
    (h0 : H 0 = P_ped) (hL : H (Fin.last L) = P_indep)
    (hstep : ∀ i : Fin L,
      totalVariation (H i.castSucc) (H i.succ) ≤ C * Real.log N / N_e) :
    totalVariation P_ped P_indep ≤ C * (L : ℝ) * Real.log N / N_e := by
  rw [← h0, ← hL]
  have htel := multilocus_tv_telescoping_le L H (ε := fun _ => C * Real.log N / N_e) hstep
  refine htel.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem pedigree_upper_regime_tendsto_zero
    (L : ℕ → ℕ) (N N_e tv : ℕ → ℝ) {C : ℝ}
    (h_nonneg : ∀ᶠ n in atTop, 0 ≤ tv n)
    (h_upper : ∀ᶠ n in atTop, tv n ≤ C * (L n : ℝ) * Real.log (N n) / N_e n)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n) / N_e n) atTop (nhds 0)) :
    Tendsto tv atTop (nhds 0) := by
  have h_mul : Tendsto (fun n => C * ((L n : ℝ) * Real.log (N n) / N_e n)) atTop (nhds 0) := by
    simpa using h_ratio.const_mul C
  have h_upper' : ∀ᶠ n in atTop, tv n ≤ C * ((L n : ℝ) * Real.log (N n) / N_e n) := by
    filter_upwards [h_upper] with n hn
    linarith [show C * ((L n : ℝ) * Real.log (N n) / N_e n) =
      C * (L n : ℝ) * Real.log (N n) / N_e n by ring]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_mul h_nonneg h_upper'

section PedigreeTree

variable {V : Type*} [DecidableEq V]

def parentSet (parents : V → V × V) (S : Finset V) : Finset V :=
  S.biUnion fun v => {(parents v).1, (parents v).2}

def ancestorsAt (parents : V → V × V) : ℕ → Finset V → Finset V
  | 0, S => S
  | g + 1, S => parentSet parents (ancestorsAt parents g S)

def ancestorsWithin (parents : V → V × V) (k : ℕ) (S : Finset V) : Finset V :=
  (Finset.range (k + 1)).biUnion fun g => ancestorsAt parents g S

theorem card_parentSet_le (parents : V → V × V) (S : Finset V) :
    (parentSet parents S).card ≤ 2 * S.card := by
  calc
    (parentSet parents S).card
        ≤ ∑ v ∈ S, ({(parents v).1, (parents v).2} : Finset V).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, 2 := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * S.card := by simp [mul_comm]

theorem card_ancestorsAt_le (parents : V → V × V) (g : ℕ) (S : Finset V) :
    (ancestorsAt parents g S).card ≤ 2 ^ g * S.card := by
  induction g with
  | zero =>
    simp [ancestorsAt]
  | succ g ih =>
    calc
      (ancestorsAt parents (g + 1) S).card
          ≤ 2 * (ancestorsAt parents g S).card := card_parentSet_le parents _
      _ ≤ 2 * (2 ^ g * S.card) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (g + 1) * S.card := by ring

private theorem sum_range_two_pow (k : ℕ) :
    ∑ g ∈ Finset.range (k + 1), (2 : ℕ) ^ g = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

theorem card_ancestorsWithin_le (parents : V → V × V) (k : ℕ) (v : V) :
    (ancestorsWithin parents k {v}).card ≤ 2 ^ (k + 1) - 1 := by
  calc
    (ancestorsWithin parents k {v}).card
        ≤ ∑ g ∈ Finset.range (k + 1), (ancestorsAt parents g {v}).card := Finset.card_biUnion_le
    _ ≤ ∑ g ∈ Finset.range (k + 1), 2 ^ g := by
      refine Finset.sum_le_sum fun g _ => ?_
      simpa using card_ancestorsAt_le parents g {v}
    _ = 2 ^ (k + 1) - 1 := sum_range_two_pow k

theorem card_ancestor_pairs_at_le (parents : V → V × V) (g : ℕ) (u v : V) :
    ((ancestorsAt parents g {u}) ×ˢ (ancestorsAt parents g {v})).card ≤ 4 ^ g := by
  rw [Finset.card_product]
  calc
    (ancestorsAt parents g {u}).card * (ancestorsAt parents g {v}).card
        ≤ 2 ^ g * 2 ^ g := by
          refine Nat.mul_le_mul ?_ ?_
          · simpa using card_ancestorsAt_le parents g {u}
          · simpa using card_ancestorsAt_le parents g {v}
    _ = 4 ^ g := by
      rw [← mul_pow]
      norm_num

private theorem three_mul_sum_Icc_four_pow (k : ℕ) :
    3 * ∑ g ∈ Finset.Icc 1 k, (4 : ℝ) ^ g = (4 : ℝ) ^ (k + 1) - 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext g
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
    ring

theorem card_ancestor_pairs_le (parents : V → V × V) (k : ℕ) (u v : V) :
    (∑ g ∈ Finset.Icc 1 k,
      (((ancestorsAt parents g {u}) ×ˢ (ancestorsAt parents g {v})).card : ℝ)) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k := by
  have h1 :
      (∑ g ∈ Finset.Icc 1 k,
        (((ancestorsAt parents g {u}) ×ˢ (ancestorsAt parents g {v})).card : ℝ)) ≤
      ∑ g ∈ Finset.Icc 1 k, (4 : ℝ) ^ g := by
    refine Finset.sum_le_sum fun g _ => ?_
    exact_mod_cast card_ancestor_pairs_at_le parents g u v
  have h2 : ∑ g ∈ Finset.Icc 1 k, (4 : ℝ) ^ g ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ k := by
    have h3 := three_mul_sum_Icc_four_pow k
    have hpow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
    linarith
  exact h1.trans h2

end PedigreeTree

section BreakdownMechanism

variable {X : Type*} [Fintype X]

theorem probability_iid_forall (Q : Law X) (L : ℕ) (A : X → Prop) :
    probability (iid Q L) (fun ω => ∀ i : Fin L, A (ω i)) = (probability Q A) ^ L := by
  classical
  let f : X → ℝ := fun x => if A x then 1 else 0
  have h1 : probability (iid Q L) (fun ω => ∀ i : Fin L, A (ω i)) =
      rejection (iid Q L) (fun ω => ∏ i : Fin L, f (ω i)) := by
    unfold probability rejection
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ i : Fin L, A (ω i)
    · simp only [ite_eq_left h]
      have hprod : ∏ i : Fin L, f (ω i) = 1 :=
        Finset.prod_eq_one fun i _ => ite_eq_left (h i)
      rw [hprod, mul_one]
    · simp only [ite_eq_right h]
      have hne : ∃ i : Fin L, ¬ A (ω i) := by
        push Not at h
        exact h
      obtain ⟨i, hi⟩ := hne
      have hprod : ∏ j : Fin L, f (ω j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      rw [hprod, mul_zero]
  rw [h1, expectation_product]
  have hf : rejection Q f = probability Q A := by
    unfold probability rejection f
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : A x <;> simp [hx]
  simp [hf]

theorem pedigree_no_recent_coalescence_lower {L : ℕ}
    (P_ped : Law (Fin L → X))
    (recentCoal : X → Prop) (sharedPedAnc : (Fin L → X) → Prop)
    {C N : ℝ} {k : ℕ}
    (h_impl : ∀ ω, (∃ i : Fin L, recentCoal (ω i)) → sharedPedAnc ω)
    (h_anc : probability P_ped sharedPedAnc ≤ C * (4 : ℝ) ^ k / N) :
    1 - C * (4 : ℝ) ^ k / N ≤
      probability P_ped (fun ω => ∀ i : Fin L, ¬ recentCoal (ω i)) := by
  have h_exists : probability P_ped (fun ω => ∃ i : Fin L, recentCoal (ω i)) ≤
      C * (4 : ℝ) ^ k / N :=
    (probability_mono P_ped h_impl).trans h_anc
  have h_eq : (fun ω : Fin L → X => ∀ i : Fin L, ¬ recentCoal (ω i)) =
      fun ω => ¬ (∃ i : Fin L, recentCoal (ω i)) := by
    funext ω
    exact propext not_exists.symm
  rw [h_eq, probability_complement]
  linarith

theorem indep_no_recent_coalescence_pow_upper (Q : Law X) (L : ℕ)
    (recentCoal : X → Prop) {c N_e : ℝ} {k : ℕ}
    (h_coal : c * (k : ℝ) / N_e ≤ probability Q recentCoal) :
    probability (iid Q L) (fun ω => ∀ i : Fin L, ¬ recentCoal (ω i)) ≤
      (1 - c * (k : ℝ) / N_e) ^ L := by
  rw [probability_iid_forall Q L (fun x => ¬ recentCoal x), probability_complement]
  have h_nonneg : 0 ≤ 1 - probability Q recentCoal := by
    linarith [probability_le_one Q recentCoal]
  exact pow_le_pow_left₀ h_nonneg (by linarith) L

theorem indep_no_recent_coalescence_upper (Q : Law X) (L : ℕ)
    (recentCoal : X → Prop) {c N_e : ℝ} {k : ℕ}
    (h_coal : c * (k : ℝ) / N_e ≤ probability Q recentCoal) :
    probability (iid Q L) (fun ω => ∀ i : Fin L, ¬ recentCoal (ω i)) ≤
      Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) := by
  have hpow := indep_no_recent_coalescence_pow_upper Q L recentCoal h_coal
  have h_le_one : c * (k : ℝ) / N_e ≤ 1 := h_coal.trans (probability_le_one Q recentCoal)
  have h_base_nn : 0 ≤ 1 - c * (k : ℝ) / N_e := by linarith
  have h_base_exp : 1 - c * (k : ℝ) / N_e ≤ Real.exp (-(c * (k : ℝ) / N_e)) := by
    linarith [Real.add_one_le_exp (-(c * (k : ℝ) / N_e))]
  calc
    probability (iid Q L) (fun ω => ∀ i : Fin L, ¬ recentCoal (ω i))
        ≤ (1 - c * (k : ℝ) / N_e) ^ L := hpow
    _ ≤ (Real.exp (-(c * (k : ℝ) / N_e))) ^ L := pow_le_pow_left₀ h_base_nn h_base_exp L
    _ = Real.exp ((L : ℝ) * -(c * (k : ℝ) / N_e)) := (Real.exp_nat_mul _ L).symm
    _ = Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) := by congr 1; ring

theorem pedigree_tv_lower_of_large_L_log_N {L : ℕ}
    (P_ped : Law (Fin L → X)) (Q : Law X)
    (recentCoal : X → Prop) (sharedPedAnc : (Fin L → X) → Prop)
    {C c N N_e : ℝ} {k : ℕ}
    (h_impl : ∀ ω, (∃ i : Fin L, recentCoal (ω i)) → sharedPedAnc ω)
    (h_anc : probability P_ped sharedPedAnc ≤ C * (4 : ℝ) ^ k / N)
    (h_coal : c * (k : ℝ) / N_e ≤ probability Q recentCoal) :
    1 - C * (4 : ℝ) ^ k / N - Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) ≤
      totalVariation P_ped (iid Q L) := by
  let E : (Fin L → X) → Prop := fun ω => ∀ i : Fin L, ¬ recentCoal (ω i)
  have h_ped := pedigree_no_recent_coalescence_lower P_ped recentCoal sharedPedAnc h_impl h_anc
  have h_ind := indep_no_recent_coalescence_upper Q L recentCoal h_coal
  have h_tv := probability_sub_le_totalVariation P_ped (iid Q L) E
  linarith

end BreakdownMechanism

section MeasureBreakdown

noncomputable def measureTV {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ (s : Set α) (_ : MeasurableSet s), |μ.real s - ν.real s|

private theorem probReal_le_one' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

theorem abs_measureReal_sub_le_measureTV {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ measureTV μ ν := by
  have hbound : ∀ t : Set α, |μ.real t - ν.real t| ≤ 1 := fun t => by
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := t),
      measureReal_nonneg (μ := ν) (s := t),
      probReal_le_one' μ t, probReal_le_one' ν t]
  have hbdd1 : ∀ t : Set α,
      BddAbove (Set.range fun (_ : MeasurableSet t) => |μ.real t - ν.real t|) :=
    fun t => ⟨1, by rintro y ⟨_, rfl⟩; exact hbound t⟩
  have hbdd2 : BddAbove (Set.range fun t : Set α =>
      ⨆ (_ : MeasurableSet t), |μ.real t - ν.real t|) := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, rfl⟩
    dsimp only
    by_cases ht : MeasurableSet t
    · have : Nonempty (MeasurableSet t) := ⟨ht⟩
      exact ciSup_le fun _ => hbound t
    · have : IsEmpty (MeasurableSet t) := ⟨ht⟩
      simp
  calc
    |μ.real s - ν.real s|
        ≤ ⨆ (_ : MeasurableSet s), |μ.real s - ν.real s| := le_ciSup (hbdd1 s) hs
    _ ≤ measureTV μ ν := le_ciSup hbdd2 s

theorem pedigree_measure_tv_lower {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ_ped : Measure (Fin L → Ω)) [IsProbabilityMeasure μ_ped]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {recentCoal : Set Ω} (h_meas : MeasurableSet recentCoal)
    {sharedPedAnc : Set (Fin L → Ω)}
    {C c N N_e : ℝ} {k : ℕ}
    (h_impl : (Set.pi Set.univ fun _ : Fin L => recentCoalᶜ)ᶜ ⊆ sharedPedAnc)
    (h_anc : μ_ped.real sharedPedAnc ≤ C * (4 : ℝ) ^ k / N)
    (h_coal : c * (k : ℝ) / N_e ≤ ν.real recentCoal) :
    1 - C * (4 : ℝ) ^ k / N - Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) ≤
      measureTV μ_ped (Measure.pi fun _ : Fin L => ν) := by
  let E : Set (Fin L → Ω) := Set.pi Set.univ fun _ : Fin L => recentCoalᶜ
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ => h_meas.compl
  have h_ped_compl : μ_ped.real Eᶜ ≤ C * (4 : ℝ) ^ k / N :=
    (measureReal_mono h_impl).trans h_anc
  have h_ped : 1 - C * (4 : ℝ) ^ k / N ≤ μ_ped.real E := by
    have hcomp := probReal_compl_eq_one_sub (μ := μ_ped) hE_meas
    linarith
  have h_ind_eq : (Measure.pi fun _ : Fin L => ν).real E = (1 - ν.real recentCoal) ^ L := by
    rw [measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1
    rw [← measureReal_def, probReal_compl_eq_one_sub h_meas]
  have h_ind : (Measure.pi fun _ : Fin L => ν).real E ≤
      Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) := by
    rw [h_ind_eq]
    have h_nn : 0 ≤ 1 - ν.real recentCoal := by linarith [probReal_le_one' ν recentCoal]
    have h_le_one : c * (k : ℝ) / N_e ≤ 1 := h_coal.trans (probReal_le_one' ν recentCoal)
    have h_base_nn : 0 ≤ 1 - c * (k : ℝ) / N_e := by linarith
    have h_base_exp : 1 - c * (k : ℝ) / N_e ≤ Real.exp (-(c * (k : ℝ) / N_e)) := by
      linarith [Real.add_one_le_exp (-(c * (k : ℝ) / N_e))]
    calc
      (1 - ν.real recentCoal) ^ L
          ≤ (1 - c * (k : ℝ) / N_e) ^ L := pow_le_pow_left₀ h_nn (by linarith) L
      _ ≤ (Real.exp (-(c * (k : ℝ) / N_e))) ^ L := pow_le_pow_left₀ h_base_nn h_base_exp L
      _ = Real.exp ((L : ℝ) * -(c * (k : ℝ) / N_e)) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp (-c * (k : ℝ) * (L : ℝ) / N_e) := by congr 1; ring
  have h_tv : μ_ped.real E - (Measure.pi fun _ : Fin L => ν).real E ≤
      measureTV μ_ped (Measure.pi fun _ : Fin L => ν) :=
    (le_abs_self _).trans (abs_measureReal_sub_le_measureTV μ_ped _ hE_meas)
  linarith

end MeasureBreakdown

noncomputable def horizonK (N : ℕ) : ℕ :=
  Nat.floor (Real.log (N : ℝ) / (4 * Real.log 4))

theorem four_pow_horizonK_div_le {N : ℕ} (hN : 1 ≤ N) :
    (4 : ℝ) ^ (horizonK N) / (N : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have harg_nn : 0 ≤ Real.log (N : ℝ) / (4 * Real.log 4) := by positivity
  have hk_le : (horizonK N : ℝ) ≤ Real.log (N : ℝ) / (4 * Real.log 4) :=
    Nat.floor_le harg_nn
  have hmul : (horizonK N : ℝ) * Real.log 4 ≤ Real.log (N : ℝ) * (1 / 4 : ℝ) := by
    have h1 : (horizonK N : ℝ) * (4 * Real.log 4) ≤ Real.log (N : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hk_le
    linarith
  have hexp : (4 : ℝ) ^ (horizonK N) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (4 : ℝ) (horizonK N),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos hNpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiv : (4 : ℝ) ^ (horizonK N) / (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right hexp hNpos.le
  refine hdiv.trans_eq ?_
  calc
    (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)
        = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (N : ℝ) ^ ((1 / 4 : ℝ) - 1) := (Real.rpow_sub hNpos _ _).symm
    _ = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by norm_num

private theorem tendsto_rpow_neg_three_quarters_atTop
    (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => (f n) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) := by
  have hlog : Tendsto (fun n => Real.log (f n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hf
  have hmul : Tendsto (fun n => Real.log (f n) * (-(3 / 4 : ℝ))) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (by norm_num : -(3 / 4 : ℝ) < 0) hlog
  have hexp : Tendsto (fun n => Real.exp (Real.log (f n) * (-(3 / 4 : ℝ)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  refine hexp.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  exact (Real.rpow_def_of_pos hn _).symm

theorem pedigree_breakdown_dichotomy_tendsto_one
    (L N : ℕ → ℕ) (N_e tv : ℕ → ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h_le_one : ∀ᶠ n in atTop, tv n ≤ 1)
    (h_lower : ∀ᶠ n in atTop,
      1 - C * (4 : ℝ) ^ (horizonK (N n)) / (N n : ℝ) -
        Real.exp (-c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n) ≤ tv n)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / N_e n) atTop atTop) :
    Tendsto tv atTop (nhds 1) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h_rpow : Tendsto (fun n => C * (N n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_three_quarters_atTop (fun n => (N n : ℝ)) hN).const_mul C
  have h_alpha_pos : 0 < c / (8 * Real.log 4) := by positivity
  have h_scaled :
      Tendsto (fun n => (c / (8 * Real.log 4)) *
        ((L n : ℝ) * Real.log (N n : ℝ) / N_e n)) atTop atTop :=
    Tendsto.const_mul_atTop h_alpha_pos h_ratio
  have h_exp_arg :
      Tendsto (fun n => -c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n) atTop atBot := by
    have h_neg :
        Tendsto (fun n => -((c / (8 * Real.log 4)) *
          ((L n : ℝ) * Real.log (N n : ℝ) / N_e n))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h_scaled
    refine tendsto_atBot_mono' atTop ?_ h_neg
    have h_log_large : ∀ᶠ n in atTop, 8 * Real.log 4 ≤ Real.log (N n : ℝ) :=
      (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (8 * Real.log 4)
    have h_ratio_pos : ∀ᶠ n in atTop, 0 < (L n : ℝ) * Real.log (N n : ℝ) / N_e n :=
      h_ratio.eventually_gt_atTop 0
    filter_upwards [h_log_large, h_ratio_pos] with n hlog hrat
    have hlog_pos : 0 < Real.log (N n : ℝ) := by linarith
    have h_prod_nn : 0 ≤ (L n : ℝ) * Real.log (N n : ℝ) := by positivity
    have hNe_pos : 0 < N_e n := by
      by_contra hle
      push Not at hle
      have hdiv_np : (L n : ℝ) * Real.log (N n : ℝ) / N_e n ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos h_prod_nn hle
      linarith
    have hu_ge : 2 ≤ Real.log (N n : ℝ) / (4 * Real.log 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hk_ge : Real.log (N n : ℝ) / (8 * Real.log 4) ≤ (horizonK (N n) : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (Real.log (N n : ℝ) / (4 * Real.log 4))
      change Real.log (N n : ℝ) / (4 * Real.log 4) - 1 < (horizonK (N n) : ℝ) at hfl
      have hhalf : Real.log (N n : ℝ) / (8 * Real.log 4) =
          (Real.log (N n : ℝ) / (4 * Real.log 4)) / 2 := by ring
      linarith
    have hL_nn : 0 ≤ (L n : ℝ) := Nat.cast_nonneg (L n)
    have h_ineq :
        (c / (8 * Real.log 4)) * ((L n : ℝ) * Real.log (N n : ℝ) / N_e n) ≤
          c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n := by
      have h1 :
          c * (Real.log (N n : ℝ) / (8 * Real.log 4)) * (L n : ℝ) / N_e n ≤
            c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n := by
        refine div_le_div_of_nonneg_right ?_ hNe_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge hc.le) hL_nn
      refine le_trans ?_ h1
      apply le_of_eq
      ring
    have hneg_eq : -c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n =
        -(c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n) := by ring
    linarith
  have h_exp :
      Tendsto (fun n => Real.exp (-c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n))
        atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_exp_arg
  have h_lb_tendsto :
      Tendsto (fun n => 1 - C * (N n : ℝ) ^ (-(3 / 4 : ℝ)) -
        Real.exp (-c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub h_rpow).sub h_exp
  have h_lb_le :
      ∀ᶠ n in atTop,
        1 - C * (N n : ℝ) ^ (-(3 / 4 : ℝ)) -
          Real.exp (-c * (horizonK (N n) : ℝ) * (L n : ℝ) / N_e n) ≤ tv n := by
    filter_upwards [hN.eventually_ge_atTop 1, h_lower] with n hN1 hlow
    have hN1_nat : 1 ≤ N n := by exact_mod_cast hN1
    have hpow := four_pow_horizonK_div_le hN1_nat
    have hCmul : C * ((4 : ℝ) ^ (horizonK (N n)) / (N n : ℝ)) ≤
        C * (N n : ℝ) ^ (-(3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow hC
    have heq : C * ((4 : ℝ) ^ (horizonK (N n)) / (N n : ℝ)) =
        C * (4 : ℝ) ^ (horizonK (N n)) / (N n : ℝ) := by ring
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb_tendsto tendsto_const_nhds h_lb_le h_le_one

theorem pedigree_law_breakdown_tendsto_one
    {X : ℕ → Type*} [∀ n, Fintype (X n)]
    (L N : ℕ → ℕ) (N_e : ℕ → ℝ)
    (P_ped : ∀ n, Law (Fin (L n) → X n)) (Q : ∀ n, Law (X n))
    (recentCoal : ∀ n, X n → Prop) (sharedPedAnc : ∀ n, (Fin (L n) → X n) → Prop)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h_impl : ∀ᶠ n in atTop, ∀ ω, (∃ i : Fin (L n), recentCoal n (ω i)) → sharedPedAnc n ω)
    (h_anc : ∀ᶠ n in atTop,
      probability (P_ped n) (sharedPedAnc n) ≤ C * (4 : ℝ) ^ (horizonK (N n)) / (N n : ℝ))
    (h_coal : ∀ᶠ n in atTop,
      c * (horizonK (N n) : ℝ) / N_e n ≤ probability (Q n) (recentCoal n))
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / N_e n) atTop atTop) :
    Tendsto (fun n => totalVariation (P_ped n) (iid (Q n) (L n))) atTop (nhds 1) := by
  refine pedigree_breakdown_dichotomy_tendsto_one L N N_e
    (fun n => totalVariation (P_ped n) (iid (Q n) (L n))) hC hc
    (Eventually.of_forall fun n => totalVariation_le_one (P_ped n) (iid (Q n) (L n)))
    ?_ hN h_ratio
  filter_upwards [h_impl, h_anc, h_coal] with n himpl hanc hcoal
  exact pedigree_tv_lower_of_large_L_log_N (P_ped n) (Q n) (recentCoal n) (sharedPedAnc n)
    himpl hanc hcoal

end Rhone.Statistics.InformationLimits
