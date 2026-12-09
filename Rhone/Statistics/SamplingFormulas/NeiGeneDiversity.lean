/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDTaggedSetExpectation
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance
public import Rhone.Probability.FiniteDivergence.Basic

/-!
# Nei's finite-sample gene diversity

Source: nei1978, p. 584, eq. (2); nei_roychoudhury1974, p. 382, eq. (11). -/

@[expose] public section

namespace Rhone.Statistics.NeiGeneDiversity

open Finset Rhone.MarkovChain

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

def collision (y : I → Z) (i j : I) : ℝ :=
  if i = j then 0 else if y i = y j then 1 else 0

def pairCount (s : Finset I) (y : I → Z) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, collision y i j

def powerSum (q : Z → ℝ) (k : ℕ) : ℝ := ∑ a, q a ^ k

omit [Fintype I] [Fintype Z] in
private theorem collision_symm (y : I → Z) (i j : I) :
    collision y i j = collision y j i := by
  by_cases e : i = j
  · subst j; rfl
  · by_cases h : y i = y j <;> simp [collision, e, Ne.symm e, h, eq_comm]

omit [Fintype I] in
private theorem collision_split {i j : I} (hij : i ≠ j) (y : I → Z) :
    collision y i j = ∑ a : Z, ∏ k ∈ ({i,j} : Finset I), if y k = a then (1 : ℝ) else 0 := by
  classical
  simp only [prod_pair hij, collision, ite_eq_right hij]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : y i = y j <;> simp [h, eq_comm]

omit [Fintype I] [Fintype Z] in
private theorem pairCount_insert {i : I} {s : Finset I} (hi : i ∉ s) (y : I → Z) :
    pairCount (insert i s) y = pairCount s y + 2 * ∑ j ∈ s, collision y i j := by
  simp_rw [pairCount, sum_insert hi, sum_add_distrib, show collision y i i = 0 by simp [collision],
    zero_add]
  rw [show ∑ j ∈ s, collision y j i = ∑ j ∈ s, collision y i j from
    sum_congr rfl fun j _ => collision_symm y j i]
  ring

theorem iidExpect_collision_times (q : Z → ℝ) (hq : ∑ a, q a = 1) {i j : I} (hij : i ≠ j)
    (f : (I → Z) → ℝ) :
    iidExpect q (fun y => collision y i j * f y) =
      ∑ a, q a ^ 2 * iidExpect q (fun y => f (taggedSetUpdate {i,j} a y)) := by
  simp_rw [collision_split hij, sum_mul, iidExpect_sum,
    iidExpect_indicator_eq_taggedSetUpdate q hq, card_pair hij]

private theorem iidExpect_collision (q : Z → ℝ) (hq : ∑ a, q a = 1) (i j : I) :
    iidExpect q (fun y => collision y i j) = if i = j then 0 else powerSum q 2 := by
  by_cases h : i = j
  · subst j
    simp [collision, iidExpect_const q hq]
  · have h' := iidExpect_collision_times q hq h (fun _ => 1)
    simpa only [mul_one, iidExpect_const q hq, ite_eq_right h, powerSum] using h'

omit [Fintype I] in
private theorem sum_off_diagonal (s : Finset I) (v : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else v) = (s.card : ℝ) * (s.card - 1 : ℝ) * v := by
  have he (i j : I) : (if i = j then 0 else v) = v - (if i = j then v else 0) := by
    by_cases h : i = j <;> simp [h]
  have row (i : I) (hi : i ∈ s) :
      (∑ j ∈ s, if i = j then 0 else v) = (s.card - 1 : ℝ) * v := by
    simp_rw [he, sum_sub_distrib]
    simp [hi, sub_mul]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  ring

theorem mean_pairCount (q : Z → ℝ) (hq : ∑ a, q a = 1) (s : Finset I) :
    iidExpect q (pairCount s) = (s.card : ℝ) * (s.card - 1 : ℝ) * powerSum q 2 := by
  change iidExpect q (fun y => ∑ i ∈ s, ∑ j ∈ s, collision y i j) = _
  rw [iidExpect_sum]
  simp_rw [iidExpect_sum, iidExpect_collision q hq]
  exact sum_off_diagonal s _

omit [Fintype I] [Fintype Z] in
private theorem forced_pairCount {t : Finset I} {i j : I} (hij : i ≠ j)
    (hi : i ∉ t) (hj : j ∉ t) (a : Z) (y : I → Z) :
    pairCount (insert i (insert j t)) (taggedSetUpdate {i,j} a y) =
      pairCount t y + 2 + 4 * ∑ k ∈ t, if y k = a then (1 : ℝ) else 0 := by
  let y' := taggedSetUpdate {i,j} a y
  have hsame {k : I} (hk : k ∈ t) : y' k = y k := by
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [y', taggedSetUpdate, hki, hkj]
  have hyi : y' i = a := by simp [y', taggedSetUpdate]
  have hyj : y' j = a := by simp [y', taggedSetUpdate]
  have hsum (l : I) (hl : l ∉ t) (ha : y' l = a) :
      (∑ k ∈ t, collision y' l k) = ∑ k ∈ t, if y k = a then 1 else 0 := by
    refine sum_congr rfl fun k hk => ?_
    have hne : l ≠ k := fun h => hl (h ▸ hk)
    simp [collision, hne, ha, hsame hk, eq_comm]
  have htt : pairCount t y' = pairCount t y := by
    unfold pairCount
    exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => by
      simp only [collision, hsame hk, hsame hl]
  change pairCount _ y' = _
  rw [pairCount_insert (by simp [hij, hi]), pairCount_insert hj, sum_insert hj, htt,
    hsum i hi hyi, hsum j hj hyj, show collision y' i j = 1 by simp [collision, hij, hyi, hyj]]
  ring

private theorem forced_pair_mean (q : Z → ℝ) (hq : ∑ a, q a = 1) (s : Finset I) {i j : I}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (a : Z) :
    iidExpect q (fun y => pairCount s (taggedSetUpdate {i,j} a y)) =
      ((s.card : ℝ)-2) * (s.card-3 : ℝ) * powerSum q 2 + 2 + 4 * (s.card-2 : ℝ) * q a := by
  let t := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have htj : j ∉ t := notMem_erase _ _
  have hti : i ∉ t := fun h => notMem_erase i s (mem_erase.mp h).2
  have hs : insert i (insert j t) = s := by
    rw [show insert j t = s.erase i from insert_erase hj', insert_erase hi]
  have hc : (s.card : ℝ) = t.card + 2 := by
    rw [← hs, card_insert_of_notMem (by simp [hij, hti]), card_insert_of_notMem htj]
    push_cast
    ring
  have he (y : I → Z) : pairCount s (taggedSetUpdate {i,j} a y) =
      pairCount t y + 2 + 4 * ∑ k ∈ t, if y k = a then (1 : ℝ) else 0 := by
    simpa only [hs] using forced_pairCount hij hti htj a y
  simp_rw [he, iidExpect_add, iidExpect_const q hq, iidExpect_const_mul, iidExpect_sum,
    iidExpect_atom_indicator q hq, mean_pairCount q hq, sum_const, nsmul_eq_mul, hc]
  ring

theorem second_moment_pairCount (q : Z → ℝ) (hq : ∑ a, q a = 1) (s : Finset I) :
    iidExpect q (fun y => pairCount s y ^ 2) =
      (s.card : ℝ) * (s.card-1 : ℝ) *
        ((s.card-2 : ℝ) * (s.card-3 : ℝ) * powerSum q 2 ^ 2 +
          4 * (s.card-2 : ℝ) * powerSum q 3 + 2 * powerSum q 2) := by
  let n := (s.card : ℝ)
  let v := (n-2) * (n-3) * powerSum q 2 ^ 2 + 4*(n-2)*powerSum q 3 + 2*powerSum q 2
  have hv {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
      iidExpect q (fun y => collision y i j * pairCount s y) = if i=j then 0 else v := by
    by_cases hij : i = j
    · subst j
      simp [collision, iidExpect_const q hq]
    rw [ite_eq_right hij, iidExpect_collision_times q hq hij]
    simp_rw [forced_pair_mean q hq s hi hj hij]
    have distribute (a : Z) : q a ^ 2 * ((n-2)*(n-3)*powerSum q 2 + 2 + 4*(n-2)*q a) =
        ((n-2)*(n-3)*powerSum q 2 + 2) * (q a)^2 + 4*(n-2)*(q a)^3 := by ring
    change (∑ a, q a ^ 2 * ((n-2)*(n-3)*powerSum q 2 + 2 + 4*(n-2)*q a)) = v
    simp_rw [distribute, sum_add_distrib, ← mul_sum]
    unfold v powerSum
    ring
  have expand (y : I → Z) : pairCount s y ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, collision y i j * pairCount s y := by
    rw [pow_two]
    nth_rw 1 [pairCount]
    simp_rw [sum_mul]
  simp_rw [expand, iidExpect_sum]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else v :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hv hi hj
    _ = _ := sum_off_diagonal s v

def sampledCount (s : Finset I) (y : I → Z) (a : Z) : ℝ :=
  ∑ i ∈ s, if y i = a then 1 else 0

omit [Fintype I] in
theorem sum_squared_counts (s : Finset I) (y : I → Z) :
    ∑ a : Z, sampledCount s y a ^ 2 = pairCount s y + s.card := by
  classical
  let J : I → Z → ℝ := fun i a => if y i = a then 1 else 0
  have hterm (i j : I) :
      (∑ a, J i a * J j a) = collision y i j + if i=j then 1 else 0 := by
    unfold J collision
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases h : i=j
    · subst j; simp
    · simp [h, eq_comm]
  have hdiag (i : I) (hi : i ∈ s) : (∑ j ∈ s, if i=j then (1 : ℝ) else 0) = 1 := by
    simp [hi]
  change (∑ a, (∑ i ∈ s, J i a) ^ 2) = _
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ a, J i a * J j a :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [hterm, sum_add_distrib, sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_one]
      rfl

noncomputable def geneDiversity (s : Finset I) (y : I → Z) : ℝ :=
  1 - pairCount s y / ((s.card : ℝ) * (s.card-1 : ℝ))

omit [Fintype I] in
theorem geneDiversity_frequency_formula (s : Finset I) (hn : 2 ≤ s.card) (y : I → Z) :
    geneDiversity s y = (s.card : ℝ)/(s.card-1 : ℝ) *
      (1 - ∑ a : Z, (sampledCount s y a / s.card)^2) := by
  have hpos : (1 : ℝ) < s.card := by exact_mod_cast hn
  have hn' : (s.card : ℝ) ≠ 0 := by linarith
  have hm : (s.card-1 : ℝ) ≠ 0 := by linarith
  simp_rw [div_pow, ← sum_div, sum_squared_counts]
  unfold geneDiversity
  field_simp
  ring

theorem geneDiversity_unbiased (p : Rhone.Probability.FiniteDivergence.FiniteLaw Z)
    (s : Finset I) (hn : 2 ≤ s.card) :
    iidExpect p.mass (geneDiversity s) = 1 - powerSum p.mass 2 := by
  have hpos : (1 : ℝ) < s.card := by exact_mod_cast hn
  have hn' : (s.card : ℝ) ≠ 0 := by linarith
  have hm : (s.card-1 : ℝ) ≠ 0 := by linarith
  change iidExpect p.mass (fun y => 1 - pairCount s y / _) = _
  simp_rw [div_eq_inv_mul, iidExpect_sub, iidExpect_const p.mass p.total, iidExpect_const_mul,
    mean_pairCount p.mass p.total]
  field_simp

theorem geneDiversity_variance (p : Rhone.Probability.FiniteDivergence.FiniteLaw Z)
    (s : Finset I) (hn : 2 ≤ s.card) :
    iidExpect p.mass (fun y => (geneDiversity s y - (1-powerSum p.mass 2))^2) =
      (2*powerSum p.mass 2 * (1-powerSum p.mass 2) +
       4*(s.card-2 : ℝ) * (powerSum p.mass 3 - powerSum p.mass 2^2)) /
        ((s.card : ℝ) * (s.card-1 : ℝ)) := by
  let n : ℝ := s.card
  let D := n*(n-1)
  have hpos : (1 : ℝ) < n := by
    dsimp [n]
    exact_mod_cast hn
  have hD : D ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  let f := powerSum p.mass 2
  have expand (y : I → Z) : (geneDiversity s y - (1-powerSum p.mass 2))^2 =
      (1/D^2) * pairCount s y ^ 2 - (2*f/D) * pairCount s y + f^2 := by
    change (1-pairCount s y/D-(1-f))^2 = _
    field_simp
    ring
  simp_rw [expand, iidExpect_add, iidExpect_sub, iidExpect_const_mul, iidExpect_const p.mass p.total,
    second_moment_pairCount p.mass p.total, mean_pairCount p.mass p.total]
  change 1/D^2 * (D * ((n-2)*(n-3)*f^2 + 4*(n-2)*powerSum p.mass 3 + 2*f)) -
    2*f/D*(D*f)+f^2 = (2*f*(1-f)+4*(n-2)*(powerSum p.mass 3-f^2))/D
  field_simp
  dsimp [D]
  ring

noncomputable def plugInDiversity (s : Finset I) (y : I → Z) : ℝ :=
  1 - ∑ a, (sampledCount s y a / s.card)^2

omit [Fintype I] in
theorem plugInDiversity_eq (s : Finset I) (hn : 2 ≤ s.card) (y : I → Z) :
    plugInDiversity s y = ((s.card-1 : ℝ) / s.card) * geneDiversity s y := by
  have hpos : (1 : ℝ) < s.card := by exact_mod_cast hn
  have hn' : (s.card : ℝ) ≠ 0 := by linarith
  have hm : (s.card-1 : ℝ) ≠ 0 := by linarith
  rw [geneDiversity_frequency_formula s hn]
  unfold plugInDiversity
  field_simp

theorem plugInDiversity_mean (p : Rhone.Probability.FiniteDivergence.FiniteLaw Z)
    (s : Finset I) (hn : 2 ≤ s.card) :
    iidExpect p.mass (plugInDiversity s) =
      ((s.card-1 : ℝ) / s.card) * (1-powerSum p.mass 2) := by
  change iidExpect p.mass (fun y => plugInDiversity s y) = _
  simp_rw [plugInDiversity_eq s hn, iidExpect_const_mul, geneDiversity_unbiased p s hn]

theorem plugInDiversity_variance (p : Rhone.Probability.FiniteDivergence.FiniteLaw Z)
    (s : Finset I) (hn : 2 ≤ s.card) :
    iidExpect p.mass (fun y => (plugInDiversity s y - iidExpect p.mass (plugInDiversity s))^2) =
      2*(s.card-1 : ℝ) / (s.card : ℝ)^3 *
        ((3-2*(s.card : ℝ))*powerSum p.mass 2^2 +
         2*(s.card-2 : ℝ)*powerSum p.mass 3 + powerSum p.mass 2) := by
  have hpos : (1 : ℝ) < s.card := by exact_mod_cast hn
  have hn' : (s.card : ℝ) ≠ 0 := by linarith
  have hm : (s.card-1 : ℝ) ≠ 0 := by linarith
  simp_rw [plugInDiversity_mean p s hn, plugInDiversity_eq s hn, ← mul_sub, mul_pow,
    iidExpect_const_mul, geneDiversity_variance p s hn]
  field_simp
  ring

end Rhone.Statistics.NeiGeneDiversity
