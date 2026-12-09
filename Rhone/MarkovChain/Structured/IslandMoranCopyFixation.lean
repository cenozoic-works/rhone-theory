/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandMoranReproductiveValue

/-! # Neutral fixation for a directed single-copy replacement process

An event (i,j) replaces slot i by the pre-event allele of slot j.
The event distribution is independent of the alleles. Self-copying events
count as attempts. A positive copying tree rooted at one slot gives a path
to consensus from every assignment of two alleles.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DirectedCopying

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Law (I : Type*) [Fintype I] where
  mass : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ mass i j
  total : ∑ i, ∑ j, mass i j = 1

abbrev State (I : Type*) := I → Bool

def copy (x : State I) (i j : I) : State I := Function.update x i (x j)

def row (W : Law I) (x y : State I) : ℝ :=
  ∑ i, ∑ j, if copy x i j = y then W.mass i j else 0

def chain (W : Law I) : FinChain (State I) where
  P := row W
  nonneg x y := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => ite_nonneg (W.nonneg i j) le_rfl
  row_sum x := by
    unfold row
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (State I))) (t := (univ : Finset I))]
    simpa using W.total

theorem expect_copy (W : Law I) (x : State I) (f : State I → ℝ) :
    (chain W).expect f x = ∑ i, ∑ j, W.mass i j * f (copy x i j) := by
  rw [FinChain.expect_apply]
  change (∑ y, row W x y * f y) = _
  simp_rw [row, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [ite_mul]

def weightedAlleles (v : I → ℝ) (x : State I) : ℝ := ∑ i, v i * (if x i then 1 else 0)

theorem weighted_copy (v : I → ℝ) (x : State I) (i j : I) :
    weightedAlleles v (copy x i j) =
      weightedAlleles v x + v i * ((if x j then 1 else 0) - (if x i then 1 else 0)) := by
  unfold weightedAlleles
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun k => v k * (if x k then 1 else 0)) (mem_univ i)]
  have unchanged : (∑ k ∈ univ.erase i, v k * (if copy x i j k then 1 else 0)) =
      ∑ k ∈ univ.erase i, v k * (if x k then 1 else 0) := by
    apply sum_congr rfl
    intro k hk
    rw [copy, Function.update_of_ne (mem_erase.mp hk).1]
  rw [unchanged]
  simp only [copy, Function.update_self]
  ring

/-- Backward reproductive-value balance equates the incoming and outgoing
weight for each slot, including the event in which a slot copies itself. -/
theorem weighted_harmonic (W : Law I) (v : I → ℝ)
    (hv : ∀ j, ∑ i, v i * W.mass i j = v j * ∑ k, W.mass j k) :
    (chain W).IsHarmonic (weightedAlleles v) := by
  funext x
  let a : I → ℝ := fun k => if x k then 1 else 0
  have bal : (∑ i, ∑ j, v i * W.mass i j * a j) =
      ∑ i, ∑ j, v i * W.mass i j * a i := by
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, hv, ← sum_mul, ← mul_sum]
  rw [expect_copy]
  simp_rw [weighted_copy]
  change (∑ i, ∑ j, W.mass i j * (weightedAlleles v x + v i * (a j - a i))) = _
  have term (i j : I) : W.mass i j * (weightedAlleles v x + v i * (a j - a i)) =
      W.mass i j * weightedAlleles v x + (v i * W.mass i j * a j - v i * W.mass i j * a i) := by
    ring
  simp_rw [term, sum_add_distrib, sum_sub_distrib]
  rw [bal, sub_self, add_zero]
  simp_rw [← sum_mul]
  rw [W.total, one_mul]

def boundary (I : Type*) [Fintype I] [DecidableEq I] : Finset (State I) :=
  {fun _ => false, fun _ => true}

theorem constant_absorbing (W : Law I) (b : Bool) :
    (chain W).IsAbsorbing (fun _ => b) := by
  have he (i j : I) : copy (fun _ : I => b) i j = (fun _ => b) := by
    funext k
    by_cases hk : k = i <;> simp [copy, Function.update, hk]
  change (∑ i, ∑ j, if copy (fun _ : I => b) i j = (fun _ => b) then W.mass i j else 0) = 1
  simpa only [he, ite_true] using W.total

theorem positive_event (W : Law I) (x : State I) {i j : I} (h : 0 < W.mass i j) :
    0 < (chain W).P x (copy x i j) := by
  let term (u v : I) : ℝ := if copy x u v = copy x i j then W.mass u v else 0
  have hn (u v : I) : 0 ≤ term u v := ite_nonneg (W.nonneg u v) le_rfl
  have ha : 0 < term i j := by simpa [term] using h
  change 0 < ∑ u, ∑ v, term u v
  exact ha.trans_le ((single_le_sum (fun v _ => hn i v) (mem_univ j)).trans
    (single_le_sum (fun u _ => sum_nonneg fun v _ => hn u v) (mem_univ i)))

/-- Each proper set containing the root has a positive copying event from
a parent inside to a victim outside. The condition is directed and permits
zero migration rates as well as transient demes. -/
def RootedSupport (W : Law I) (root : I) : Prop :=
  ∀ S : Finset I, root ∈ S → S ≠ univ → ∃ i ∉ S, ∃ j ∈ S, 0 < W.mass i j

theorem rooted_reaches_boundary (W : Law I) (root : I) (hs : RootedSupport W root) :
    (chain W).Reaches (boundary I) := by
  let wrong (b : Bool) (x : State I) := univ.filter fun i => x i ≠ b
  have spread (b : Bool) (n : ℕ) : ∀ x : State I, x root = b → (wrong b x).card = n →
      ∃ t, 0 < (chain W).stepN t x (fun _ => b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      let S := univ.filter fun i => x i = b
      by_cases hS : S = univ
      · have he : x = fun _ => b := by
          funext i
          have hi : i ∈ S := by rw [hS]; exact mem_univ i
          exact (mem_filter.mp hi).2
        refine ⟨0, ?_⟩
        rw [he]
        simp [FinChain.stepN_zero]
      · obtain ⟨i, hi, j, hj, hp⟩ := hs S (by simpa [S] using hx) hS
        have hji : x j = b := (mem_filter.mp hj).2
        have hii : x i ≠ b := by simpa [S] using hi
        have hir : root ≠ i := fun h => hii (h ▸ hx)
        let y := copy x i j
        have hy : y root = b := by simpa [y, copy, Function.update_of_ne hir] using hx
        have hw : wrong b y = (wrong b x).erase i := by
          ext u
          by_cases hu : u = i
          · subst u
            simp [y, wrong, copy, hji]
          · simp [y, wrong, copy, hu]
        have hlt : (wrong b y).card < n := by
          rw [hw, ← hn]
          exact card_erase_lt_of_mem (by simpa [wrong] using hii)
        obtain ⟨t, ht⟩ := ih _ hlt y hy rfl
        refine ⟨t + 1, ?_⟩
        rw [FinChain.stepN_succ, Matrix.mul_apply]
        exact (mul_pos (positive_event W x hp) ht).trans_le
          (single_le_sum (fun z _ => mul_nonneg ((chain W).nonneg x z)
            ((chain W).stepN_nonneg t z _)) (mem_univ y))
  intro x
  obtain ⟨n, hn⟩ := spread (x root) _ x rfl rfl
  refine ⟨n, fun _ => x root, ?_, hn⟩
  cases x root <;> simp [boundary]

theorem fixation_of_accessible (W : Law I) (v : I → ℝ) (hv1 : ∑ i, v i = 1)
    (hv : ∀ j, ∑ i, v i * W.mass i j = v j * ∑ k, W.mass j k)
    (hr : (chain W).Reaches (boundary I)) (x : State I) :
    ((chain W).pathLaw x).real {ω | ∃ n, ω n = fun _ => true} = weightedAlleles v x := by
  have hab : (chain W).IsAbsorbingSet (boundary I) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact constant_absorbing W false
    · rw [mem_singleton.mp h]
      exact constant_absorbing W true
  refine FinChain.pathLaw_hit_eq_of_isHarmonic hab hr (by simp [boundary])
    (weighted_harmonic W v hv) (by simpa [weightedAlleles] using hv1) ?_ x
  intro y hy hne
  rcases mem_insert.mp hy with rfl | h
  · simp [weightedAlleles]
  · exact (hne (mem_singleton.mp h)).elim

theorem fixation_of_rooted_support (W : Law I) (root : I) (hr : RootedSupport W root)
    (v : I → ℝ) (hv1 : ∑ i, v i = 1)
    (hv : ∀ j, ∑ i, v i * W.mass i j = v j * ∑ k, W.mass j k) (x : State I) :
    ((chain W).pathLaw x).real {ω | ∃ n, ω n = fun _ => true} = weightedAlleles v x :=
  fixation_of_accessible W v hv1 hv (rooted_reaches_boundary W root hr) x

end Rhone.MarkovChain.DirectedCopying
