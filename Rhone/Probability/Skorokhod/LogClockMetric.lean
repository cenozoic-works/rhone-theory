/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.ControlledAlignment

/-! # Compact J1 distance with a logarithmic clock budget -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {T : ℝ} {E : Type*} [MetricSpace E]

def CompactJ1LogBudget (p q : D T E) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ σ : TimeChange T,
    (∀ t, dist (σ t) t ≤ a) ∧
    (∀ x y : Set.Icc (0 : ℝ) T, x ≤ y →
      Real.exp (-a) * ((y : ℝ) - x) ≤ (σ y : ℝ) - σ x ∧
      (σ y : ℝ) - σ x ≤ Real.exp a * ((y : ℝ) - x)) ∧
    (∀ t, dist (p t) (q (σ t)) ≤ a)

theorem CompactJ1LogBudget.refl (p : D T E) : CompactJ1LogBudget p p 0 := by
  refine ⟨le_rfl, OrderIso.refl _, ?_, ?_, ?_⟩ <;> simp

theorem CompactJ1LogBudget.symm {p q : D T E} {a : ℝ} (h : CompactJ1LogBudget p q a) :
    CompactJ1LogBudget q p a := by
  obtain ⟨ha,σ,hm,hs,hd⟩ := h
  refine ⟨ha,σ.symm,?_,?_,?_⟩
  · intro t
    have ht := hm (σ.symm t)
    rwa [σ.apply_symm_apply, dist_comm] at ht
  · intro x y hxy
    obtain ⟨hlo,hhi⟩ := hs (σ.symm x) (σ.symm y) (σ.symm.monotone hxy)
    rw [σ.apply_symm_apply,σ.apply_symm_apply] at hlo hhi
    have hunit : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have hlo' := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-a)).le
    have hhi' := mul_le_mul_of_nonneg_left hlo (Real.exp_pos a).le
    rw [← mul_assoc,hunit,one_mul] at hlo'
    rw [← mul_assoc,mul_comm (Real.exp a),hunit,one_mul] at hhi'
    exact ⟨hlo',hhi'⟩
  · intro t
    have ht := hd (σ.symm t)
    rwa [σ.apply_symm_apply, dist_comm] at ht

theorem CompactJ1LogBudget.trans {p q r : D T E} {a b : ℝ}
    (h : CompactJ1LogBudget p q a) (k : CompactJ1LogBudget q r b) :
    CompactJ1LogBudget p r (a + b) := by
  obtain ⟨ha,σ,hm,hs,hd⟩ := h
  obtain ⟨hb,τ,km,ks,kd⟩ := k
  refine ⟨add_nonneg ha hb, σ.trans τ, ?_, ?_, ?_⟩
  · intro t
    change dist (τ (σ t)) t ≤ a+b
    linarith [dist_triangle (τ (σ t)) (σ t) t, km (σ t), hm t]
  · intro x y hxy
    have hσ := hs x y hxy
    have hτ := ks (σ x) (σ y) (σ.monotone hxy)
    change Real.exp (-(a + b)) * ((y : ℝ) - x) ≤ (τ (σ y) : ℝ) - τ (σ x) ∧
      (τ (σ y) : ℝ) - τ (σ x) ≤ Real.exp (a + b) * ((y : ℝ) - x)
    rw [neg_add,Real.exp_add,Real.exp_add]
    constructor
    · calc
        _ = Real.exp (-b) * (Real.exp (-a) * ((y : ℝ) - x)) := by ring
        _ ≤ Real.exp (-b) * ((σ y : ℝ) - σ x) :=
          mul_le_mul_of_nonneg_left hσ.1 (Real.exp_pos _).le
        _ ≤ _ := hτ.1
    · calc
        _ ≤ Real.exp b * ((σ y : ℝ) - σ x) := hτ.2
        _ ≤ Real.exp b * (Real.exp a * ((y : ℝ) - x)) :=
          mul_le_mul_of_nonneg_left hσ.2 (Real.exp_pos _).le
        _ = _ := by ring
  · intro t
    change dist (p t) (r (τ (σ t))) ≤ a+b
    linarith [dist_triangle (p t) (q (σ t)) (r (τ (σ t))), hd t, kd (σ t)]

theorem CompactJ1LogBudget.j1Dist_le {p q : D T E} {a : ℝ}
    (hT : 0 ≤ T) (h : CompactJ1LogBudget p q a) : j1Dist p q ≤ a := by
  obtain ⟨ha,σ,hm,_,hd⟩ := h
  have hb (τ : TimeChange T) :
      0 ≤ max (⨆ t, |(τ t : ℝ) - t|) (⨆ t, dist (p t) (q (τ t))) := by
    have hbd := bddAbove_range_dist p q τ
    exact le_trans (le_ciSup_of_le hbd ⟨0,le_rfl,hT⟩ dist_nonneg) (le_max_right _ _)
  unfold j1Dist
  refine (ciInf_le ⟨0,by rintro _ ⟨τ,rfl⟩; exact hb τ⟩ σ).trans (max_le ?_ ?_)
  · have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
    refine ciSup_le fun t => ?_
    have ht := hm t
    change |(σ t : ℝ) - t| ≤ a at ht
    exact ht
  · have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
    exact ciSup_le hd

private theorem logBudget_bddBelow (p q : D T E) :
    BddBelow {a | CompactJ1LogBudget p q a} :=
  ⟨0,fun _ h => h.1⟩

private theorem logBudget_nonempty (p q : D T E) :
    {a | CompactJ1LogBudget p q a}.Nonempty := by
  obtain ⟨M,hM⟩ := bddAbove_range_dist p q (OrderIso.refl _)
  let a := max 0 M
  have ha : 0 ≤ a := le_max_left _ _
  refine ⟨a,ha,OrderIso.refl _,fun t => by simpa using ha,?_ ,?_⟩
  · intro x y hxy
    have hn : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr hxy
    have hl := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_nonpos.mpr ha)) hn
    have hu := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hn
    simpa only [Real.exp_zero,one_mul,OrderIso.refl_apply] using And.intro hl hu
  · intro t
    exact (hM ⟨t,rfl⟩).trans (le_max_right _ _)

noncomputable def compactJ1LogDist (p q : D T E) : ℝ :=
  sInf {a | CompactJ1LogBudget p q a}

theorem CompactJ1LogBudget.logDist_le {p q : D T E} {a : ℝ}
    (h : CompactJ1LogBudget p q a) : compactJ1LogDist p q ≤ a :=
  csInf_le (logBudget_bddBelow p q) h

theorem exists_logBudget_lt_of_logDist_lt {p q : D T E} {a : ℝ}
    (h : compactJ1LogDist p q < a) :
    ∃ b < a, CompactJ1LogBudget p q b := by
  obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt (logBudget_nonempty p q) h
  exact ⟨b,hba,hb⟩

theorem j1Dist_le_compactJ1LogDist (hT : 0 ≤ T) (p q : D T E) :
    j1Dist p q ≤ compactJ1LogDist p q :=
  le_csInf (logBudget_nonempty p q) fun _ ha => CompactJ1LogBudget.j1Dist_le hT ha

theorem compactJ1LogDist_self (p : D T E) : compactJ1LogDist p p = 0 :=
  le_antisymm (CompactJ1LogBudget.refl p).logDist_le
    (le_csInf (logBudget_nonempty p p) fun _ h => (show CompactJ1LogBudget p p _ from h).1)

theorem compactJ1LogDist_comm (p q : D T E) : compactJ1LogDist p q = compactJ1LogDist q p := by
  unfold compactJ1LogDist
  congr 1
  ext a
  exact ⟨fun h => CompactJ1LogBudget.symm h,fun h => CompactJ1LogBudget.symm h⟩

theorem compactJ1LogDist_triangle (p q r : D T E) :
    compactJ1LogDist p r ≤ compactJ1LogDist p q + compactJ1LogDist q r := by
  by_contra! hh
  let ε := (compactJ1LogDist p r - (compactJ1LogDist p q + compactJ1LogDist q r)) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨a,ha,hap⟩ := exists_logBudget_lt_of_logDist_lt
    (lt_add_of_pos_right (compactJ1LogDist p q) he)
  obtain ⟨b,hb,hbq⟩ := exists_logBudget_lt_of_logDist_lt
    (lt_add_of_pos_right (compactJ1LogDist q r) he)
  have := (hap.trans hbq).logDist_le
  dsimp [ε] at ha hb
  linarith

@[instance_reducible]
noncomputable def compactJ1LogMetric (hT : 0 ≤ T) : MetricSpace (D T E) where
  dist := compactJ1LogDist
  dist_self := compactJ1LogDist_self
  dist_comm := compactJ1LogDist_comm
  dist_triangle := compactJ1LogDist_triangle
  eq_of_dist_eq_zero := by
    intro p q h
    apply eq_of_dist_eq_zero
    rw [dist_eq_j1Dist]
    have hd := j1Dist_le_compactJ1LogDist hT p q
    rw [h] at hd
    exact le_antisymm hd (by rw [← dist_eq_j1Dist]; exact dist_nonneg)

end Rhone.MarkovChain
