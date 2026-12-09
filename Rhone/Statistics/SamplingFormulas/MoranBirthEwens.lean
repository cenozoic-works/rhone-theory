/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens

/-! # Infinite-alleles samples after two births in a finite Moran population

The five labelled partitions of three positions below form an exactly stationary
law for independent parent and death draws with fresh mutation probability 1/5.
Two births retain all surviving individuals and append a newborn. Sampling uses
all subsets of two or three positions from the resulting five-copy population. -/

@[expose] public section
namespace Rhone.Statistics.MoranBirthEwens
open Rhone.Coalescent.CanningsFiniteEwens

abbrev Cohort := List ℕ
abbrev Law := List (Cohort × ℕ)

/-- Canonical names depend only on the order of first occurrence. -/
def canon (x : Cohort) : Cohort := x.map fun a => x.eraseDups.idxOf a

def mass (z : Cohort) (law : Law) : ℕ :=
  ((law.filter fun event => event.1 == z).map Prod.snd).sum

def total (law : Law) : ℕ := (law.map Prod.snd).sum

def ancient : Law :=
  [([0,0,0],32), ([0,0,1],12), ([0,1,0],12), ([0,1,1],12), ([0,1,2],9)]

/-- Uniform parent choice, four copying tickets and one fresh-mutation ticket.
The current labels are canonical, so the census is an unused allele name. -/
def children (x : Cohort) : List (ℕ × ℕ) :=
  x.flatMap fun a => [(a,4),(x.length,1)]

def redraw (law : Law) : Law :=
  law.flatMap fun (x,w) =>
    (List.range x.length).flatMap fun death =>
      (children x).map fun (a,v) => (canon (x.set death a), w*v)

def grow (law : Law) : Law :=
  law.flatMap fun (x,w) =>
    (children x).map fun (a,v) => (canon (x ++ [a]), w*v)

private theorem mass_absent (z : Cohort) (law : Law) (h : z ∉ law.map Prod.fst) :
    mass z law = 0 := by
  have hn : law.filter (fun event => event.1 == z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp he
    exact h (List.mem_map.mpr ⟨p, hp, eq_of_beq he⟩)
  simp [mass, hn]

set_option maxRecDepth 10000 in
/-- Every possible partition has invariant mass after one true Moran event. -/
theorem ancient_stationary (z : Cohort) : mass z (redraw ancient) = 45 * mass z ancient := by
  have checked : (ancient ++ redraw ancient).all
      (fun p => mass p.1 (redraw ancient) == 45 * mass p.1 ancient) = true := by decide
  by_cases h : z ∈ (ancient ++ redraw ancient).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact eq_of_beq (List.all_eq_true.mp checked p hp)
  · simp only [List.map_append, List.mem_append, not_or] at h
    rw [mass_absent _ _ h.1, mass_absent _ _ h.2, Nat.mul_zero]

/-- The number of sampled subsets whose genes all carry one allele. -/
def oneClassSamples (k : ℕ) (x : Cohort) : ℕ :=
  (x.sublists.filter fun sample => sample.length == k && sample.eraseDups.length == 1).length

def countAgreement (law : Law) (k : ℕ) : ℕ :=
  (law.map fun (x,w) => w * oneClassSamples k x).sum

def today : Law := grow (grow ancient)

theorem ancient_total : total ancient = 77 := by decide

set_option maxRecDepth 20000 in
theorem today_total : total today = 23100 := by decide

set_option maxRecDepth 20000 in
theorem pair_count : countAgreement today 2 = 129360 := by decide

set_option maxRecDepth 20000 in
theorem triple_count : countAgreement today 3 = 93120 := by decide

noncomputable def agreement (k : ℕ) : ℝ :=
  (countAgreement today k : ℝ) / (total today * Nat.choose 5 k : ℕ)

theorem pair_and_triple : agreement 2 = 14/25 ∧ agreement 3 = 776/1925 := by
  constructor
  · norm_num [agreement, pair_count, today_total, Nat.choose]
  · norm_num [agreement, triple_count, today_total, Nat.choose]

theorem no_common_ewens_parameter :
    ¬ ∃ θ : ℝ, 0 < θ ∧ agreement 2 = ewensOneBlockMass θ 2 ∧
      agreement 3 = ewensOneBlockMass θ 3 := by
  rintro ⟨θ,hθ,hp,ht⟩
  rw [pair_and_triple.1, ewensOneBlockMass_pair θ hθ] at hp
  rw [pair_and_triple.2, ewensOneBlockMass_triple θ hθ] at ht
  have h : θ = 11/14 := by
    field_simp at hp
    linarith
  norm_num [h] at ht

end Rhone.Statistics.MoranBirthEwens
