/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens

/-! # Finite Wright–Fisher sampling after expansion from two to four gene copies -/

@[expose] public section

namespace Rhone.Coalescent.WrightFisherVaryingEwens

open Finset Matrix CanningsFiniteEwens Rhone.MarkovChain

/-- Independent fair parent choice, followed by a fresh mutation with probability one fifth.
There are ten equally likely tickets per birth. -/
abbrev Birth := Bool × Bool

def weight (b : Birth) : ℕ := if b.2 then 1 else 4

theorem birth_weights :
    (∑ b : Birth, weight b) = 10 ∧
    (∀ parent : Bool, (∑ b : Birth, if b.1 = parent then weight b else 0) = 5) ∧
    (∑ b : Birth, if b.2 then weight b else 0) = 2 := by decide

/-- The two old copies have one type if their partition is indiscrete.
Every new mutant has its own label, distinct from both old types. -/
def child {I : Type*} (same : Bool) (i : I) (b : Birth) : Bool ⊕ I :=
  if b.2 then .inr i else .inl (if same then false else b.1)

def oldCount (same next : Bool) : ℕ :=
  ∑ a : Birth, ∑ b : Birth,
    if decide (child same false a = child same true b) = next then weight a * weight b else 0

theorem old_counts (s : Bool) :
    oldCount s true = (if s then 64 else 32) ∧
    oldCount s false = (if s then 36 else 68) := by cases s <;> decide

noncomputable def oldChain : FinChain Bool where
  P s q := (oldCount s q : ℝ) / 100
  nonneg s q := by positivity
  row_sum s := by
    rw [Fintype.sum_bool, (old_counts s).1, (old_counts s).2]
    cases s <;> norm_num

noncomputable def oldLaw (p : ℝ) (s : Bool) : ℝ := if s then p else 1-p

theorem old_push (p : ℝ) :
    oldLaw p ᵥ* oldChain.P = oldLaw ((8/25 : ℝ) * (1+p)) := by
  funext s
  cases s <;> norm_num [Matrix.vecMul, dotProduct, Fintype.sum_bool, oldLaw, oldChain,
    (old_counts true).1, (old_counts false).1, (old_counts true).2, (old_counts false).2] <;> ring

/-- The indefinite ancestral two-copy epoch has a unique stationary partition law. -/
theorem old_stationary_iff (p : ℝ) :
    oldLaw p ᵥ* oldChain.P = oldLaw p ↔ p = 8/17 := by
  rw [old_push]
  constructor
  · intro h
    have e := congrFun h true
    simp [oldLaw] at e
    linarith
  · rintro rfl
    norm_num

theorem old_equilibrium_probability :
    (∀ s, 0 ≤ oldLaw (8/17) s) ∧ (∑ s, oldLaw (8/17) s = 1) := by
  constructor
  · intro s
    cases s <;> norm_num [oldLaw]
  · norm_num [Fintype.sum_bool, oldLaw]

abbrev Generation := Birth × Birth × Birth × Birth

def birthAt (e : Generation) (i : Fin 4) : Birth := ![e.1, e.2.1, e.2.2.1, e.2.2.2] i

def generationWeight (e : Generation) : ℕ :=
  weight e.1 * weight e.2.1 * weight e.2.2.1 * weight e.2.2.2

set_option maxRecDepth 12000 in
theorem generation_total : (∑ e : Generation, generationWeight e) = 10000 := by decide

/-- Joint observation on the actual four independent newborns. For a pair, set
the last two indices equal. -/
def agreementCount (s : Bool) (i j k : Fin 4) : ℕ :=
  ∑ e : Generation, if child s i (birthAt e i) = child s j (birthAt e j) ∧
    child s j (birthAt e j) = child s k (birthAt e k) then generationWeight e else 0

/-- The ancestral frequencies eight and nine out of seventeen mix both possible
old partitions. Sum the full four-newborn distribution, including unsampled births. -/
noncomputable def agreement (i j k : Fin 4) : ℝ :=
  (oldLaw (8/17) true * agreementCount true i j k +
    oldLaw (8/17) false * agreementCount false i j k) / 10000

/- Exchangeability is checked on the complete cohort: every ordered distinct
pair and triple has the same mass, including pairs and triples using the fourth birth. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_labelled_counts :
    (∀ i j : Fin 4, i ≠ j →
      agreementCount true i j j = 6400 ∧ agreementCount false i j j = 3200) ∧
    (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      agreementCount true i j k = 5120 ∧ agreementCount false i j k = 1280) := by
  decide

theorem agreement_pair_any (i j : Fin 4) (hij : i ≠ j) :
    agreement i j j = 8/17 := by
  obtain ⟨a,b⟩ := all_labelled_counts.1 i j hij
  norm_num [agreement, oldLaw, a,b]

theorem agreement_triple_any (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    agreement i j k = 656/2125 := by
  obtain ⟨a,b⟩ := all_labelled_counts.2 i j k hij hjk hik
  norm_num [agreement, oldLaw, a,b]

theorem pair_and_triple :
    agreement 0 1 1 = 8/17 ∧ agreement 0 1 2 = 656/2125 :=
  ⟨agreement_pair_any 0 1 (by decide), agreement_triple_any 0 1 2 (by decide) (by decide) (by decide)⟩

/-- The pair fixes the only possible ESF parameter. The third sampled label
disagrees with its one-block probability after the very same census change. -/
theorem no_common_ewens_parameter :
    ¬ ∃ θ : ℝ, 0 < θ ∧ agreement 0 1 1 = ewensOneBlockMass θ 2 ∧
      agreement 0 1 2 = ewensOneBlockMass θ 3 := by
  rintro ⟨θ,hθ,hp,ht⟩
  rw [pair_and_triple.1, ewensOneBlockMass_pair θ hθ] at hp
  rw [pair_and_triple.2, ewensOneBlockMass_triple θ hθ] at ht
  have h : θ = 9/8 := by
    field_simp at hp
    linarith
  norm_num [h] at ht

end Rhone.Coalescent.WrightFisherVaryingEwens
