/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSingletonVisibleChanges

/-! # Collapsing an excursion to its eventual quiet observation -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

variable {S T O : Type*}

noncomputable def collapseQuietExcursions [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) (i : ℕ) : O := by
  classical
  exact if h : ∃ j, i ≤ j ∧ f (w j) = q then obs (w (Nat.find h)) else ⊤

theorem collapseQuietExcursions_eq_first [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) {i j : ℕ}
    (hij : i ≤ j) (hq : f (w j) = q)
    (hfirst : ∀ k, i ≤ k → k < j → f (w k) ≠ q) :
    collapseQuietExcursions f q obs w i = obs (w j) := by
  classical
  have h : ∃ k, i ≤ k ∧ f (w k) = q := ⟨j, hij, hq⟩
  rw [collapseQuietExcursions, dite_eq_left h]
  congr 2
  exact le_antisymm (Nat.find_min' h ⟨hij, hq⟩)
    (le_of_not_gt fun hk => hfirst _ (Nat.find_spec h).1 hk (Nat.find_spec h).2)

theorem collapseQuietExcursions_eq_of_quiet [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) {i : ℕ}
    (hq : f (w i) = q) :
    collapseQuietExcursions f q obs w i = obs (w i) :=
  collapseQuietExcursions_eq_first f q obs w le_rfl hq
    (fun _ hle hlt => (not_lt_of_ge hle hlt).elim)

theorem collapseQuietExcursions_eq_top [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) {i : ℕ}
    (h : ∀ j, i ≤ j → f (w j) ≠ q) :
    collapseQuietExcursions f q obs w i = ⊤ := by
  classical
  exact dite_eq_right (fun ⟨j, hj, hq⟩ => h j hj hq)

theorem collapseQuietExcursions_succ_eq_of_nonquiet [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) {i : ℕ}
    (hi : f (w i) ≠ q) :
    collapseQuietExcursions f q obs w (i + 1) = collapseQuietExcursions f q obs w i := by
  classical
  by_cases h : ∃ j, i ≤ j ∧ f (w j) = q
  · obtain ⟨hj, hq⟩ := Nat.find_spec h
    have hj' : i + 1 ≤ Nat.find h := by
      by_contra hn
      exact hi (show f (w i) = q by rwa [show i = Nat.find h by omega])
    have hf (k : ℕ) (hk : i ≤ k) (hlt : k < Nat.find h) : f (w k) ≠ q :=
      fun hqk => Nat.find_min h hlt ⟨hk, hqk⟩
    rw [collapseQuietExcursions_eq_first f q obs w hj' hq
      (fun k hk => hf k (by omega)), collapseQuietExcursions_eq_first f q obs w hj hq hf]
  · rw [collapseQuietExcursions_eq_top f q obs w (fun j hj hq => h ⟨j, by omega, hq⟩),
      collapseQuietExcursions_eq_top f q obs w (fun j hj hq => h ⟨j, hj, hq⟩)]

theorem monotone_collapseQuietExcursions [Preorder O] [OrderTop O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) (hw : Monotone (obs ∘ w)) :
    Monotone (collapseQuietExcursions f q obs w) := by
  classical
  intro i j hij
  by_cases h : ∃ k, j ≤ k ∧ f (w k) = q
  · have hi : ∃ k, i ≤ k ∧ f (w k) = q := ⟨Nat.find h, hij.trans (Nat.find_spec h).1,
      (Nat.find_spec h).2⟩
    rw [collapseQuietExcursions, dite_eq_left hi, collapseQuietExcursions, dite_eq_left h]
    exact hw (Nat.find_min' hi ⟨hij.trans (Nat.find_spec h).1, (Nat.find_spec h).2⟩)
  · rw [collapseQuietExcursions_eq_top f q obs w (i := j) (fun k hk hq => h ⟨k, hk, hq⟩)]
    exact le_top

theorem quietVisibleChange_of_collapseQuietExcursions_ne [Top O]
    (f : S → T) (q : T) (obs : S → O) (w : ℕ → S) {i : ℕ}
    (h : collapseQuietExcursions f q obs w i ≠ collapseQuietExcursions f q obs w (i + 1)) :
    quietVisibleChange f q (fun x => (f x, obs x)) (w i) (w (i + 1)) := by
  have hi : f (w i) = q := by
    by_contra hn
    exact h (collapseQuietExcursions_succ_eq_of_nonquiet f q obs w hn).symm
  refine ⟨hi, fun he => h ?_⟩
  have hj : f (w (i + 1)) = q := (congrArg Prod.fst he).symm.trans hi
  rw [collapseQuietExcursions_eq_of_quiet f q obs w hi,
    collapseQuietExcursions_eq_of_quiet f q obs w hj]
  exact congrArg Prod.snd he

open MeasureTheory

theorem measurable_collapseQuietExcursions [Top O] [MeasurableSpace S] [MeasurableSpace O]
    (f : S → T) (q : T) (obs : S → O) (hf : MeasurableSet {x | f x = q})
    (ho : Measurable obs) :
    Measurable (collapseQuietExcursions f q obs : (ℕ → S) → (ℕ → O)) := by
  classical
  refine Measurable.of_eval fun i => ?_
  intro s hs
  let quiet (j : ℕ) := {w : ℕ → S | f (w j) = q}
  let hit (j : ℕ) :=
    {w : ℕ → S | i ≤ j ∧ f (w j) = q ∧ ∀ k, i ≤ k → k < j → f (w k) ≠ q}
  let miss := {w : ℕ → S | ∀ j, i ≤ j → f (w j) ≠ q}
  have hquiet (j : ℕ) : MeasurableSet (quiet j) := hf.preimage (measurable_pi_apply j)
  have hhit (j : ℕ) : MeasurableSet (hit j) := by
    have he : hit j = (if i ≤ j then quiet j else ∅) ∩
        ⋂ k : ℕ, if i ≤ k ∧ k < j then (quiet k)ᶜ else Set.univ := by
      ext w
      by_cases hij : i ≤ j <;> simp only [hit, quiet, hij, ↓reduceIte, Set.mem_inter_iff,
        Set.mem_empty_iff_false, false_and, Set.mem_ofPred_eq, true_and, Set.mem_iInter]
      constructor
      · rintro ⟨hq, h⟩
        refine ⟨hq, fun k => ?_⟩
        split
        · rename_i hk
          exact h k hk.1 hk.2
        · exact Set.mem_univ _
      · rintro ⟨hq, h⟩
        exact ⟨hq, fun k hk hlt => by simpa [hk, hlt] using h k⟩
    rw [he]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => ?_)
    · split <;> first | exact hquiet j | exact MeasurableSet.empty
    · split <;> first | exact (hquiet k).compl | exact MeasurableSet.univ
  have hmiss : MeasurableSet miss := by
    have he : miss = ⋂ j : ℕ, if i ≤ j then (quiet j)ᶜ else Set.univ := by
      ext w
      simp only [miss, quiet, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h j
        split
        · exact h j ‹i ≤ j›
        · exact Set.mem_univ _
      · exact fun h j hj => by simpa [hj] using h j
    rw [he]
    exact MeasurableSet.iInter fun j => by split <;>
      first | exact (hquiet j).compl | exact MeasurableSet.univ
  have he : (fun w => collapseQuietExcursions f q obs w i) ⁻¹' s =
      (⋃ j : ℕ, hit j ∩ (fun w : ℕ → S => obs (w j)) ⁻¹' s) ∪
        (if (⊤ : O) ∈ s then miss else ∅) := by
    ext w
    by_cases h : ∃ j, i ≤ j ∧ f (w j) = q
    · have hj := Nat.find_spec h
      have hf k hk hlt : f (w k) ≠ q := fun hq => Nat.find_min h hlt ⟨hk, hq⟩
      constructor
      · intro hw
        exact Or.inl (Set.mem_iUnion.2 ⟨Nat.find h, ⟨⟨hj.1, hj.2, hf⟩,
          by simpa only [Set.mem_preimage, Function.comp_apply,
            collapseQuietExcursions_eq_first f q obs w hj.1 hj.2 hf] using hw⟩⟩)
      · intro hw
        rcases hw with hw | hw
        · obtain ⟨j, hj, hobs⟩ := Set.mem_iUnion.1 hw
          change collapseQuietExcursions f q obs w i ∈ s
          rw [collapseQuietExcursions_eq_first f q obs w hj.1 hj.2.1 hj.2.2]
          exact hobs
        · split at hw
          · exact (hw _ hj.1 hj.2).elim
          · exact hw.elim
    · have hm : w ∈ miss := fun j hj hq => h ⟨j, hj, hq⟩
      simp only [Set.mem_preimage, collapseQuietExcursions_eq_top f q obs w hm,
        Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
      have hh : ¬∃ j, w ∈ hit j ∧ obs (w j) ∈ s :=
        fun ⟨j, hj, _⟩ => h ⟨j, hj.1, hj.2.1⟩
      rw [or_iff_right hh]
      split <;> simp_all
  rw [he]
  exact (MeasurableSet.iUnion fun j => (hhit j).inter ((ho.comp (measurable_pi_apply j)) hs)).union
    (by split <;> first | exact hmiss | exact MeasurableSet.empty)

end Rhone.MarkovChain.FinChain
