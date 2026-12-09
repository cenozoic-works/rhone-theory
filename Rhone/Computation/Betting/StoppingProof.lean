/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.TranscriptProof
/-! # Actual transcript stopping-record witnesses -/

@[expose] public section
namespace Rhone.Computation.BettingTranscript

theorem fold_first_none_steps (p : Parameters) (samples : List ℚ) (s : State)
    (h : (samples.foldl (update p) s).firstDecision = none) :
    s.firstDecision = none ∧ ∀ k, 1 ≤ k → k ≤ samples.length →
      decision p ((samples.take k).foldl (update p) s) = .continue := by
  induction samples generalizing s with
  | nil => exact ⟨h, by intro k hk hlen; simp only [List.length_nil] at hlen; omega⟩
  | cons x xs ih =>
    have ht := ih (update p s x) h
    have hs := (update_first_none p s x).mp ht.1
    refine ⟨hs.1, ?_⟩
    intro k hk hlen
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simpa only [List.take_succ_cons, List.take_zero, List.foldl_cons,
          List.foldl_nil] using hs.2
      | succ k =>
        simpa only [List.take_succ_cons, List.foldl_cons] using
          ht.2 (k + 1) (by omega) (by simp only [List.length_cons] at hlen; omega)

theorem update_first_new (p : Parameters) (s : State) (sample : ℚ)
    (hf : s.firstDecision = none) (hd : decision p (update p s sample) ≠ .continue) :
    (update p s sample).firstDecision =
      some ((update p s sample).frames, decision p (update p s sample)) := by
  let next := {s with frames := s.frames + 1, probes := s.probes.map (updateProbe p.stakes sample)}
  have hd' : decision p next ≠ .continue := hd
  simp only [update, hf]
  change (if decide (decision p next = .continue) then none
    else some (next.frames, decision p next)) = some (next.frames, decision p next)
  simp only [hd', decide_false, Bool.false_eq_true, ↓reduceIte]

theorem first_decision_witness (p : Parameters) (samples : List ℚ) {n : ℕ} {d : Decision}
    (h : (samples.foldl (update p) (initial p)).firstDecision = some (n, d)) :
    1 ≤ n ∧ n ≤ samples.length ∧
      decision p ((samples.take n).foldl (update p) (initial p)) = d ∧
      ∀ k, 1 ≤ k → k < n →
        decision p ((samples.take k).foldl (update p) (initial p)) = .continue := by
  induction samples using List.reverseRecOn with
  | nil => simp [initial] at h
  | append_singleton xs x ih =>
    let previous := xs.foldl (update p) (initial p)
    let next := update p previous x
    have hfull : (xs ++ [x]).foldl (update p) (initial p) = next := by
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, next, previous]
    rw [hfull] at h
    cases hf : previous.firstDecision with
    | none =>
      have hprior := fold_first_none_steps p xs (initial p) hf
      have hd : decision p next ≠ .continue := by
        intro hd
        have hn := (update_first_none p previous x).mpr ⟨hf, hd⟩
        rw [h] at hn
        contradiction
      have hnew := update_first_new p previous x hf hd
      have hpair := Option.some.inj (h.symm.trans hnew)
      have hn : n = xs.length + 1 := by
        have hcount : next.frames = xs.length + 1 := by
          simpa only [next, update, previous, initial, Nat.zero_add] using
            congrArg (fun k => k + 1) (fold_frames p xs (initial p))
        exact (congrArg Prod.fst hpair).trans hcount
      have hdvalue : d = decision p next := congrArg Prod.snd hpair
      refine ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · have heq : (xs ++ [x]).take n = xs ++ [x] := by
          rw [hn]; exact List.take_of_length_le (by simp)
        rw [heq, hfull, hdvalue]
      · intro k hk hkn
        have hklen : k ≤ xs.length := by omega
        rw [List.take_append_of_le_length hklen]
        exact hprior.2 k hk hklen
    | some earlier =>
      have hprev : previous.firstDecision = some (n, d) :=
        hf.trans ((first_decision_sticky p previous x earlier hf).symm.trans h)
      obtain ⟨hn, hlen, hvalue, hprior⟩ := ih hprev
      refine ⟨hn, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length hlen]
        exact hvalue
      · intro k hk hkn
        rw [List.take_append_of_le_length (show k ≤ xs.length by omega)]
        exact hprior k hk hkn

end Rhone.Computation.BettingTranscript
