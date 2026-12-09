/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing
public import Rhone.Probability.Skorokhod.WindowRegularity

/-! # Interior oscillations require actual marked transitions on the grid -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory External.RandomTrees.Skorokhod

private theorem exists_ne_adjacent_of_ne {S : Type*} (w : ℕ → S) {a b : ℕ}
    (hab : a ≤ b) (hne : w a ≠ w b) :
    ∃ i, a ≤ i ∧ i < b ∧ w i ≠ w (i + 1) := by
  by_contra! hn
  have he (k : ℕ) (ha : a ≤ k) (hb : k ≤ b) : w a = w k := by
    induction k with
    | zero => rw [show a = 0 by omega]
    | succ k ih =>
      rcases ha.eq_or_lt with he | he
      · exact congrArg w he
      · exact (ih (Nat.le_of_lt_succ he) (Nat.le_of_succ_le hb)).trans
          (hn k (Nat.le_of_lt_succ he) (Nat.lt_of_succ_le hb))
  exact hne (he b hab le_rfl)

theorem integerGridPath_oscillatesOn_has_transition {T c l u : ℝ}
    {S : Type*} [MetricSpace S] (hT : 0 < T) (hc : 0 < c)
    (w : ℕ → S) (h : integerGridPath c hT w ∈ pathOscillatesOn l u) :
    ∃ i < ⌊T / c⌋₊, l < ((i + 1 : ℕ) : ℝ) * c ∧ ((i + 1 : ℕ) : ℝ) * c < u ∧
      w i ≠ w (i + 1) := by
  suffices hs : ∀ t s : Set.Icc (0 : ℝ) T, t ≤ s → l < (t : ℝ) → (s : ℝ) < u →
      integerGridPath c hT w t ≠ integerGridPath c hT w s →
      ∃ i < ⌊T / c⌋₊, l < ((i + 1 : ℕ) : ℝ) * c ∧ ((i + 1 : ℕ) : ℝ) * c < u ∧
        w i ≠ w (i + 1) by
    obtain ⟨t, s, ht₁, ht₂, hs₁, hs₂, hne⟩ := h
    exact (le_total t s).elim (fun hts => hs t s hts ht₁ hs₂ hne)
      (fun hst => hs s t hst hs₁ ht₂ (Ne.symm hne))
  intro t s hts ht hs hne
  rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT] at hne
  obtain ⟨i, hi, hij, hdiff⟩ := exists_ne_adjacent_of_ne w
    (Nat.floor_mono (div_le_div_of_nonneg_right (show (t : ℝ) ≤ (s : ℝ) from hts) hc.le)) hne
  have hiT := hij.trans_le (Nat.floor_mono (div_le_div_of_nonneg_right s.property.2 hc.le))
  have hti : (t : ℝ) < ((i + 1 : ℕ) : ℝ) * c := (div_lt_iff₀ hc).1 <|
    (Nat.floor_lt (div_nonneg t.property.1 hc.le)).1 (Nat.lt_succ_of_le hi)
  have his : ((i + 1 : ℕ) : ℝ) * c ≤ (s : ℝ) := (le_div_iff₀ hc).1 <|
    (Nat.le_floor_iff (div_nonneg s.property.1 hc.le)).1 (Nat.succ_le_of_lt hij)
  exact ⟨i, hiT, ht.trans hti, his.trans_lt hs, hdiff⟩

namespace FinChain

def markedGridWindow {S : Type*} (J : S → S → Prop) (c l u : ℝ) : Set (ℕ → S) :=
  {ω | ∃ i : ℕ, l < ((i + 1 : ℕ) : ℝ) * c ∧ ((i + 1 : ℕ) : ℝ) * c < u ∧
    ω ∈ transitionEvent J i}

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem pathLaw_real_markedGridWindow_clock_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (B : ℝ) (hB : 0 ≤ B) {c l u : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ B * c) :
    (A.pathLaw x).real (markedGridWindow J c l u) ≤ B * (u - l + c) := by
  let a := ⌊l / c⌋₊
  let d := ⌊(u - l) / c⌋₊
  let U := ⋃ k : Fin (d + 1), transitionEvent J (a + k.val)
  have hsub : markedGridWindow J c l u ⊆ U := by
    rintro ω ⟨i, hi₀, hi₁, hJ⟩
    have hi : a ≤ i := Nat.le_of_lt_succ <| (Nat.floor_lt (div_nonneg hl hc.le)).2
      ((div_lt_iff₀ hc).2 hi₀)
    have ha' : l < ((a + 1 : ℕ) : ℝ) * c := by
      apply (div_lt_iff₀ hc).1
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hd' : ((i - a : ℕ) : ℝ) * c < u - l := by
      rw [Nat.cast_sub hi, sub_mul]
      push_cast at ha' hi₁
      linarith
    let k : Fin (d + 1) := ⟨i - a, Nat.lt_succ_of_le
      (Nat.le_floor ((le_div_iff₀ hc).2 hd'.le))⟩
    exact Set.mem_iUnion.2 ⟨k, (Nat.add_sub_of_le hi).symm ▸ hJ⟩
  have hU : (A.pathLaw x).real U ≤ ((d + 1 : ℕ) : ℝ) * (B * c) := by
    simpa only [Fintype.card_fin] using
      A.pathLaw_real_iUnion_transitionEvent_le x J (B * c) hp (fun k : Fin (d + 1) => a + k.val)
  have hd : (d : ℝ) * c ≤ u - l := (le_div_iff₀ hc).1 (Nat.floor_le (div_nonneg
    (sub_nonneg.2 hlu) hc.le))
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans (hU.trans _)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hd hB]

end FinChain
end Rhone.MarkovChain
