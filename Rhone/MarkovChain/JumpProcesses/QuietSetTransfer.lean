/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSetClock
public import Mathlib.Analysis.Real.Sqrt

/-! # Transfer of finite-dimensional limits from the quiet clock -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

section Transfer

variable {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)] (P : ∀ N, DiscreteProcess (S N))
  {Q : ∀ N, Set (S N)} (x : ∀ N, Q N)

theorem tendsto_originalClock_mismatch_zero [∀ N, MeasurableSingletonClass (S N)]
    [∀ N, Countable (S N)] [∀ N, Fintype (Q N)]
    (hQ : ∀ N, MeasurableSet (Q N))
    (hreturn : ∀ N (y : Q N), ((P N).pathLaw y) {ω | quietReturnTime (Q N) ω = ⊤} = 0)
    (k : ℕ → ℕ) (c M : ℕ → ℝ)
    (hc₀ : ∀ᶠ N in atTop, 0 < c N) (hc : Tendsto c atTop (𝓝 0))
    (hM₀ : ∀ N, 0 ≤ M N) (hM : Tendsto M atTop (𝓝 0))
    (htail : ∀ N (y : Q N) (n : ℕ),
      (∑ j ∈ range n, (P N).quietAvoidProb (Q N) y (j + 1)) ≤ M N)
    (B : ℕ) (hB : ∀ N, Fintype.card (Q N) ≤ B)
    {K C : ℝ} (hC : 0 ≤ C) (hclock : ∀ᶠ N in atTop, (k N : ℝ) * c N ≤ K)
    (hexit : ∀ᶠ N in atTop, ∀ y : Q N,
      1 - ((P N).quietTrace (Q N) (hQ N) (hreturn N)).P y y ≤ C * c N) :
    Tendsto (fun N => ((P N).pathLaw (x N)).real
      {ω | ω (k N) ≠ (quietTracePath (Q N) (x N) ω (k N) : S N)}) atTop (𝓝 0) := by
  classical
  let r (N : ℕ) := Real.sqrt (M N + c N)
  have hsum : Tendsto (fun N => M N + c N) atTop (𝓝 0) := by simpa using hM.add hc
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum
  have hcontrol : Tendsto (fun N => (B : ℝ) * M N + K * r N + C * (r N + c N))
      atTop (𝓝 0) := by
    simpa using ((hM.const_mul (B : ℝ)).add (hr.const_mul K)).add ((hr.add hc).const_mul C)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) _ hcontrol
  filter_upwards [hc₀, hclock, hexit] with N hcN hkN hEN
  let d : ℕ := ⌈r N / c N⌉₊
  have rpos : 0 < r N := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hM₀ N) hcN)
  have hrdiv := div_pos rpos hcN
  have hd : 0 < d := Nat.ceil_pos.mpr hrdiv
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : r N ≤ (d : ℝ) * c N :=
    (div_le_iff₀ hcN).mp (Nat.le_ceil _)
  have hupp : (d : ℝ) * c N ≤ r N + c N := by
    have h := (lt_div_iff₀ hcN).mp (show (d : ℝ) < (r N + c N) / c N by
      rw [add_div, div_self hcN.ne']
      exact Nat.ceil_lt_add_one hrdiv.le)
    exact h.le
  have hsq : r N ^ 2 = M N + c N :=
    Real.sq_sqrt (add_nonneg (hM₀ N) hcN.le)
  have hLoss : ((k N : ℝ) * M N) / (d : ℝ) ≤ K * r N := by
    apply (div_le_iff₀ hd').2
    calc
      _ ≤ (k N : ℝ) * (r N * r N) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← pow_two, hsq]
        exact le_add_of_nonneg_right hcN.le
      _ ≤ (k N : ℝ) * (((d : ℝ) * c N) * r N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow rpos.le) (Nat.cast_nonneg _)
      _ = ((k N : ℝ) * c N) * r N * (d : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkN rpos.le) hd'.le
  have hWindow : ((k N - (k N - d) : ℕ) : ℝ) * (C * c N) ≤ C * (r N + c N) := by
    calc
      _ ≤ (d : ℝ) * (C * c N) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC hcN.le)
        exact_mod_cast (by omega : k N - (k N - d) ≤ d)
      _ = C * ((d : ℝ) * c N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hupp hC
  have hOutside : ((P N).pathLaw (x N)).real {ω | ω (k N) ∉ Q N} ≤ (B : ℝ) * M N := by
    refine ((P N).pathLaw_real_notMem_quiet_le_sum_tails (hQ N) (x N).property (k N)).trans ?_
    calc
      _ ≤ ∑ _ : Q N, M N := sum_le_sum fun y _ => htail N y (k N)
      _ = (Fintype.card (Q N) : ℝ) * M N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB N) (hM₀ N)
  exact ((P N).pathLaw_real_originalClock_mismatch_le (hQ N) (hreturn N) (x N)
    (k N) hd (hM₀ N) (htail N) hEN).trans (add_le_add (add_le_add hOutside hLoss) hWindow)

theorem tendsto_originalClock_fdd_of_trace {U : Type*} (p : ∀ N, S N → U)
    {m : ℕ} (k : Fin m → ℕ → ℕ) (A : Set (Fin m → U)) {L : ℝ}
    (hmismatch : ∀ i, Tendsto (fun N => ((P N).pathLaw (x N)).real
      {ω | ω (k i N) ≠ (quietTracePath (Q N) (x N) ω (k i N) : S N)}) atTop (𝓝 0))
    (htrace : Tendsto (fun N => ((P N).pathLaw (x N)).real
      {ω | (fun i => p N (quietTracePath (Q N) (x N) ω (k i N))) ∈ A}) atTop (𝓝 L)) :
    Tendsto (fun N => ((P N).pathLaw (x N)).real
      {ω | (fun i => p N (ω (k i N))) ∈ A}) atTop (𝓝 L) := by
  classical
  let E (N : ℕ) : Set (ℕ → S N) := {ω | (fun i => p N (ω (k i N))) ∈ A}
  let F (N : ℕ) : Set (ℕ → S N) :=
    {ω | (fun i => p N (quietTracePath (Q N) (x N) ω (k i N))) ∈ A}
  let D (N : ℕ) (i : Fin m) : Set (ℕ → S N) :=
    {ω | ω (k i N) ≠ (quietTracePath (Q N) (x N) ω (k i N) : S N)}
  let a (N : ℕ) := ((P N).pathLaw (x N)).real (E N)
  let b (N : ℕ) := ((P N).pathLaw (x N)).real (F N)
  let c (N : ℕ) := ((P N).pathLaw (x N)).real (⋃ i, D N i)
  have hc (N : ℕ) : |a N - b N| ≤ c N := by
    have heq (ω : ℕ → S N) (h : ω ∉ ⋃ i, D N i) :
        (fun i => p N (ω (k i N))) =
          fun i => p N (quietTracePath (Q N) (x N) ω (k i N)) := by
      funext i
      exact congrArg (p N) (not_ne_iff.mp (fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)))
    have h₁ : E N ⊆ F N ∪ ⋃ i, D N i := by
      intro ω hω
      by_cases h : ω ∈ ⋃ i, D N i
      · exact Or.inr h
      · apply Or.inl
        change (fun i => p N (quietTracePath (Q N) (x N) ω (k i N))) ∈ A
        rwa [← heq ω h]
    have h₂ : F N ⊆ E N ∪ ⋃ i, D N i := by
      intro ω hω
      by_cases h : ω ∈ ⋃ i, D N i
      · exact Or.inr h
      · apply Or.inl
        change (fun i => p N (ω (k i N))) ∈ A
        rwa [heq ω h]
    have ha : a N ≤ b N + c N :=
      (measureReal_mono h₁).trans (measureReal_union_le _ _)
    have hb : b N ≤ a N + c N :=
      (measureReal_mono h₂).trans (measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdom : Tendsto (fun N => ∑ i, ((P N).pathLaw (x N)).real (D N i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun i N => ((P N).pathLaw (x N)).real (D N i))
      univ (fun i _ => hmismatch i)
  have hzero : Tendsto (fun N => |a N - b N|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun N => (hc N).trans (measureReal_iUnion_fintype_le _)) hdom
  have hdiff : Tendsto (fun N => a N - b N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hzero)
  have hout := hdiff.add htrace
  simpa only [zero_add, sub_add_cancel, a, b, E, F] using hout

end Transfer

end Rhone.MarkovChain.DiscreteProcess
