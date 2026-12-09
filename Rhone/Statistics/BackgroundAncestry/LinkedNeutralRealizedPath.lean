/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterCounts
public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralGenerationPath

/-! # Actual selected pedigrees given count paths approximating an interior trajectory -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology MeasureTheory ProbabilityTheory Rhone.MarkovChain
  Rhone.MarkovChain.TwoTypeAugmented Rhone.MarkovChain.TwoTypeCapture
open scoped Matrix.Norms.Operator

theorem linkedPairP_action {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 < w) (j : Fin (N+1))
    (r d : unitInterval) (H : LinkedPairState → ℝ) (b c : Bool) :
    (linkedPairP hN w hw j r d).mulVec H (.inl (b,c)) =
      linkedPairExpectation hN w hw j r d b c (fun a e => H (.inl (a,e))) (fun a => H (.inr a)) := by
  classical
  let μ := linkedNeutralParent hN w hw j r d b
  let ν := linkedNeutralParent hN w hw j r d c
  let : IsProbabilityMeasure μ := linkedNeutralParent_probability hN w hw j r d b
  let : IsProbabilityMeasure ν := linkedNeutralParent_probability hN w hw j r d c
  let state (z : ParentId j × ParentId j) : LinkedPairState :=
    if z.1=z.2 then .inr (parentBackground z.1) else .inl (parentBackground z.1,parentBackground z.2)
  have ha (t : LinkedPairState) : linkedPairP hN w hw j r d (.inl (b,c)) t =
      ∫ z, pairAtom (state z) t ∂(μ.prod ν) := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z.1=z.2 <;> simp [state,h]
  change ∑ t, linkedPairP hN w hw j r d (.inl (b,c)) t * H t = _
  simp_rw [ha,← integral_mul_const]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show (∑ t, pairAtom (state z) t * H t) = H (state z) by simp [pairAtom,ite_mul]]
  by_cases h : z.1=z.2 <;> simp [state,h]

theorem roster_step_action {N : ℕ} (hN : 0 < N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k, 0 < w k) (r : ℕ → unitInterval) (H : LinkedPairState → ℝ) (k : ℕ) :
    rosterWordRead hN x w hw r H (k+1) =
      (linkedPairP hN (w k) (hw k) (twoTypeRosterCountIndex (x k)) (r k) (rosterShare hN (x k))).mulVec
        (rosterWordRead hN x w hw r H k) := by
  funext s
  rcases s with ⟨a,b⟩ | b
  · exact (linkedPairP_action _ _ _ _ _ _ _ _ _).symm
  · change H (.inr b) = ∑ t, pairAtom (.inr b) t * rosterWordRead hN x w hw r H k t
    simp [pairAtom,ite_mul,rosterWordRead_absorbed]

theorem rosterWordRead_generationProduct (B : Background) (n m : ℕ)
    (x : ℕ → Fin (census n) → Bool) (r : ℕ → unitInterval)
    (hj : ∀ j k, j+k+1=m → twoTypeRosterCount (x k) = (B.roundedCount (generationTime n j) n).val)
    (hr : ∀ j k, j+k+1=m → r k = B.rareSwitch (generationTime n j) n)
    (H : LinkedPairState → ℝ) :
    rosterWordRead (census_pos n) x (fun _ => 1) (fun _ => one_pos) r H m =
      (B.generationProduct n m).mulVec H := by
  have he (k : ℕ) (j : ℕ) (h : j+k=m) :
      (B.generationProduct n j).mulVec (rosterWordRead (census_pos n) x (fun _ => 1) (fun _ => one_pos) r H k) =
        (B.generationProduct n m).mulVec H := by
    induction k generalizing j with
    | zero => subst m; rfl
    | succ k ih =>
      have hidx : j+k+1=m := by omega
      have hc : twoTypeRosterCountIndex (x k) = B.roundedCount (generationTime n j) n := Fin.ext (hj j k hidx)
      have hd : rosterShare (census_pos n) (x k) = B.roundedDonor (generationTime n j) n := by
        apply Subtype.ext
        change (twoTypeRosterCount (x k):ℝ)/census n = _
        rw [hj j k hidx]
        rfl
      rw [roster_step_action,hc,hd,hr j k hidx]
      simpa only [generationProduct,Matrix.mulVec_mulVec,finiteStep,linkedPairChain] using ih (j+1) (by omega)
  simpa [generationProduct] using he m 0 (by omega)

noncomputable def roundedForwardRoster (B : Background) (n m : ℕ) (terminal : Fin (census n) → Bool)
    (k : ℕ) : Fin (census n) → Bool :=
  if k < m then (twoTypeRosterCountIndex_surjective (census n)
    (B.roundedCount (generationTime n (m-(k+1))) n)).choose else terminal

noncomputable def reverseSwitch (B : Background) (n m k : ℕ) : unitInterval :=
  B.rareSwitch (generationTime n (m-(k+1))) n

theorem roundedForward_count (B : Background) (n m : ℕ) (terminal : Fin (census n) → Bool)
    {k : ℕ} (hk : k < m) :
    twoTypeRosterCount (B.roundedForwardRoster n m terminal k) =
      (B.roundedCount (generationTime n (m-(k+1))) n).val := by
  rw [roundedForwardRoster,ite_eq_left hk]
  exact congrArg Fin.val (twoTypeRosterCountIndex_surjective (census n)
    (B.roundedCount (generationTime n (m-(k+1))) n)).choose_spec

noncomputable def pedigreeConditional {N : ℕ} (hN : 0 < N) (m : ℕ) (x : ℕ → Fin N → Bool)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (r : ℕ → unitInterval) (a b : Fin N) (H : LinkedPairState → ℝ) :=
  ∫ z, H (actualTrace (extendSelectedRoster (x 0) (wordRosters z)) m (fun t => (z t).1) a b)
    ∂(cond (selectedLinkedWord hN w hw r (x 0) m) (wordRosters ⁻¹' countAndTerminalRoster x a b))

theorem actual_rounded_count_path (B : Background) (n m : ℕ) (terminal : Fin (census n) → Bool)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (a b : Fin (census n)) (H : LinkedPairState → ℝ) :
    pedigreeConditional (census_pos n) m (B.roundedForwardRoster n m terminal) w hw (B.reverseSwitch n m) a b H =
      (B.generationProduct n m).mulVec H (typedPair terminal a b) := by
  let x := B.roundedForwardRoster n m terminal
  have hi (k : ℕ) (h : k < m) : 0 < twoTypeRosterCount (x k) ∧ twoTypeRosterCount (x k) < census n := by
    change 0 < twoTypeRosterCount (B.roundedForwardRoster n m terminal k) ∧ _
    rw [B.roundedForward_count n m terminal h]
    exact B.roundedCount_interior _ _
  have hc (j k : ℕ) (h : j+k+1=m) : twoTypeRosterCount (x k) = (B.roundedCount (generationTime n j) n).val := by
    rw [B.roundedForward_count n m terminal (by omega : k < m),show m-(k+1)=j by omega]
  have hr (j k : ℕ) (h : j+k+1=m) : B.reverseSwitch n m k = B.rareSwitch (generationTime n j) n := by
    simp only [reverseSwitch,show m-(k+1)=j by omega]
  have he := actual_selected_count_genealogy (census_pos n) x w hw (B.reverseSwitch n m) H m a b
    (fun k h => (hi k h).1) (fun k h => (hi k h).2)
  rw [rosterWordRead_fitness_invariant _ _ _ _ _ (fun _ => 1) (fun _ => one_pos) _ _
    (fun k h => (hi k h).1) (fun k h => (hi k h).2),
    B.rosterWordRead_generationProduct n m x _ hc hr H] at he
  have hterm : x m = terminal := by simp [x,roundedForwardRoster]
  rw [hterm] at he
  exact he

theorem actual_rounded_count_path_limit (B : Background) {T : ℝ} (hT : 0 ≤ T)
    (terminal : (n : ℕ) → Fin (census n) → Bool) (a b : (n : ℕ) → Fin (census n))
    (s : LinkedPairState) (hs : ∀ n, typedPair (terminal n) (a n) (b n) = s)
    (w : ℕ → ℕ → ℝ) (hw : ∀ n k, 0 < w n k) (H : LinkedPairState → ℝ) :
    Tendsto (fun n => pedigreeConditional (census_pos n) (generationsAt n T)
      (B.roundedForwardRoster n (generationsAt n T) (terminal n)) (w n) (hw n)
      (B.reverseSwitch n (generationsAt n T)) (a n) (b n) H) atTop
      (𝓝 ((B.transition 0 T).mulVec H s)) := by
  simp_rw [B.actual_rounded_count_path,hs]
  change Tendsto (fun n => ∑ t, B.generationProduct n (generationsAt n T) s t * H t)
    atTop (𝓝 (∑ t, B.transition 0 T s t * H t))
  apply tendsto_finsetSum _ (fun t _ => ?_)
  have h := ((continuous_apply t).comp (continuous_apply s)).continuousAt.tendsto.comp (B.generationProduct_tendsto hT)
  exact h.mul_const (H t)

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
