/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualProcessLaw
public import Rhone.Probability.Skorokhod.CadlagMeasurableModification
public import Rhone.MarkovChain.JumpProcesses.CountableStateMarkov
public import Mathlib.Data.Finset.Sort

/-! # Strong Markov conditioning for the killed degree trajectory -/

public section

namespace Rhone.Diffusion

open MeasureTheory Filter Rhone.MarkovChain
open scoped NNReal MeasureTheory

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ)

private theorem exists_wfKilledProcess :
    ∃ Y : ℝ≥0 → DualClockStream → Option ℕ, (∀ t, Measurable (Y t)) ∧
      (∀ w, IsCadlag (fun t => Y t w)) ∧
      ∀ᵐ w ∂jumpClockMeasure, ∀ t, Y t w = wfKilledTrajectory b a d hb ha hd n w t :=
  exists_measurable_cadlag_modification none
    (aemeasurable_wfKilledTrajectory_apply b a d hb ha hd n)
    (ae_wfKilledTrajectory_cadlag b a d hb ha hd n)

noncomputable def wfKilledProcess : ℝ≥0 → DualClockStream → Option ℕ :=
  (exists_wfKilledProcess b a d hb ha hd n).choose

theorem wfKilledProcess_measurable (t : ℝ≥0) :
    Measurable (wfKilledProcess b a d hb ha hd n t) :=
  (exists_wfKilledProcess b a d hb ha hd n).choose_spec.1 t

theorem wfKilledProcess_cadlag (w : DualClockStream) :
    IsCadlag (fun t => wfKilledProcess b a d hb ha hd n t w) :=
  (exists_wfKilledProcess b a d hb ha hd n).choose_spec.2.1 w

theorem ae_wfKilledProcess_eq_trajectory :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t,
      wfKilledProcess b a d hb ha hd n t w = wfKilledTrajectory b a d hb ha hd n w t :=
  (exists_wfKilledProcess b a d hb ha hd n).choose_spec.2.2

noncomputable def wfKilledFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace DualClockStream) :=
  Filtration.natural (wfKilledProcess b a d hb ha hd n)
    (fun t => (wfKilledProcess_measurable b a d hb ha hd n t).stronglyMeasurable)

local notation "X" => wfKilledProcess b a d hb ha hd n
local notation "F" => wfKilledFiltration b a d hb ha hd n
local notation "P" => wfCemeteryTransition b a d hb ha hd

private theorem monotone_snoc_time {r : ℕ} {v : Fin (r + 1) → ℝ≥0} (hv : Monotone v)
    {u : ℝ≥0} (hu : v (Fin.last r) ≤ u) : Monotone (Fin.snoc v u) := by
  intro i j hij
  induction j using Fin.lastCases with
  | cast j =>
    induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hv (Fin.castSucc_le_castSucc_iff.mp hij)
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
  | last =>
    induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hv (Fin.le_last i)).trans hu
    | last => exact le_rfl

theorem wfKilledProcess_real_cylinder {r : ℕ} (v : Fin (r + 1) → ℝ≥0)
    (hv : Monotone v) (y : Fin (r + 1) → Option ℕ) :
    jumpClockMeasure.real {w | ∀ i, X (v i) w = y i} =
      P (v 0) (some n) (y 0) * ∏ j : Fin r,
        P ((v j.succ : ℝ) - v j.castSucc) (y j.castSucc) (y j.succ) := by
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans
    (wfKilledTrajectory_real_cylinder b a d hb ha hd n v hv y)
  filter_upwards [ae_wfKilledProcess_eq_trajectory b a d hb ha hd n] with w hw
  exact propext (by simp only [hw])

private theorem wfKilledProcess_real_cylinder_inter {r : ℕ} (v : Fin (r + 1) → ℝ≥0)
    (hv : Monotone v) (z : Fin (r + 1) → Option ℕ) (u : ℝ≥0) (hu : v (Fin.last r) ≤ u)
    (y : Option ℕ) :
    jumpClockMeasure.real ({w | ∀ i, X (v i) w = z i} ∩ {w | X u w = y}) =
      jumpClockMeasure.real {w | ∀ i, X (v i) w = z i} *
        P ((u : ℝ) - v (Fin.last r)) (z (Fin.last r)) y := by
  have hE :
      ({w | ∀ i, X (v i) w = z i} ∩ {w | X u w = y}) =
        {w | ∀ i, X ((Fin.snoc v u : Fin (r + 2) → ℝ≥0) i) w =
          (Fin.snoc z y : Fin (r + 2) → Option ℕ) i} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h i => Fin.lastCases (by simpa using h.2) (fun j => by simpa using h.1 j) i,
      fun h => ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last (r + 1))⟩⟩
  rw [hE, wfKilledProcess_real_cylinder b a d hb ha hd n _ (monotone_snoc_time hv hu),
    wfKilledProcess_real_cylinder b a d hb ha hd n _ hv, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last,
    Fin.snoc_last]
  ring

@[expose] def wfKilledPointPayoff (y : Option ℕ) (z : Option ℕ) : ℝ :=
  if z = y then 1 else 0

theorem wfKilledProcess_adapted (t : ℝ≥0) : Measurable[F t] (X t) := by
  apply Measurable.mono (comap_measurable _) _ le_rfl
  exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)

private theorem norm_wfKilledPointPayoff_le_one (y i : Option ℕ) :
    ‖wfKilledPointPayoff y i‖ ≤ 1 := by
  unfold wfKilledPointPayoff
  split <;> norm_num

private theorem norm_wfKilledTransition_le_one (u : ℝ≥0) (y i : Option ℕ) : ‖P u i y‖ ≤ 1 := by
  have h₀ := wfCemeteryTransition_nonneg b a d hb ha hd u.property i
  calc
    _ = P u i y := Real.norm_of_nonneg (h₀ y)
    _ ≤ 1 := le_hasSum (hasSum_wfCemeteryTransition b a d hb ha hd u.property i) y (fun j _ => h₀ j)

theorem setIntegral_wfKilledProcess_future_point (s u : ℝ≥0) (y : Option ℕ)
    {A : Set DualClockStream} (hA : MeasurableSet[F s] A) :
    (∫ w in A, P u (X s w) y ∂jumpClockMeasure) =
      ∫ w in A, wfKilledPointPayoff y (X (s + u) w) ∂jumpClockMeasure := by
  classical
  let f (w : DualClockStream) := P u (X s w) y
  let g (w : DualClockStream) := wfKilledPointPayoff y (X (s + u) w)
  have hP := norm_wfKilledTransition_le_one b a d hb ha hd u y
  have hG := norm_wfKilledPointPayoff_le_one y
  have hfM : Measurable f :=
    (Measurable.of_discrete : Measurable fun j => P u j y).comp
      (wfKilledProcess_measurable b a d hb ha hd n s)
  have hgM : Measurable g :=
    (Measurable.of_discrete : Measurable (wfKilledPointPayoff y)).comp
      (wfKilledProcess_measurable b a d hb ha hd n (s + u))
  have hf : Integrable f jumpClockMeasure :=
    Integrable.of_bound hfM.aestronglyMeasurable 1 (ae_of_all _ fun _ => hP _)
  have hg : Integrable g jumpClockMeasure :=
    Integrable.of_bound hgM.aestronglyMeasurable 1 (ae_of_all _ fun _ => hG _)
  apply setIntegral_eq_of_terminalPointCylinders X _ s hf hg _ hA
  intro B hB
  obtain ⟨T, hs, hT, z, rfl⟩ := hB
  have hCard : 0 < T.card := Finset.card_pos.mpr ⟨s, hs⟩
  obtain ⟨r, hr⟩ : ∃ r, T.card = r + 1 := ⟨T.card - 1, by omega⟩
  let v := T.orderEmbOfFin hr
  have hv : Monotone v := v.monotone
  have hRange : Set.range v = (T : Set ℝ≥0) := T.range_orderEmbOfFin hr
  have hLast : v (Fin.last r) = s := by
    apply le_antisymm (hT _ (T.orderEmbOfFin_mem hr _))
    have hs' : s ∈ Set.range v := by rw [hRange]; exact hs
    obtain ⟨i, hi⟩ := hs'
    exact hi ▸ hv (Fin.le_last i)
  let E : Set DualClockStream := {w | ∀ t ∈ T, X t w = z t}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ t : T, {w | X t.val w = z t.val} by ext w; simp [E]]
    exact MeasurableSet.iInter fun t =>
      (wfKilledProcess_measurable b a d hb ha hd n t.val) (measurableSet_singleton _)
  let D : Set DualClockStream := {w | X (s + u) w = y}
  have hD : MeasurableSet D :=
    (wfKilledProcess_measurable b a d hb ha hd n (s + u)) (measurableSet_singleton _)
  have he : E = {w | ∀ i, X (v i) w = z (v i)} := by
    ext w
    exact ⟨fun h i => h _ (T.orderEmbOfFin_mem hr i), fun h t ht => by
      have ht' : t ∈ Set.range v := by rw [hRange]; exact ht
      obtain ⟨i, rfl⟩ := ht'
      exact h i⟩
  have hMeasure : jumpClockMeasure.real (E ∩ D) =
      jumpClockMeasure.real E * P u (z s) y := by
    rw [he]
    have h := wfKilledProcess_real_cylinder_inter b a d hb ha hd n
      v hv (fun i => z (v i)) (s + u) (hLast.symm ▸ le_add_of_nonneg_right zero_le) y
    simpa only [D, hLast, NNReal.coe_add, add_sub_cancel_left] using h
  change (∫ w in E, f w ∂jumpClockMeasure) = ∫ w in E, g w ∂jumpClockMeasure
  have hC : (∫ w in E, f w ∂jumpClockMeasure) =
      ∫ _ in E, P u (z s) y ∂jumpClockMeasure := by
    apply setIntegral_congr_fun hE
    intro w hw
    exact congrArg (fun i => P u i y) (hw s hs)
  rw [hC, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have hEq : g = D.indicator (fun _ => 1) := by
    funext w
    by_cases he : X (s + u) w = y <;> simp [g, D, wfKilledPointPayoff, he]
  rw [hEq, integral_indicator_const 1 hD, measureReal_restrict_apply hD, smul_eq_mul, mul_one,
    Set.inter_comm D E]
  exact hMeasure.symm

theorem setIntegral_wfKilledProcess_stopping_future_point
    {τ : DualClockStream → ℝ≥0}
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (u : ℝ≥0) (y : Option ℕ)
    {A : Set DualClockStream} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ w in A, P u (X (τ w) w) y ∂jumpClockMeasure) =
      ∫ w in A, wfKilledPointPayoff y (X (τ w + u) w) ∂jumpClockMeasure := by
  have hX := wfKilledProcess_adapted b a d hb ha hd n
  have hP := norm_wfKilledTransition_le_one b a d hb ha hd u y
  have hG := norm_wfKilledPointPayoff_le_one y
  exact setIntegral_stopped_of_rightContinuous hX _ _ Measurable.of_discrete
    Measurable.of_discrete hG hP u (ae_of_all _ fun w =>
      (wfKilledProcess_cadlag b a d hb ha hd n w).isRightContinuous)
    (fun s _ hB => setIntegral_wfKilledProcess_future_point b a d hb ha hd n s u y hB) hτ hA

theorem measurable_wfKilledProcess_stopped
    {τ : DualClockStream → ℝ≥0}
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun w => X (τ w) w) :=
  measurable_stopped_of_rightContinuous (wfKilledProcess_adapted b a d hb ha hd n)
    (fun w => (wfKilledProcess_cadlag b a d hb ha hd n w).isRightContinuous) hτ

theorem measurable_wfKilledProcess_stopped_future
    {τ : DualClockStream → ℝ≥0}
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (u : ℝ≥0) :
    Measurable (fun w => X (τ w + u) w) := by
  refine measurable_of_tendsto_metrizable (f := fun m w => X (dyadicCeilTime m (τ w) + u) w)
    ?_ (tendsto_pi_nhds.mpr ?_)
  · intro m
    refine measurable_stoppingTime_comp_of_countable_range (isStoppingTime_dyadicCeilTime hτ m)
      ((countable_range_dyadicCeilTime m).mono ?_) (fun t => by
        exact wfKilledProcess_measurable b a d hb ha hd n (t + u))
    rintro _ ⟨w, rfl⟩
    exact ⟨τ w, rfl⟩
  · intro w
    apply tendsto_comp_of_rightContinuous_of_eventually_ge
      (wfKilledProcess_cadlag b a d hb ha hd n w).isRightContinuous
    · exact (tendsto_dyadicCeilTime (τ w)).add_const u
    · exact Eventually.of_forall fun m => add_le_add_left (le_dyadicCeilTime m (τ w)) u

theorem condExp_wfKilledProcess_stopping_future_point
    {τ : DualClockStream → ℝ≥0}
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (u : ℝ≥0) (y : Option ℕ) :
    jumpClockMeasure[(fun w => wfKilledPointPayoff y (X (τ w + u) w)) | hτ.measurableSpace] =ᵐ[
      jumpClockMeasure] fun w => P u (X (τ w) w) y := by
  have hP := norm_wfKilledTransition_le_one b a d hb ha hd u y
  have hG := norm_wfKilledPointPayoff_le_one y
  have hf : Measurable (fun w => wfKilledPointPayoff y (X (τ w + u) w)) :=
    (Measurable.of_discrete : Measurable (wfKilledPointPayoff y)).comp
      (measurable_wfKilledProcess_stopped_future b a d hb ha hd n hτ u)
  have hg : Measurable[hτ.measurableSpace] (fun w => P u (X (τ w) w) y) :=
    (Measurable.of_discrete : Measurable fun i => P u i y).comp
      (measurable_wfKilledProcess_stopped b a d hb ha hd n hτ)
  have hgi : Integrable (fun w => P u (X (τ w) w) y) jumpClockMeasure :=
    Integrable.of_bound (hg.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun _ => hP _)
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le
    (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun _ => hG _))
    (fun _ _ _ => hgi.integrableOn)
    (fun _ hA _ => setIntegral_wfKilledProcess_stopping_future_point b a d hb ha hd n hτ u y hA)
    hg.stronglyMeasurable.aestronglyMeasurable

end Rhone.Diffusion
