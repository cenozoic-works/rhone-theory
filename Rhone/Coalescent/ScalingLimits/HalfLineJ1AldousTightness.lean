/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1ModulusTightness
public import Rhone.MarkovChain.PathConvergence.HalfLineBorelLaw
public import Rhone.MarkovChain.ChainIncrements

/-!
# Discrete-time Aldous tightness criterion on half-line Skorokhod J1

Source: billingsley1999, ch. 3, sec. 16, Thm 16.8, pp. 175–176;
ethier_kurtz1986, ch. 3, sec. 8, Thm 8.6, pp. 137–138.
-/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Finset Set Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal

section StoppingTimes

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Source: ethier_kurtz1986, ch. 3, sec. 8. -/
def IsDiscreteStoppingTime (τ : (ℕ → S) → ℕ) : Prop :=
  ∀ k : ℕ, MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] {ω | τ ω ≤ k}

set_option linter.unusedFintypeInType false in
private theorem measurableSet_piLE_of_depends_le {k : ℕ} {P : (ℕ → S) → Prop}
    (hP : ∀ ω₁ ω₂ : ℕ → S, (∀ j ≤ k, ω₁ j = ω₂ j) → (P ω₁ ↔ P ω₂)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] {ω | P ω} := by
  let proj : (ℕ → S) → (Fin (k + 1) → S) := fun ω i => ω i.val
  have hproj : Measurable[Filtration.piLE (X := fun _ : ℕ => S) k] proj := by
    let _ : MeasurableSpace (ℕ → S) := Filtration.piLE (X := fun _ : ℕ => S) k
    refine Measurable.of_eval fun i => ?_
    exact (DiscreteProcess.measurable_eval_piLE (S := S) i.val).mono
      ((Filtration.piLE (X := fun _ : ℕ => S)).mono (Nat.lt_succ_iff.mp i.isLt)) le_rfl
  let Q : Set (Fin (k + 1) → S) := {v | P (fun n => if h : n ≤ k then v ⟨n, by omega⟩ else v 0)}
  have hset : {ω | P ω} = proj ⁻¹' Q := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Q, proj]
    refine hP ω (fun n => if h : n ≤ k then ω n else ω 0) fun j hj => ?_
    simp only [hj, ↓reduceDIte]
  rw [hset]
  exact hproj MeasurableSet.of_discrete

set_option linter.unusedFintypeInType false in
theorem IsDiscreteStoppingTime.of_depends_le {τ : (ℕ → S) → ℕ}
    (h : ∀ k : ℕ, ∀ ω₁ ω₂ : ℕ → S, (∀ j ≤ k, ω₁ j = ω₂ j) → (τ ω₁ ≤ k ↔ τ ω₂ ≤ k)) :
    IsDiscreteStoppingTime τ :=
  fun k => measurableSet_piLE_of_depends_le (h k)

omit [Fintype S] [DiscreteMeasurableSpace S] in
theorem IsDiscreteStoppingTime.measurable {τ : (ℕ → S) → ℕ} (hτ : IsDiscreteStoppingTime τ) :
    Measurable τ := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
  have hset : τ ⁻¹' {k} = if k = 0 then {ω | τ ω ≤ 0} else {ω | τ ω ≤ k} \ {ω | τ ω ≤ k - 1} := by
    ext ω
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_le]
      omega
  rw [hset]
  split_ifs
  · exact Filtration.piLE.le 0 _ (hτ 0)
  · exact (Filtration.piLE.le k _ (hτ k)).diff (Filtration.piLE.le (k - 1) _ (hτ (k - 1)))

omit [Fintype S] [DiscreteMeasurableSpace S] in
theorem IsDiscreteStoppingTime.measurableSet_eq {τ : (ℕ → S) → ℕ}
    (hτ : IsDiscreteStoppingTime τ) (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] {ω | τ ω = k} := by
  by_cases hk : k = 0
  · subst hk
    simpa only [Nat.le_zero] using hτ 0
  · have hset : {ω | τ ω = k} = {ω | τ ω ≤ k} \ {ω | τ ω ≤ k - 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      omega
    rw [hset]
    exact (hτ k).diff
      ((Filtration.piLE (X := fun _ : ℕ => S)).mono (Nat.sub_le k 1) _ (hτ (k - 1)))

omit [Fintype S] [DiscreteMeasurableSpace S] in
theorem IsDiscreteStoppingTime.stronglyMeasurable_indicator_interval
    {σ ρ : (ℕ → S) → ℕ} (hσ : IsDiscreteStoppingTime σ) (hρ : IsDiscreteStoppingTime ρ)
    (l : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l]
      (fun ω : ℕ → S => if σ ω ≤ l ∧ l < ρ ω then (1 : ℝ) else 0) := by
  have hset : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) l] {ω | σ ω ≤ l ∧ l < ρ ω} := by
    have heq : {ω | σ ω ≤ l ∧ l < ρ ω} = {ω | σ ω ≤ l} ∩ ({ω | ρ ω ≤ l})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
    rw [heq]
    exact (hσ l).inter (hρ l).compl
  have heq : (fun ω : ℕ → S => if σ ω ≤ l ∧ l < ρ ω then (1 : ℝ) else 0) =
      ({ω | σ ω ≤ l ∧ l < ρ ω}).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [heq]
  exact stronglyMeasurable_const.indicator hset

omit [Fintype S] in
theorem IsDiscreteStoppingTime.stronglyMeasurable_stopped_indicator
    {σ ρ : (ℕ → S) → ℕ} (hσ : IsDiscreteStoppingTime σ) (hρ : IsDiscreteStoppingTime ρ)
    (y : S → ℝ) (l : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l]
      (fun ω : ℕ → S => if σ ω ≤ l ∧ l < ρ ω then y (ω (σ ω)) else 0) := by
  have hrew : (fun ω : ℕ → S => if σ ω ≤ l ∧ l < ρ ω then y (ω (σ ω)) else 0) =
      fun ω => ∑ j ∈ range (l + 1),
        ({ω : ℕ → S | σ ω = j} ∩ ({ω : ℕ → S | ρ ω ≤ l})ᶜ).indicator (fun ω => y (ω j)) ω := by
    funext ω
    by_cases h : σ ω ≤ l ∧ l < ρ ω
    · rw [ite_eq_left h, Finset.sum_eq_single (σ ω)]
      · have hmem : ω ∈ {ω' : ℕ → S | σ ω' = σ ω} ∩ ({ω' : ℕ → S | ρ ω' ≤ l})ᶜ :=
          ⟨rfl, not_le.mpr h.2⟩
        rw [Set.indicator_of_mem hmem]
      · intro j _ hj
        rw [Set.indicator_of_notMem (fun hm => hj hm.1.symm)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)) hnot
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem]
      intro hm
      have h1 : σ ω = j := hm.1
      have h2 : ¬ ρ ω ≤ l := hm.2
      exact h ⟨h1 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), not_le.mp h2⟩
  rw [hrew]
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hset : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) l]
      ({ω : ℕ → S | σ ω = j} ∩ ({ω : ℕ → S | ρ ω ≤ l})ᶜ) :=
    ((Filtration.piLE (X := fun _ : ℕ => S)).mono hjl _ (hσ.measurableSet_eq j)).inter (hρ l).compl
  have hyj : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l]
      (fun ω : ℕ → S => y (ω j)) :=
    ((Measurable.of_discrete (f := y)).comp
      ((DiscreteProcess.measurable_eval_piLE (S := S) j).mono
        ((Filtration.piLE (X := fun _ : ℕ => S)).mono hjl) le_rfl)).stronglyMeasurable
  exact hyj.indicator hset

private theorem sum_range_ite_sub_eq {a : ℕ → ℝ} {M s r : ℕ} (hsr : s ≤ r) (hrM : r ≤ M) :
    (∑ l ∈ range M, if s ≤ l ∧ l < r then a (l + 1) - a l else 0) = a r - a s := by
  have hfilt : (range M).filter (fun l => s ≤ l ∧ l < r) = Finset.Ico s r := by
    ext l
    simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_Ico_eq_sum_range]
  have hcongr : ∑ k ∈ range (r - s), (a (s + k + 1) - a (s + k)) =
      ∑ k ∈ range (r - s), (a (s + (k + 1)) - a (s + k)) :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc]
  rw [hcongr, Finset.sum_range_sub (fun k => a (s + k)) (r - s), Nat.add_sub_cancel' hsr, add_zero]

private theorem sum_range_ite_one_eq {M s r : ℕ} (hsr : s ≤ r) (hrM : r ≤ M) :
    (∑ l ∈ range M, if s ≤ l ∧ l < r then (1 : ℝ) else 0) = ((r - s : ℕ) : ℝ) := by
  have h := sum_range_ite_sub_eq (a := fun k : ℕ => (k : ℝ)) hsr hrM
  have h1 : ∀ l ∈ range M, (if s ≤ l ∧ l < r then ((l + 1 : ℕ) : ℝ) - (l : ℝ) else 0) =
      if s ≤ l ∧ l < r then (1 : ℝ) else 0 := by
    intro l _
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1] at h
  rw [h, Nat.cast_sub hsr]

/-- Source: ethier_kurtz1986, ch. 3, sec. 8. -/
theorem finChain_stopping_sq_increment_le (C : FinChain S) (x : S) (y : S → ℝ)
    (hy01 : ∀ z, y z ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) {B c : ℝ} (_hB : 0 ≤ B) (_hc : 0 ≤ c)
    (h1 : ∀ z, |C.expect y z - y z| ≤ B * c)
    (h2 : ∀ z, |C.expect (fun w => y w ^ 2) z - y z ^ 2| ≤ B * c)
    {σ ρ : (ℕ → S) → ℕ} (hσ : IsDiscreteStoppingTime σ) (hρ : IsDiscreteStoppingTime ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρM : ∀ ω, ρ ω ≤ M) :
    ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂C.pathLaw x ≤
      3 * B * c * ∫ ω, ((ρ ω - σ ω : ℕ) : ℝ) ∂C.pathLaw x := by
  let ind : ℕ → (ℕ → S) → ℝ := fun l ω => if σ ω ≤ l ∧ l < ρ ω then 1 else 0
  let yInd : ℕ → (ℕ → S) → ℝ := fun l ω => if σ ω ≤ l ∧ l < ρ ω then y (ω (σ ω)) else 0
  have hindM (l : ℕ) : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l] (ind l) :=
    hσ.stronglyMeasurable_indicator_interval hρ l
  have hyIndM (l : ℕ) : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l] (yInd l) :=
    hσ.stronglyMeasurable_stopped_indicator hρ y l
  have hindB (l : ℕ) (ω : ℕ → S) : |ind l ω| ≤ 1 := by
    dsimp only [ind]; split_ifs <;> norm_num
  have hyIndB (l : ℕ) (ω : ℕ → S) : |yInd l ω| ≤ 1 := by
    dsimp only [yInd]
    split_ifs
    · rw [abs_of_nonneg (hy01 _).1]; exact (hy01 _).2
    · norm_num
  have hterm (l : ℕ) (ω : ℕ → S) :
      (if σ ω ≤ l ∧ l < ρ ω then
        (y (ω (l + 1)) ^ 2 - y (ω l) ^ 2) - 2 * y (ω (σ ω)) * (y (ω (l + 1)) - y (ω l))
      else 0) =
      ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l)) := by
    dsimp only [ind, yInd]
    split_ifs <;> ring
  have hsq : ∀ ω : ℕ → S,
      (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 =
        ∑ l ∈ range M,
          (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
            2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) := by
    intro ω
    have hA := sum_range_ite_sub_eq (a := fun k => y (ω k) ^ 2) (hσρ ω) (hρM ω)
    have hB' := sum_range_ite_sub_eq (a := fun k => y (ω k)) (hσρ ω) (hρM ω)
    calc (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2
        = (y (ω (ρ ω)) ^ 2 - y (ω (σ ω)) ^ 2) -
            2 * y (ω (σ ω)) * (y (ω (ρ ω)) - y (ω (σ ω))) := by ring
      _ = (∑ l ∈ range M, if σ ω ≤ l ∧ l < ρ ω then y (ω (l + 1)) ^ 2 - y (ω l) ^ 2 else 0) -
          2 * y (ω (σ ω)) *
            (∑ l ∈ range M, if σ ω ≤ l ∧ l < ρ ω then y (ω (l + 1)) - y (ω l) else 0) := by
          rw [hA, hB']
      _ = ∑ l ∈ range M,
            if σ ω ≤ l ∧ l < ρ ω then
              (y (ω (l + 1)) ^ 2 - y (ω l) ^ 2) - 2 * y (ω (σ ω)) * (y (ω (l + 1)) - y (ω l))
            else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
      _ = _ := Finset.sum_congr rfl fun l _ => hterm l ω
  have hint_part (l : ℕ) (f : S → ℝ) (m : ℕ) (H : (ℕ → S) → ℝ)
      (hHM : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S) l] H)
      (hHB : ∀ ω, |H ω| ≤ 1) :
      Integrable (fun ω => H ω * f (ω m)) (C.pathLaw x) := by
    refine Integrable.of_bound
      (((hHM.mono (Filtration.piLE.le l)).measurable).mul
        ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply m))).aestronglyMeasurable
      (1 * ∑ z, |f z|) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hHB ω) (FinChain.abs_le_sum_abs f _) (abs_nonneg _) zero_le_one
  have hint_l (l : ℕ) : Integrable (fun ω =>
      ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) (C.pathLaw x) :=
    ((hint_part l (fun z => y z ^ 2) (l + 1) (ind l) (hindM l) (hindB l)).sub
      (hint_part l (fun z => y z ^ 2) l (ind l) (hindM l) (hindB l))).sub
      (((hint_part l y (l + 1) (yInd l) (hyIndM l) (hyIndB l)).sub
        (hint_part l y l (yInd l) (hyIndM l) (hyIndB l))).const_mul 2)
  have hstep_le (l : ℕ) :
      ∫ ω, (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) ∂C.pathLaw x ≤
        ∫ ω, (3 * B * c) * ind l ω ∂C.pathLaw x := by
    have hI1 := hint_part l (fun z => y z ^ 2) (l + 1) (ind l) (hindM l) (hindB l)
    have hI2 := hint_part l (fun z => y z ^ 2) l (ind l) (hindM l) (hindB l)
    have hI3 := hint_part l y (l + 1) (yInd l) (hyIndM l) (hyIndB l)
    have hI4 := hint_part l y l (yInd l) (hyIndM l) (hyIndB l)
    have hI5 := hint_part l (C.expect (fun z => y z ^ 2)) l (ind l) (hindM l) (hindB l)
    have hI6 := hint_part l (C.expect y) l (yInd l) (hyIndM l) (hyIndB l)
    have hsucc2 := C.integral_mul_eval_succ x l (fun z => y z ^ 2) (hindM l) (hindB l)
    have hsucc1 := C.integral_mul_eval_succ x l y (hyIndM l) (hyIndB l)
    have hL1 : ∫ ω, (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) ∂C.pathLaw x =
        (∫ ω, ind l ω * y (ω (l + 1)) ^ 2 ∂C.pathLaw x -
          ∫ ω, ind l ω * y (ω l) ^ 2 ∂C.pathLaw x) -
        2 * (∫ ω, yInd l ω * y (ω (l + 1)) ∂C.pathLaw x -
          ∫ ω, yInd l ω * y (ω l) ∂C.pathLaw x) := by
      have s1 := integral_sub (hI1.sub hI2) ((hI3.sub hI4).const_mul 2)
      simp only [Pi.sub_apply] at s1
      have s2 := integral_sub hI1 hI2
      have s3 := integral_const_mul (2 : ℝ) (fun ω => yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))
        (μ := C.pathLaw x)
      have s4 := integral_sub hI3 hI4
      linarith
    have hR1 : ∫ ω, (ind l ω * C.expect (fun z => y z ^ 2) (ω l) - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * C.expect y (ω l) - yInd l ω * y (ω l))) ∂C.pathLaw x =
        (∫ ω, ind l ω * C.expect (fun z => y z ^ 2) (ω l) ∂C.pathLaw x -
          ∫ ω, ind l ω * y (ω l) ^ 2 ∂C.pathLaw x) -
        2 * (∫ ω, yInd l ω * C.expect y (ω l) ∂C.pathLaw x -
          ∫ ω, yInd l ω * y (ω l) ∂C.pathLaw x) := by
      have s1 := integral_sub (hI5.sub hI2) ((hI6.sub hI4).const_mul 2)
      simp only [Pi.sub_apply] at s1
      have s2 := integral_sub hI5 hI2
      have s3 := integral_const_mul (2 : ℝ)
        (fun ω => yInd l ω * C.expect y (ω l) - yInd l ω * y (ω l)) (μ := C.pathLaw x)
      have s4 := integral_sub hI6 hI4
      linarith
    have hE : ∫ ω, (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
        2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) ∂C.pathLaw x =
        ∫ ω, (ind l ω * C.expect (fun z => y z ^ 2) (ω l) - ind l ω * y (ω l) ^ 2 -
          2 * (yInd l ω * C.expect y (ω l) - yInd l ω * y (ω l))) ∂C.pathLaw x := by
      rw [hL1, hR1, hsucc2, hsucc1]
    rw [hE]
    have hind_int : Integrable (fun ω => (3 * B * c) * ind l ω) (C.pathLaw x) := by
      have h1' := hint_part l (fun _ => (1 : ℝ)) l (ind l) (hindM l) (hindB l)
      simpa only [mul_one] using h1'.const_mul (3 * B * c)
    refine integral_mono ((hI5.sub hI2).sub ((hI6.sub hI4).const_mul 2)) hind_int fun ω => ?_
    dsimp only [ind, yInd]
    split_ifs
    · have ha1 : |C.expect y (ω l) - y (ω l)| ≤ B * c := h1 (ω l)
      have ha2 : |C.expect (fun w => y w ^ 2) (ω l) - y (ω l) ^ 2| ≤ B * c := h2 (ω l)
      have hy0 : 0 ≤ y (ω (σ ω)) := (hy01 _).1
      have hy1 : y (ω (σ ω)) ≤ 1 := (hy01 _).2
      have h21 : -(2 * y (ω (σ ω)) * (C.expect y (ω l) - y (ω l))) ≤ 2 * (B * c) := by
        have habs : |2 * y (ω (σ ω)) * (C.expect y (ω l) - y (ω l))| ≤ 2 * (B * c) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy0]
          have hnn := abs_nonneg (C.expect y (ω l) - y (ω l))
          nlinarith
        linarith [neg_le_abs (2 * y (ω (σ ω)) * (C.expect y (ω l) - y (ω l)))]
      have h22 : C.expect (fun w => y w ^ 2) (ω l) - y (ω l) ^ 2 ≤ B * c :=
        (le_abs_self _).trans ha2
      linarith
    · simp
  have hsum_ind : ∀ ω : ℕ → S, ∑ l ∈ range M, (3 * B * c) * ind l ω =
      (3 * B * c) * ((ρ ω - σ ω : ℕ) : ℝ) := by
    intro ω
    rw [← Finset.mul_sum]
    congr 1
    exact sum_range_ite_one_eq (hσρ ω) (hρM ω)
  have hind_int (l : ℕ) : Integrable (fun ω => (3 * B * c) * ind l ω) (C.pathLaw x) := by
    have h1' := hint_part l (fun _ => (1 : ℝ)) l (ind l) (hindM l) (hindB l)
    simpa only [mul_one] using h1'.const_mul (3 * B * c)
  calc ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂C.pathLaw x
      = ∫ ω, ∑ l ∈ range M,
          (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
            2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) ∂C.pathLaw x :=
        integral_congr_ae (Eventually.of_forall hsq)
    _ = ∑ l ∈ range M, ∫ ω,
          (ind l ω * y (ω (l + 1)) ^ 2 - ind l ω * y (ω l) ^ 2 -
            2 * (yInd l ω * y (ω (l + 1)) - yInd l ω * y (ω l))) ∂C.pathLaw x :=
        integral_finsetSum _ fun l _ => hint_l l
    _ ≤ ∑ l ∈ range M, ∫ ω, (3 * B * c) * ind l ω ∂C.pathLaw x :=
        Finset.sum_le_sum fun l _ => hstep_le l
    _ = ∫ ω, ∑ l ∈ range M, (3 * B * c) * ind l ω ∂C.pathLaw x :=
        (integral_finsetSum _ fun l _ => hind_int l).symm
    _ = ∫ ω, (3 * B * c) * ((ρ ω - σ ω : ℕ) : ℝ) ∂C.pathLaw x :=
        integral_congr_ae (Eventually.of_forall hsum_ind)
    _ = 3 * B * c * ∫ ω, ((ρ ω - σ ω : ℕ) : ℝ) ∂C.pathLaw x := integral_const_mul _ _

end StoppingTimes

section GreedyExits

variable {S : Type*}

/-- Source: ethier_kurtz1986, ch. 3, sec. 8. -/
noncomputable def nextExitStep (y : S → ℝ) (ε : ℝ) (M k : ℕ) (ω : ℕ → S) : ℕ := by
  classical
  exact if h : ((Finset.Ioc k M).filter fun l => ε < |y (ω l) - y (ω k)|).Nonempty then
    ((Finset.Ioc k M).filter fun l => ε < |y (ω l) - y (ω k)|).min' h
  else M + 1

/-- Source: ethier_kurtz1986, ch. 3, sec. 8. -/
noncomputable def greedyExit (y : S → ℝ) (ε : ℝ) (M : ℕ) : ℕ → (ℕ → S) → ℕ
  | 0, _ => 0
  | r + 1, ω =>
    let k := greedyExit y ε M r ω
    if M + 1 ≤ k then M + 1 else nextExitStep y ε M k ω

theorem nextExitStep_le (y : S → ℝ) (ε : ℝ) (M k : ℕ) (ω : ℕ → S) :
    nextExitStep y ε M k ω ≤ M + 1 := by
  classical
  unfold nextExitStep
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    have hM := (Finset.mem_Ioc.mp (mem_filter.mp hm).1).2
    omega
  · exact le_rfl

theorem lt_nextExitStep (y : S → ℝ) (ε : ℝ) (M k : ℕ) (hk : k ≤ M) (ω : ℕ → S) :
    k < nextExitStep y ε M k ω := by
  classical
  unfold nextExitStep
  split_ifs with h
  · exact (Finset.mem_Ioc.mp (mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

theorem nextExitStep_gt_eps {y : S → ℝ} {ε : ℝ} {M k : ℕ} {ω : ℕ → S}
    (h : nextExitStep y ε M k ω ≤ M) :
    ε < |y (ω (nextExitStep y ε M k ω)) - y (ω k)| := by
  classical
  unfold nextExitStep at h ⊢
  split_ifs at h ⊢ with hne
  · exact (mem_filter.mp (Finset.min'_mem _ hne)).2
  · omega

theorem abs_le_of_lt_nextExitStep {y : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {M k l : ℕ} {ω : ℕ → S}
    (hkl : k ≤ l) (hl : l < nextExitStep y ε M k ω) (hlM : l ≤ M) :
    |y (ω l) - y (ω k)| ≤ ε := by
  classical
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · simpa only [sub_self, abs_zero] using hε
  · by_contra hgt
    push Not at hgt
    have hmem : l ∈ (Finset.Ioc k M).filter fun j => ε < |y (ω j) - y (ω k)| :=
      mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hlM⟩, hgt⟩
    have hne : ((Finset.Ioc k M).filter fun j => ε < |y (ω j) - y (ω k)|).Nonempty := ⟨l, hmem⟩
    have hmin : nextExitStep y ε M k ω ≤ l := by
      unfold nextExitStep
      rw [dite_eq_left hne]
      exact Finset.min'_le _ l hmem
    omega

theorem greedyExit_le (y : S → ℝ) (ε : ℝ) (M r : ℕ) (ω : ℕ → S) :
    greedyExit y ε M r ω ≤ M + 1 := by
  cases r with
  | zero => simp [greedyExit]
  | succ r =>
    simp only [greedyExit]
    split_ifs
    · exact le_rfl
    · exact nextExitStep_le y ε M _ ω

theorem greedyExit_mono_step (y : S → ℝ) (ε : ℝ) (M r : ℕ) (ω : ℕ → S) :
    greedyExit y ε M r ω ≤ greedyExit y ε M (r + 1) ω := by
  simp only [greedyExit]
  split_ifs with h
  · exact greedyExit_le y ε M r ω
  · exact (lt_nextExitStep y ε M _ (by omega) ω).le

theorem greedyExit_jump_gt {y : S → ℝ} {ε : ℝ} {M r : ℕ} {ω : ℕ → S}
    (h : greedyExit y ε M (r + 1) ω ≤ M) :
    ε < |y (ω (greedyExit y ε M (r + 1) ω)) - y (ω (greedyExit y ε M r ω))| := by
  have hr : greedyExit y ε M r ω ≤ M := (greedyExit_mono_step y ε M r ω).trans h
  simp only [greedyExit, show ¬ (M + 1 ≤ greedyExit y ε M r ω) by omega, ↓reduceIte] at h ⊢
  exact nextExitStep_gt_eps h

theorem greedyExit_abs_le_between {y : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {M r l : ℕ} {ω : ℕ → S}
    (h1 : greedyExit y ε M r ω ≤ l) (h2 : l < greedyExit y ε M (r + 1) ω) (h3 : l ≤ M) :
    |y (ω l) - y (ω (greedyExit y ε M r ω))| ≤ ε := by
  have hr : greedyExit y ε M r ω ≤ M := h1.trans h3
  simp only [greedyExit, show ¬ (M + 1 ≤ greedyExit y ε M r ω) by omega, ↓reduceIte] at h2
  exact abs_le_of_lt_nextExitStep hε h1 h2 h3

theorem greedyExit_depends_le (y : S → ℝ) (ε : ℝ) (M r : ℕ) :
    ∀ k : ℕ, ∀ ω₁ ω₂ : ℕ → S, (∀ j ≤ k, ω₁ j = ω₂ j) →
      (greedyExit y ε M r ω₁ ≤ k ↔ greedyExit y ε M r ω₂ ≤ k) ∧
      (greedyExit y ε M r ω₁ ≤ k → greedyExit y ε M r ω₁ = greedyExit y ε M r ω₂) := by
  induction r with
  | zero =>
    intro k ω₁ ω₂ _
    simp [greedyExit]
  | succ r ih =>
    intro k ω₁ ω₂ hagree
    have hkey : ∀ a b : ℕ → S, (∀ j ≤ k, a j = b j) →
        greedyExit y ε M (r + 1) a ≤ k →
        greedyExit y ε M (r + 1) a = greedyExit y ε M (r + 1) b := by
      intro a b hab hle
      by_cases hkM : M + 1 ≤ k
      · have h1 : greedyExit y ε M r a ≤ k := (greedyExit_le y ε M r a).trans hkM
        have heq := (ih k a b hab).2 h1
        have hM1 : M + 1 ≤ greedyExit y ε M r a ↔ M + 1 ≤ greedyExit y ε M r b := by rw [heq]
        simp only [greedyExit]
        by_cases htop : M + 1 ≤ greedyExit y ε M r a
        · rw [ite_eq_left htop, ite_eq_left (hM1.mp htop)]
        · rw [ite_eq_right htop, ite_eq_right (mt hM1.mpr htop), ← heq]
          classical
          unfold nextExitStep
          have hfilt : ((Finset.Ioc (greedyExit y ε M r a) M).filter fun l =>
              ε < |y (a l) - y (a (greedyExit y ε M r a))|) =
              ((Finset.Ioc (greedyExit y ε M r a) M).filter fun l =>
              ε < |y (b l) - y (b (greedyExit y ε M r a))|) := by
            refine Finset.filter_congr fun l hl => ?_
            rw [hab l ((Finset.mem_Ioc.mp hl).2.trans (by omega)),
              hab (greedyExit y ε M r a) (by omega)]
          simp only [hfilt]
      · have hltM : greedyExit y ε M (r + 1) a ≤ M := by omega
        have hrle : greedyExit y ε M r a ≤ k := (greedyExit_mono_step y ε M r a).trans hle
        have heq := (ih k a b hab).2 hrle
        have hrM : ¬ (M + 1 ≤ greedyExit y ε M r a) := by omega
        have hrMb : ¬ (M + 1 ≤ greedyExit y ε M r b) := by rw [← heq]; exact hrM
        simp only [greedyExit, hrM, hrMb, ↓reduceIte] at hle hltM ⊢
        rw [← heq]
        classical
        set s := greedyExit y ε M r a
        set Fa := (Finset.Ioc s M).filter fun l => ε < |y (a l) - y (a s)|
        set Fb := (Finset.Ioc s M).filter fun l => ε < |y (b l) - y (b s)|
        have hnea : Fa.Nonempty := by
          unfold nextExitStep at hltM
          split_ifs at hltM with h
          · exact h
          · omega
        have hmin_eq : nextExitStep y ε M s a = Fa.min' hnea := by
          unfold nextExitStep; exact dite_eq_left hnea
        have hmin_le : Fa.min' hnea ≤ k := by rwa [← hmin_eq]
        have hmem_a := Finset.min'_mem Fa hnea
        have hmem_b : Fa.min' hnea ∈ Fb := by
          refine mem_filter.mpr ⟨(mem_filter.mp hmem_a).1, ?_⟩
          rw [← hab (Fa.min' hnea) hmin_le, ← hab s (by omega)]
          exact (mem_filter.mp hmem_a).2
        have hneb : Fb.Nonempty := ⟨Fa.min' hnea, hmem_b⟩
        have hmin_eq_b : nextExitStep y ε M s b = Fb.min' hneb := by
          unfold nextExitStep; exact dite_eq_left hneb
        rw [hmin_eq, hmin_eq_b]
        refine le_antisymm ?_ (Finset.min'_le Fb _ hmem_b)
        have hle_b : Fb.min' hneb ≤ k := (Finset.min'_le Fb _ hmem_b).trans hmin_le
        have hmb := Finset.min'_mem Fb hneb
        have hma : Fb.min' hneb ∈ Fa := by
          refine mem_filter.mpr ⟨(mem_filter.mp hmb).1, ?_⟩
          rw [hab (Fb.min' hneb) hle_b, hab s (by omega)]
          exact (mem_filter.mp hmb).2
        exact Finset.min'_le Fa _ hma
    refine ⟨⟨fun h1 => by rw [← hkey ω₁ ω₂ hagree h1]; exact h1,
      fun h2 => by rw [← hkey ω₂ ω₁ (fun j hj => (hagree j hj).symm) h2]; exact h2⟩,
      hkey ω₁ ω₂ hagree⟩

set_option linter.unusedFintypeInType false in
theorem isDiscreteStoppingTime_greedyExit [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (y : S → ℝ) (ε : ℝ) (M r : ℕ) :
    IsDiscreteStoppingTime (greedyExit y ε M r) :=
  IsDiscreteStoppingTime.of_depends_le fun k ω₁ ω₂ h => (greedyExit_depends_le y ε M r k ω₁ ω₂ h).1

theorem isDiscreteStoppingTime_min [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {σ ρ : (ℕ → S) → ℕ}
    (hσ : IsDiscreteStoppingTime σ) (hρ : IsDiscreteStoppingTime ρ) :
    IsDiscreteStoppingTime (fun ω => min (σ ω) (ρ ω)) := by
  intro k
  have hset : {ω | min (σ ω) (ρ ω) ≤ k} = {ω | σ ω ≤ k} ∪ {ω | ρ ω ≤ k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
  rw [hset]
  exact (hσ k).union (hρ k)

theorem isDiscreteStoppingTime_const [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (m : ℕ) :
    IsDiscreteStoppingTime (fun _ : ℕ → S => m) := by
  intro k
  by_cases h : m ≤ k
  · simp [h]
  · simp [h]

theorem isDiscreteStoppingTime_add_const [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {τ : (ℕ → S) → ℕ} (hτ : IsDiscreteStoppingTime τ) (h : ℕ) :
    IsDiscreteStoppingTime (fun ω => τ ω + h) := by
  intro k
  by_cases hk : h ≤ k
  · have hset : {ω | τ ω + h ≤ k} = {ω | τ ω ≤ k - h} := by
      ext ω; simp only [Set.mem_ofPred_eq]; omega
    rw [hset]
    exact (Filtration.piLE (X := fun _ : ℕ => S)).mono (Nat.sub_le k h) _ (hτ (k - h))
  · have hset : {ω | τ ω + h ≤ k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [hset]
    exact @MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ => S) k)

set_option linter.unusedFintypeInType false in
theorem isDiscreteStoppingTime_nextExit_const [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (y : S → ℝ) (ε : ℝ) (M k0 : ℕ) :
    IsDiscreteStoppingTime (fun ω => min (nextExitStep y ε M k0 ω) M) := by
  refine IsDiscreteStoppingTime.of_depends_le fun k ω₁ ω₂ hagree => ?_
  by_cases hkM : M ≤ k
  · simp only [min_le_iff, hkM, or_true]
  · have hstep : ∀ a b : ℕ → S, (∀ j ≤ k, a j = b j) →
        min (nextExitStep y ε M k0 a) M ≤ k →
        min (nextExitStep y ε M k0 b) M ≤ k := by
      intro a b hab ha
      have h1 : nextExitStep y ε M k0 a ≤ k := by omega
      have h2 : nextExitStep y ε M k0 a ≤ M := by omega
      have hgt := nextExitStep_gt_eps h2
      have hgt_k0 : k0 < nextExitStep y ε M k0 a := by
        classical
        unfold nextExitStep at h2 ⊢
        split_ifs at h2 ⊢ with hne
        · exact (Finset.mem_Ioc.mp (mem_filter.mp (Finset.min'_mem _ hne)).1).1
        · omega
      have hmem : nextExitStep y ε M k0 a ∈
          (Finset.Ioc k0 M).filter fun l => ε < |y (b l) - y (b k0)| := by
        refine mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt_k0, h2⟩, ?_⟩
        rw [← hab _ h1, ← hab _ (hgt_k0.le.trans h1)]
        exact hgt
      have hne : ((Finset.Ioc k0 M).filter fun l => ε < |y (b l) - y (b k0)|).Nonempty := ⟨_, hmem⟩
      have hle : nextExitStep y ε M k0 b ≤ nextExitStep y ε M k0 a := by
        classical
        unfold nextExitStep
        rw [dite_eq_left hne]
        exact Finset.min'_le _ _ hmem
      omega
    exact ⟨hstep ω₁ ω₂ hagree, hstep ω₂ ω₁ (fun j hj => (hagree j hj).symm)⟩

end GreedyExits

section MeshConstruction

/-- Source: ethier_kurtz1986, ch. 3, sec. 5. -/
theorem integerGridPath_separatedMeshOscillation_deterministic {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ > 0, ∀ w : ℕ → ℝ, separatedMeshOscillationBound (integerGridPath c hT w) δ ε := by
  let K : ℕ := ⌊T / c⌋₊
  have hKc_le : (K : ℝ) * c ≤ T := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hT.le hc.le))
  have hT_lt : T < ((K : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (T / c))
  by_cases hK0 : K = 0
  · let a0 : Fin 2 → Set.Icc (0 : ℝ) T :=
      fun i => if i = 0 then ⟨0, le_rfl, hT.le⟩ else ⟨T, hT.le, le_rfl⟩
    have ha0_mono : StrictMono a0 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · change (0 : ℝ) < T; exact hT
      · exact (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hij).elim
      · exact (lt_irrefl _ hij).elim
    have ha0_sep : ∀ i j : Fin 2, i < j → (a0 i : ℝ) + T ≤ (a0 j : ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · change (0 : ℝ) + T ≤ T; linarith
      · exact (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hij).elim
      · exact (lt_irrefl _ hij).elim
    refine ⟨T, hT, fun w => ⟨0, ⟨a0, ha0_mono, by simp [a0], by simp [a0]⟩, ha0_sep, ?_⟩⟩
    intro t j hjt hjnext
    rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT]
    fin_cases j
    · have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
      have htT : (t : ℝ) < T := by
        have hltR : (t : ℝ) < (a0 (1 : Fin 2) : ℝ) := hjnext (1 : Fin 2) h01
        simpa [a0] using hltR
      have ht_lt : (t : ℝ) / c < 1 := by
        rw [div_lt_one hc]
        have hK0' : (K : ℝ) = 0 := by simp [hK0]
        rw [hK0', zero_add, one_mul] at hT_lt
        linarith
      have hfl : ⌊(t : ℝ) / c⌋₊ = 0 := Nat.floor_eq_zero.mpr ht_lt
      simp [a0, hfl, hε]
    · have h1 : (a0 (1 : Fin 2) : ℝ) = T := by simp [a0]
      have hjtR : (a0 (1 : Fin 2) : ℝ) ≤ (t : ℝ) := hjt
      have htT : (t : ℝ) = T := le_antisymm t.2.2 (by linarith [h1, hjtR])
      have hfl : (t : ℝ) / c = (a0 (1 : Fin 2) : ℝ) / c := by rw [htT, h1]
      change dist (w ⌊(t : ℝ) / c⌋₊) (w ⌊(a0 (1 : Fin 2) : ℝ) / c⌋₊) ≤ ε
      rw [hfl, dist_self]
      exact hε
  · by_cases hEq : (K : ℝ) * c = T
    · refine ⟨c, hc, fun w => ?_⟩
      let aFun : Fin ((K - 1) + 2) → Set.Icc (0 : ℝ) T := fun i =>
        ⟨(i.val : ℝ) * c, mul_nonneg (Nat.cast_nonneg _) hc.le, by
          have hi : i.val ≤ K := by omega
          calc (i.val : ℝ) * c ≤ (K : ℝ) * c :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc.le
            _ = T := hEq⟩
      have hsep : ∀ i j : Fin ((K - 1) + 2), i < j → (aFun i : ℝ) + c ≤ (aFun j : ℝ) := by
        intro i j hij
        change (i.val : ℝ) * c + c ≤ (j.val : ℝ) * c
        have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
        nlinarith
      let a : StrictTimeMesh (K - 1) T :=
        ⟨aFun, fun i j hij => by
            change (aFun i : ℝ) < (aFun j : ℝ)
            exact lt_of_lt_of_le (lt_add_of_pos_right _ hc) (hsep i j hij),
          by simp [aFun], by
            change ((K - 1 + 1 : ℕ) : ℝ) * c = T
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0)]
            exact hEq⟩
      refine ⟨K - 1, a, hsep, fun t j hjt hjnext => ?_⟩
      rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT]
      have hjtR : (a.val j : ℝ) ≤ (t : ℝ) := hjt
      have hfl_j : ⌊(a.val j : ℝ) / c⌋₊ = j.val := by
        change ⌊((j.val : ℝ) * c) / c⌋₊ = j.val
        rw [mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast]
      have hfl_t : ⌊(t : ℝ) / c⌋₊ = j.val := by
        by_cases hjlast : j.val = K
        · have htT : (t : ℝ) = T := le_antisymm t.2.2 (by
            have haT : (a.val j : ℝ) = T := by
              change (j.val : ℝ) * c = T; rw [hjlast]; exact hEq
            linarith [hjtR, haT])
          rw [htT, ← hEq, mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast, hjlast]
        · have hjlt : j.val + 1 < (K - 1) + 2 := by omega
          have ht_lt : (t : ℝ) < (a.val ⟨j.val + 1, hjlt⟩ : ℝ) :=
            hjnext ⟨j.val + 1, hjlt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          have hlo : (j.val : ℝ) ≤ (t : ℝ) / c := (le_div_iff₀ hc).mpr hjtR
          have hhi : (t : ℝ) / c < (j.val : ℝ) + 1 := by
            rw [div_lt_iff₀ hc]
            simpa only [a, aFun, Nat.cast_add, Nat.cast_one] using ht_lt
          exact (Nat.floor_eq_iff (div_nonneg t.2.1 hc.le)).mpr ⟨hlo, hhi⟩
      rw [hfl_t, hfl_j, dist_self]
      exact hε
    · have hlt : (K : ℝ) * c < T := lt_of_le_of_ne hKc_le hEq
      let δ : ℝ := min c (T - (K : ℝ) * c)
      have hδ : 0 < δ := lt_min hc (sub_pos.mpr hlt)
      refine ⟨δ, hδ, fun w => ?_⟩
      let aFun : Fin (K + 2) → Set.Icc (0 : ℝ) T := fun i =>
        if hi : i.val ≤ K then
          ⟨(i.val : ℝ) * c, mul_nonneg (Nat.cast_nonneg _) hc.le,
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc.le).trans hKc_le⟩
        else ⟨T, hT.le, le_rfl⟩
      have hsep : ∀ i j : Fin (K + 2), i < j → (aFun i : ℝ) + δ ≤ (aFun j : ℝ) := by
        intro i j hij
        by_cases hj : j.val ≤ K
        · have hi : i.val ≤ K := (Nat.lt_of_lt_of_le hij hj).le
          change (aFun i : ℝ) + δ ≤ (aFun j : ℝ)
          simp only [aFun, hi, hj, ↓reduceDIte]
          have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
          have hδc : δ ≤ c := min_le_left _ _
          nlinarith
        · have hi : i.val ≤ K := by omega
          change (aFun i : ℝ) + δ ≤ (aFun j : ℝ)
          simp only [aFun, hi, hj, ↓reduceDIte]
          have hδt : δ ≤ T - (K : ℝ) * c := min_le_right _ _
          have hiK : (i.val : ℝ) * c ≤ (K : ℝ) * c :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc.le
          linarith
      let a : StrictTimeMesh K T :=
        ⟨aFun, fun i j hij => by
            change (aFun i : ℝ) < (aFun j : ℝ)
            exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hsep i j hij),
          by simp [aFun], by simp [aFun]⟩
      refine ⟨K, a, hsep, fun t j hjt hjnext => ?_⟩
      rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT]
      have hjtR : (a.val j : ℝ) ≤ (t : ℝ) := hjt
      by_cases hjK : j.val < K
      · have hjle : j.val ≤ K := hjK.le
        have hj1le : j.val + 1 ≤ K := hjK
        have ht_lt : (t : ℝ) < ((j.val + 1 : ℕ) : ℝ) * c := by
          have hltR : (t : ℝ) < (a.val ⟨j.val + 1, by omega⟩ : ℝ) :=
            hjnext ⟨j.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          simpa only [a, aFun, hj1le, ↓reduceDIte] using hltR
        have hlo : (j.val : ℝ) ≤ (t : ℝ) / c := by
          rw [le_div_iff₀ hc]
          simpa only [a, aFun, hjle, ↓reduceDIte] using hjtR
        have hhi : (t : ℝ) / c < (j.val : ℝ) + 1 := by
          rw [div_lt_iff₀ hc]
          simpa only [Nat.cast_add, Nat.cast_one] using ht_lt
        have hfl_t : ⌊(t : ℝ) / c⌋₊ = j.val :=
          (Nat.floor_eq_iff (div_nonneg t.2.1 hc.le)).mpr ⟨hlo, hhi⟩
        have hfl_j : ⌊(a.val j : ℝ) / c⌋₊ = j.val := by
          simp only [a, aFun, hjle, ↓reduceDIte, mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast]
        rw [hfl_t, hfl_j, dist_self]
        exact hε
      · by_cases hjEq : j.val = K
        · have hlo : (K : ℝ) ≤ (t : ℝ) / c := by
            rw [le_div_iff₀ hc]
            simpa only [a, aFun, hjEq, le_rfl, ↓reduceDIte] using hjtR
          have hhi : (t : ℝ) / c < (K : ℝ) + 1 :=
            (div_lt_iff₀ hc).mpr (t.2.2.trans_lt hT_lt)
          have hfl_t : ⌊(t : ℝ) / c⌋₊ = K :=
            (Nat.floor_eq_iff (div_nonneg t.2.1 hc.le)).mpr ⟨hlo, hhi⟩
          have hfl_j : ⌊(a.val j : ℝ) / c⌋₊ = K := by
            simp only [a, aFun, hjEq, le_rfl, ↓reduceDIte, mul_div_cancel_right₀ _ hc.ne',
              Nat.floor_natCast]
          rw [hfl_t, hfl_j, dist_self]
          exact hε
        · have htT : (t : ℝ) = T := le_antisymm t.2.2 (by
            simpa only [a, aFun, show ¬ (j.val ≤ K) by omega, ↓reduceDIte] using hjtR)
          have haT : (a.val j : ℝ) = T := by
            simp only [a, aFun, show ¬ (j.val ≤ K) by omega, ↓reduceDIte]
          rw [htT, haT, dist_self]
          exact hε

/-- Source: billingsley1999, ch. 3, sec. 16, Thm 16.8. -/
theorem integerGridPath_separatedMeshOscillation_of_greedy {S : Type*} (y : S → ℝ)
    {c T ε δ : ℝ} (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (R : ℕ) (hR : 1 ≤ R) (ω : ℕ → S)
    (hcount : greedyExit y (ε / 2) ⌊(T - δ) / c⌋₊ R ω = ⌊(T - δ) / c⌋₊ + 1)
    (hgap : ∀ r < R, greedyExit y (ε / 2) ⌊(T - δ) / c⌋₊ (r + 1) ω ≤ ⌊(T - δ) / c⌋₊ →
      ⌈δ / c⌉₊ ≤ greedyExit y (ε / 2) ⌊(T - δ) / c⌋₊ (r + 1) ω -
        greedyExit y (ε / 2) ⌊(T - δ) / c⌋₊ r ω)
    (htail : ∀ l, ⌊(T - δ) / c⌋₊ ≤ l → l ≤ ⌊T / c⌋₊ →
      |y (ω l) - y (ω ⌊(T - δ) / c⌋₊)| ≤ ε / 2) :
    separatedMeshOscillationBound (integerGridPath c hT (fun k => y (ω k))) δ ε := by
  set Mcut : ℕ := ⌊(T - δ) / c⌋₊
  set M : ℕ := ⌊T / c⌋₊
  set τ : ℕ → ℕ := fun r => greedyExit y (ε / 2) Mcut r ω
  have hMcut_le : (Mcut : ℝ) * c ≤ T - δ :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hδT.le) hc.le))
  have hgoodSet : ((range R).filter fun r => τ r ≤ Mcut).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [τ, greedyExit]⟩⟩
  set m : ℕ := ((range R).filter fun r => τ r ≤ Mcut).max' hgoodSet
  have hm_mem := Finset.max'_mem _ hgoodSet
  have hm_lt : m < R := mem_range.mp (mem_filter.mp hm_mem).1
  have hm_le : τ m ≤ Mcut := (mem_filter.mp hm_mem).2
  have hm_succ : τ (m + 1) = Mcut + 1 := by
    by_cases hm1 : m + 1 < R
    · by_contra hne
      have hle : τ (m + 1) ≤ Mcut := by
        have hbd : τ (m + 1) ≤ Mcut + 1 := greedyExit_le y (ε / 2) Mcut (m + 1) ω
        omega
      have hmem1 : m + 1 ∈ (range R).filter fun r => τ r ≤ Mcut :=
        mem_filter.mpr ⟨mem_range.mpr hm1, hle⟩
      have hmax : m + 1 ≤ m := Finset.le_max' _ (m + 1) hmem1
      omega
    · have : m + 1 = R := by omega
      rw [this]
      exact hcount
  have hτ_le_m : ∀ i : ℕ, i ≤ m → τ i ≤ Mcut := by
    intro i hi
    have hmono : ∀ a b, a ≤ b → τ a ≤ τ b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b _ ih => exact ih.trans (greedyExit_mono_step y (ε / 2) Mcut b ω)
    exact (hmono i m hi).trans hm_le
  let aFun : Fin (m + 2) → Set.Icc (0 : ℝ) T := fun i =>
    if hi : i.val ≤ m then
      ⟨(τ i.val : ℝ) * c, mul_nonneg (Nat.cast_nonneg _) hc.le, by
        have := hτ_le_m i.val hi
        have h1 : (τ i.val : ℝ) * c ≤ (Mcut : ℝ) * c :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast this) hc.le
        linarith⟩
    else ⟨T, hT.le, le_rfl⟩
  have hstep_sep : ∀ i : Fin (m + 1), (aFun i.castSucc : ℝ) + δ ≤ (aFun i.succ : ℝ) := by
    intro i
    by_cases him : i.val < m
    · have hi0 : i.val ≤ m := him.le
      have hi1 : i.val + 1 ≤ m := him
      change (aFun i.castSucc : ℝ) + δ ≤ (aFun i.succ : ℝ)
      simp only [aFun, Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
      have hτlt : τ i.val ≤ τ (i.val + 1) := greedyExit_mono_step y (ε / 2) Mcut i.val ω
      have hg := hgap i.val (by omega) (hτ_le_m (i.val + 1) hi1)
      have hceil : δ ≤ (⌈δ / c⌉₊ : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil (δ / c))
      have hdiff : ((⌈δ / c⌉₊ : ℕ) : ℝ) ≤ (τ (i.val + 1) : ℝ) - (τ i.val : ℝ) := by
        rw [← Nat.cast_sub hτlt]
        exact_mod_cast hg
      nlinarith
    · have himEq : i.val = m := by omega
      change (aFun i.castSucc : ℝ) + δ ≤ (aFun i.succ : ℝ)
      simp only [aFun, Fin.val_castSucc, Fin.val_succ, himEq, le_rfl,
        show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte]
      have h1 : (τ m : ℝ) * c ≤ (Mcut : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hc.le
      linarith
  have hsep : ∀ i j : Fin (m + 2), i < j → (aFun i : ℝ) + δ ≤ (aFun j : ℝ) := by
    intro i j hij
    have hstep_mono : ∀ k₁ k₂ : Fin (m + 2), k₁ ≤ k₂ → (aFun k₁ : ℝ) ≤ (aFun k₂ : ℝ) := by
      intro k₁ k₂ hk
      induction h : k₂.val - k₁.val generalizing k₂ with
      | zero =>
        have : k₁ = k₂ := Fin.ext (by omega)
        subst this; exact le_rfl
      | succ d ih =>
        let kprev : Fin (m + 1) := ⟨k₂.val - 1, by omega⟩
        have hk2 : kprev.succ = k₂ :=
          Fin.ext (by simp only [Fin.val_succ, kprev]; omega)
        have h1 : (aFun k₁ : ℝ) ≤ (aFun kprev.castSucc : ℝ) :=
          ih kprev.castSucc
            (Fin.le_iff_val_le_val.mpr
              (by dsimp only [kprev]; simp only [Fin.val_castSucc]; omega))
            (by dsimp only [kprev]; simp only [Fin.val_castSucc]; omega)
        have h2 := hstep_sep kprev
        rw [hk2] at h2
        linarith
    let inext : Fin (m + 1) := ⟨i.val, by omega⟩
    have h1 := hstep_sep inext
    have h2 := hstep_mono inext.succ j (by
      change inext.val + 1 ≤ j.val
      dsimp only [inext]
      exact hij)
    have h3 : inext.castSucc = i := Fin.ext rfl
    rw [h3] at h1
    linarith
  let a : StrictTimeMesh m T :=
    ⟨aFun, fun i j hij => by
        change (aFun i : ℝ) < (aFun j : ℝ)
        exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hsep i j hij),
      by simp [aFun, τ, greedyExit], by simp [aFun]⟩
  refine ⟨m, a, hsep, fun t j hjt hjnext => ?_⟩
  rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT, Real.dist_eq]
  have htl_M : ⌊(t : ℝ) / c⌋₊ ≤ M := Nat.floor_mono (div_le_div_of_nonneg_right t.2.2 hc.le)
  have hjtR : (a.val j : ℝ) ≤ (t : ℝ) := hjt
  by_cases hjlast : j.val = m + 1
  · have htT : (t : ℝ) = T := le_antisymm t.2.2 (by
      simpa only [a, aFun, hjlast, show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte] using hjtR)
    have haT : (a.val j : ℝ) = T := by
      simp only [a, aFun, hjlast, show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte]
    rw [htT, haT, sub_self, abs_zero]
    exact hε.le
  · have hjm : j.val ≤ m := by omega
    have hfl_j : ⌊(a.val j : ℝ) / c⌋₊ = τ j.val := by
      simp only [a, aFun, hjm, ↓reduceDIte, mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast]
    have hlo : τ j.val ≤ ⌊(t : ℝ) / c⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀ hc).mpr ?_)
      simpa only [a, aFun, hjm, ↓reduceDIte] using hjtR
    rw [hfl_j]
    by_cases hjlt : j.val < m
    · have hj1m : j.val + 1 ≤ m := hjlt
      have ht_lt : (t : ℝ) < (τ (j.val + 1) : ℝ) * c := by
        have hlt_sub : (t : ℝ) < (a.val ⟨j.val + 1, by omega⟩ : ℝ) :=
          hjnext ⟨j.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        simpa only [a, aFun, hj1m, ↓reduceDIte] using hlt_sub
      have hhi : ⌊(t : ℝ) / c⌋₊ < τ (j.val + 1) :=
        (Nat.floor_lt (div_nonneg t.2.1 hc.le)).mpr ((div_lt_iff₀ hc).mpr ht_lt)
      have hleMcut : ⌊(t : ℝ) / c⌋₊ ≤ Mcut := by
        have := hτ_le_m (j.val + 1) hj1m
        omega
      exact (greedyExit_abs_le_between (by positivity) hlo hhi hleMcut).trans (by linarith)
    · have hjEq : j.val = m := by omega
      rw [hjEq] at hlo ⊢
      by_cases hcut : ⌊(t : ℝ) / c⌋₊ ≤ Mcut
      · have hhi : ⌊(t : ℝ) / c⌋₊ < τ (m + 1) := by rw [hm_succ]; omega
        exact (greedyExit_abs_le_between (by positivity) hlo hhi hcut).trans (by linarith)
      · have hMcut_lt : Mcut < τ (m + 1) := by rw [hm_succ]; omega
        have h1 : |y (ω ⌊(t : ℝ) / c⌋₊) - y (ω Mcut)| ≤ ε / 2 := htail _ (by omega) htl_M
        have h2 : |y (ω Mcut) - y (ω (τ m))| ≤ ε / 2 :=
          greedyExit_abs_le_between (by positivity) hm_le hMcut_lt le_rfl
        calc |y (ω ⌊(t : ℝ) / c⌋₊) - y (ω (τ m))|
            = |(y (ω ⌊(t : ℝ) / c⌋₊) - y (ω Mcut)) + (y (ω Mcut) - y (ω (τ m)))| := by ring_nf
          _ ≤ |y (ω ⌊(t : ℝ) / c⌋₊) - y (ω Mcut)| + |y (ω Mcut) - y (ω (τ m))| := abs_add_le _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
          _ = ε := by ring

end MeshConstruction

section AldousTightness

/-- Borel outer-measure bridge for any predicate `Q` on compact restrictions `D T ℝ` of a finite
grid-observed Markov chain. -/
theorem observedGridBorelLaw_restrict_compl_le {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : FinChain S) (x : S) (y : S → ℝ) {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (Q : D T ℝ → Prop) :
    C.observedGridBorelLaw hc x y {p : HalfLineCadlag ℝ | Q (p.restrict T)}ᶜ ≤
      C.pathLaw x {ω | ¬ Q (integerGridPath c hT (fun k => y (ω k)))} := by
  classical
  let _ : MeasurableSpace (HalfLineCadlag ℝ) := @borel _ (averagedHalfLineTopology ℝ)
  set M : ℕ := ⌊T / c⌋₊
  let pad : (Fin (M + 1) → S) → ℕ → ℝ :=
    fun v k => y (v (if h : k ≤ M then ⟨k, by omega⟩ else ⟨M, by omega⟩))
  let GoodFin : Finset (Fin (M + 1) → S) :=
    Finset.univ.filter fun v => Q (integerGridPath c hT (pad v))
  let B : (Fin (M + 1) → S) → Set (HalfLineCadlag ℝ) := fun v =>
    {p : HalfLineCadlag ℝ | p.eval ⟨T, hT.le⟩ = pad v M} ∩
      ⋂ q : ℚ, if (HalfLineCadlag.rationalTime q : ℝ) ≤ T then
        {p : HalfLineCadlag ℝ |
          p.eval (HalfLineCadlag.rationalTime q) = pad v ⌊(HalfLineCadlag.rationalTime q : ℝ) / c⌋₊}
      else Set.univ
  have hB_meas (v : Fin (M + 1) → S) : MeasurableSet (B v) := by
    refine ((measurable_eval_from_averagedHalfLineBorel ⟨T, hT.le⟩)
      (measurableSet_singleton (pad v M))).inter ?_
    refine MeasurableSet.iInter fun q => ?_
    split_ifs
    · exact (measurable_eval_from_averagedHalfLineBorel (HalfLineCadlag.rationalTime q))
        (measurableSet_singleton _)
    · exact MeasurableSet.univ
  have hB_eq (v : Fin (M + 1) → S) (p : HalfLineCadlag ℝ) (hp : p ∈ B v) :
      p.restrict T = integerGridPath c hT (pad v) := by
    ext t
    rw [HalfLineCadlag.restrict_apply, integerGridPath_apply hc hT]
    rcases eq_or_lt_of_le t.2.2 with htT | htT
    · have ht_eq : (⟨t.1, t.2.1⟩ : ℝ≥0) = ⟨T, hT.le⟩ := Subtype.ext htT
      have hfl : ⌊(t : ℝ) / c⌋₊ = M := by rw [htT]
      rw [ht_eq, hfl]
      exact hp.1
    · obtain ⟨q, hq⟩ := rationals_tendsto_from_right (⟨t.1, t.2.1⟩ : ℝ≥0)
      have hlim_p : Tendsto (fun n => p.val (HalfLineCadlag.rationalTime (q n))) atTop
          (𝓝 (p.val ⟨t.1, t.2.1⟩)) := (p.property.isRightContinuous ⟨t.1, t.2.1⟩).tendsto.comp hq
      have hlim_g : Tendsto (fun n => pad v ⌊(HalfLineCadlag.rationalTime (q n) : ℝ) / c⌋₊) atTop
          (𝓝 (pad v ⌊(t : ℝ) / c⌋₊)) := by
        have hrc := (grid_isCadlag hc (pad v)).isRightContinuous ⟨t.1, t.2.1⟩
        exact hrc.tendsto.comp hq
      have hlt_ev : ∀ᶠ n in atTop, (HalfLineCadlag.rationalTime (q n) : ℝ) < T := by
        have hq0 := hq.mono_right nhdsWithin_le_nhds
        exact (continuous_subtype_val.continuousAt.tendsto.comp hq0).eventually (gt_mem_nhds htT)
      have heq_ev : ∀ᶠ n in atTop,
          p.val (HalfLineCadlag.rationalTime (q n)) =
            pad v ⌊(HalfLineCadlag.rationalTime (q n) : ℝ) / c⌋₊ := by
        filter_upwards [hlt_ev] with n hn
        have hq_mem := Set.mem_iInter.mp hp.2 (q n)
        rw [ite_eq_left hn.le] at hq_mem
        exact hq_mem
      exact tendsto_nhds_unique hlim_p (hlim_g.congr' (heq_ev.mono fun _ h => h.symm))
  let U : Set (HalfLineCadlag ℝ) := ⋃ v ∈ GoodFin, B v
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion (Finset.countable_toSet GoodFin) fun v _ => hB_meas v
  have hU_sub : U ⊆ {p : HalfLineCadlag ℝ | Q (p.restrict T)} := by
    intro p hp
    obtain ⟨v, hv, hpB⟩ := Set.mem_iUnion₂.mp hp
    rw [Set.mem_ofPred_eq, hB_eq v p hpB]
    exact (mem_filter.mp hv).2
  let g : (ℕ → S) → HalfLineCadlag ℝ := fun ω => HalfLineCadlag.grid hc (fun k => y (ω k))
  have hg : Measurable g := FinChain.measurable_observed_grid_borel hc y
  have hpre_sub : g ⁻¹' Uᶜ ⊆ {ω | ¬ Q (integerGridPath c hT (fun k => y (ω k)))} := by
    intro ω hω hQ
    apply hω
    let v : Fin (M + 1) → S := fun i => ω i.val
    have hpath_eq : integerGridPath c hT (pad v) = integerGridPath c hT (fun k => y (ω k)) := by
      ext t
      rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT]
      have htM : ⌊(t : ℝ) / c⌋₊ ≤ M := Nat.floor_mono (div_le_div_of_nonneg_right t.2.2 hc.le)
      simp only [pad, v, htM, ↓reduceDIte]
    have hv_good : v ∈ GoodFin := mem_filter.mpr ⟨Finset.mem_univ v, hpath_eq.symm ▸ hQ⟩
    have hg_mem : g ω ∈ B v := by
      refine ⟨?_, Set.mem_iInter.mpr fun q => ?_⟩
      · change y (ω ⌊T / c⌋₊) = pad v M
        simp only [pad, v, le_rfl, ↓reduceDIte]
        rfl
      · split_ifs with hqT
        · have hqM : ⌊(HalfLineCadlag.rationalTime q : ℝ) / c⌋₊ ≤ M :=
            Nat.floor_mono (div_le_div_of_nonneg_right hqT hc.le)
          change y (ω ⌊(HalfLineCadlag.rationalTime q : ℝ) / c⌋₊) =
            pad v ⌊(HalfLineCadlag.rationalTime q : ℝ) / c⌋₊
          simp only [pad, v, hqM, ↓reduceDIte]
        · exact Set.mem_univ _
    exact Set.mem_iUnion₂.mpr ⟨v, hv_good, hg_mem⟩
  calc C.observedGridBorelLaw hc x y {p : HalfLineCadlag ℝ | Q (p.restrict T)}ᶜ
      ≤ C.observedGridBorelLaw hc x y Uᶜ := measure_mono (Set.compl_subset_compl.mpr hU_sub)
    _ = C.pathLaw x (g ⁻¹' Uᶜ) := Measure.map_apply hg hU_meas.compl
    _ ≤ C.pathLaw x {ω | ¬ Q (integerGridPath c hT (fun k => y (ω k)))} := measure_mono hpre_sub

/-- Source: billingsley1999, ch. 3, sec. 16, Thm 16.8; ethier_kurtz1986, ch. 3, sec. 8, Thm 8.6. -/
theorem finChain_separatedMeshOscillation_compl_le {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : FinChain S) (x : S) (y : S → ℝ) (hy01 : ∀ z, y z ∈ Set.Icc (0 : ℝ) 1)
    {B c T ε δ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε)
    (hδ : 0 < δ) (hδT : δ < T) (R : ℕ) (hR : 1 ≤ R)
    (h1 : ∀ z, |C.expect y z - y z| ≤ B * c)
    (h2 : ∀ z, |C.expect (fun w => y w ^ 2) z - y z ^ 2| ≤ B * c) :
    C.observedGridBorelLaw hc x y
      {p : HalfLineCadlag ℝ | separatedMeshOscillationBound (p.restrict T) δ ε}ᶜ ≤
        ENNReal.ofReal (12 * B * T / ((R : ℝ) * ε ^ 2) +
          12 * (R : ℝ) * B * (δ + c) / ε ^ 2 +
          12 * B * (δ + 2 * c) / ε ^ 2) := by
  classical
  let μ := C.pathLaw x
  set Mcut : ℕ := ⌊(T - δ) / c⌋₊
  set M : ℕ := ⌊T / c⌋₊
  set h : ℕ := ⌈δ / c⌉₊
  set τ : ℕ → (ℕ → S) → ℕ := fun r => greedyExit y (ε / 2) Mcut r
  have hMcut_le : (Mcut : ℝ) * c ≤ T - δ :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hδT.le) hc.le))
  have hMcut_M : Mcut ≤ M := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hc.le)
  have hpre := observedGridBorelLaw_restrict_compl_le C x y hc hT
    (fun p => separatedMeshOscillationBound p δ ε)
  let E1 : Set (ℕ → S) := {ω | τ R ω ≤ Mcut}
  let E2r : ℕ → Set (ℕ → S) := fun r =>
    {ω | τ (r + 1) ω ≤ Mcut ∧ τ (r + 1) ω - τ r ω < h}
  let E2 : Set (ℕ → S) := ⋃ r ∈ range R, E2r r
  let E3 : Set (ℕ → S) := {ω | ∃ l, Mcut ≤ l ∧ l ≤ M ∧ ε / 2 < |y (ω l) - y (ω Mcut)|}
  have hsub : {ω | ¬ separatedMeshOscillationBound (integerGridPath c hT (fun k => y (ω k))) δ ε}
      ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω hnot
    by_contra hmem
    simp only [Set.mem_union, not_or] at hmem
    have h1' : τ R ω = Mcut + 1 := by
      have hle : τ R ω ≤ Mcut + 1 := greedyExit_le y (ε / 2) Mcut R ω
      have hgt : ¬ (τ R ω ≤ Mcut) := hmem.1.1
      omega
    have h2' : ∀ r < R, τ (r + 1) ω ≤ Mcut → h ≤ τ (r + 1) ω - τ r ω := by
      intro r hr hle
      by_contra hlt
      exact hmem.1.2 (Set.mem_iUnion₂.mpr ⟨r, mem_range.mpr hr, hle, by omega⟩)
    have h3' : ∀ l, Mcut ≤ l → l ≤ M → |y (ω l) - y (ω Mcut)| ≤ ε / 2 := by
      intro l hl1 hl2
      by_contra hgt
      exact hmem.2 ⟨l, hl1, hl2, not_le.mp hgt⟩
    exact hnot (integerGridPath_separatedMeshOscillation_of_greedy y hc hT hε hδ hδT R hR ω
      h1' h2' h3')
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  -- Bound 1: `μ E1`
  have hE1 : μ E1 ≤ ENNReal.ofReal (12 * B * T / ((R : ℝ) * ε ^ 2)) := by
    let σr (r : ℕ) (ω : ℕ → S) : ℕ := min (τ r ω) Mcut
    have hσr_st (r : ℕ) : IsDiscreteStoppingTime (σr r) :=
      isDiscreteStoppingTime_min (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut r)
        (isDiscreteStoppingTime_const Mcut)
    have hσr_mono (r : ℕ) (ω : ℕ → S) : σr r ω ≤ σr (r + 1) ω :=
      min_le_min_right Mcut (greedyExit_mono_step y (ε / 2) Mcut r ω)
    have hσr_le (r : ℕ) (ω : ℕ → S) : σr r ω ≤ Mcut := min_le_right _ _
    let F : (ℕ → S) → ℝ := fun ω => ∑ r ∈ range R, (y (ω (σr (r + 1) ω)) - y (ω (σr r ω))) ^ 2
    have hmeas_yσ (r : ℕ) : Measurable (fun ω : ℕ → S => y (ω (σr r ω))) := by
      have hm : Measurable (σr r) := (hσr_st r).measurable
      have hfin : (fun ω : ℕ → S => y (ω (σr r ω))) =
          fun ω => ∑ j ∈ range (Mcut + 1), if σr r ω = j then y (ω j) else 0 := by
        funext ω
        rw [Finset.sum_eq_single (σr r ω)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hσr_le r ω))) hnot
      rw [hfin]
      exact Finset.measurable_sum _ fun j _ => Measurable.ite
        (hm (measurableSet_singleton j))
        ((Measurable.of_discrete (f := y)).comp (measurable_pi_apply j)) measurable_const
    have hint_r (r : ℕ) : Integrable (fun ω => (y (ω (σr (r + 1) ω)) - y (ω (σr r ω))) ^ 2) μ := by
      refine Integrable.of_bound
        (((hmeas_yσ (r + 1)).sub (hmeas_yσ r)).pow_const 2).aestronglyMeasurable
        1 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1' := hy01 (ω (σr (r + 1) ω))
      have h2' := hy01 (ω (σr r ω))
      nlinarith [h1'.1, h1'.2, h2'.1, h2'.2]
    have hF_int : Integrable F μ := integrable_finsetSum _ fun r _ => hint_r r
    have hF_nonneg : ∀ ω, 0 ≤ F ω := fun ω => Finset.sum_nonneg fun r _ => sq_nonneg _
    have hE1_meas : MeasurableSet E1 :=
      Filtration.piLE.le Mcut _ (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut R Mcut)
    have hF_on_E1 : ∀ ω ∈ E1, (R : ℝ) * (ε / 2) ^ 2 ≤ F ω := by
      intro ω hω
      have hle_all : ∀ r ∈ range R, τ (r + 1) ω ≤ Mcut := by
        intro r hr
        have hmono : ∀ a b, a ≤ b → τ a ω ≤ τ b ω := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => exact ih.trans (greedyExit_mono_step y (ε / 2) Mcut b ω)
        exact (hmono (r + 1) R (mem_range.mp hr)).trans hω
      calc (R : ℝ) * (ε / 2) ^ 2
          = ∑ _r ∈ range R, (ε / 2) ^ 2 := by simp
        _ ≤ ∑ r ∈ range R, (y (ω (σr (r + 1) ω)) - y (ω (σr r ω))) ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have h1' : τ (r + 1) ω ≤ Mcut := hle_all r hr
            have h0' : τ r ω ≤ Mcut := (greedyExit_mono_step y (ε / 2) Mcut r ω).trans h1'
            simp only [σr, min_eq_left h1', min_eq_left h0']
            have hgt : ε / 2 < |y (ω (τ (r + 1) ω)) - y (ω (τ r ω))| := greedyExit_jump_gt h1'
            have hsq := mul_self_le_mul_self (by positivity) hgt.le
            rwa [abs_mul_abs_self, ← sq, ← sq] at hsq
    have hF_exp : ∫ ω, F ω ∂μ ≤ 3 * B * T := by
      have hdiff_int (r : ℕ) : Integrable (fun ω => ((σr (r + 1) ω - σr r ω : ℕ) : ℝ)) μ := by
        refine Integrable.of_bound
          ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
            ((hσr_st (r + 1)).measurable.sub (hσr_st r).measurable)).aestronglyMeasurable
          (Mcut : ℝ) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have := hσr_le (r + 1) ω
        exact_mod_cast (show σr (r + 1) ω - σr r ω ≤ Mcut by omega)
      have hsum_diff : ∀ ω, (∑ r ∈ range R, ((σr (r + 1) ω - σr r ω : ℕ) : ℝ)) ≤ (Mcut : ℝ) := by
        intro ω
        have htel : ∑ r ∈ range R, ((σr (r + 1) ω : ℝ) - (σr r ω : ℝ)) =
            (σr R ω : ℝ) - (σr 0 ω : ℝ) := Finset.sum_range_sub (fun r => (σr r ω : ℝ)) R
        have hcongr : (∑ r ∈ range R, ((σr (r + 1) ω - σr r ω : ℕ) : ℝ)) =
            ∑ r ∈ range R, ((σr (r + 1) ω : ℝ) - (σr r ω : ℝ)) :=
          Finset.sum_congr rfl fun r _ => Nat.cast_sub (hσr_mono r ω)
        rw [hcongr, htel]
        have h0 : σr 0 ω = 0 := by simp [σr, τ, greedyExit]
        rw [h0, Nat.cast_zero, sub_zero]
        exact_mod_cast hσr_le R ω
      calc ∫ ω, F ω ∂μ
          = ∑ r ∈ range R, ∫ ω, (y (ω (σr (r + 1) ω)) - y (ω (σr r ω))) ^ 2 ∂μ :=
            integral_finsetSum _ fun r _ => hint_r r
        _ ≤ ∑ r ∈ range R, (3 * B * c * ∫ ω, ((σr (r + 1) ω - σr r ω : ℕ) : ℝ) ∂μ) :=
            Finset.sum_le_sum fun r _ =>
              finChain_stopping_sq_increment_le C x y hy01 Mcut hB hc.le h1 h2
                (hσr_st r) (hσr_st (r + 1)) (hσr_mono r) (hσr_le (r + 1))
        _ = 3 * B * c * ∫ ω, (∑ r ∈ range R, ((σr (r + 1) ω - σr r ω : ℕ) : ℝ)) ∂μ := by
            rw [← Finset.mul_sum, ← integral_finsetSum _ fun r _ => hdiff_int r]
        _ ≤ 3 * B * c * (Mcut : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle' := integral_mono (integrable_finsetSum _ fun r _ => hdiff_int r)
              (integrable_const (Mcut : ℝ)) hsum_diff
            simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle'
        _ ≤ 3 * B * T := by
            have : (Mcut : ℝ) * c ≤ T := by linarith
            nlinarith
    have hmarkov : ((R : ℝ) * (ε / 2) ^ 2) * μ.real E1 ≤ ∫ ω, F ω ∂μ := by
      have h1' : ∫ ω in E1, ((R : ℝ) * (ε / 2) ^ 2) ∂μ ≤ ∫ ω in E1, F ω ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ E1)) hF_int.integrableOn
          hE1_meas hF_on_E1
      have h2' : ∫ ω in E1, F ω ∂μ ≤ ∫ ω, F ω ∂μ :=
        setIntegral_le_integral hF_int (Eventually.of_forall hF_nonneg)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1'
      exact h1'.trans h2'
    have hRpos : (0 : ℝ) < (R : ℝ) * (ε / 2) ^ 2 := by
      have : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      positivity
    have hreal : μ.real E1 ≤ 12 * B * T / ((R : ℝ) * ε ^ 2) := by
      have hdiv := (le_div_iff₀' hRpos).mpr (hmarkov.trans hF_exp)
      refine hdiv.trans_eq ?_
      field_simp
      ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E1)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Bound 2: `μ (E2r r)`
  have hE2r (r : ℕ) : μ (E2r r) ≤ ENNReal.ofReal (12 * B * (δ + c) / ε ^ 2) := by
    let σ (ω : ℕ → S) : ℕ := min (τ r ω) Mcut
    let ρ (ω : ℕ → S) : ℕ := min (min (τ (r + 1) ω) (τ r ω + h)) Mcut
    have hσ_st : IsDiscreteStoppingTime σ :=
      isDiscreteStoppingTime_min (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut r)
        (isDiscreteStoppingTime_const Mcut)
    have hρ_st : IsDiscreteStoppingTime ρ :=
      isDiscreteStoppingTime_min
        (isDiscreteStoppingTime_min (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut (r + 1))
          (isDiscreteStoppingTime_add_const
            (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut r) h))
        (isDiscreteStoppingTime_const Mcut)
    have hσρ : ∀ ω, σ ω ≤ ρ ω := fun ω => by
      have hst : τ r ω ≤ τ (r + 1) ω := greedyExit_mono_step y (ε / 2) Mcut r ω
      dsimp only [σ, ρ]
      omega
    have hρM : ∀ ω, ρ ω ≤ Mcut := fun ω => min_le_right _ _
    have hdiff_le : ∀ ω, ((ρ ω - σ ω : ℕ) : ℝ) ≤ (h : ℝ) := fun ω => by
      exact_mod_cast (show ρ ω - σ ω ≤ h by dsimp only [σ, ρ]; omega)
    have hL2 := finChain_stopping_sq_increment_le C x y hy01 Mcut hB hc.le h1 h2
      hσ_st hρ_st hσρ hρM
    have hdiff_exp : ∫ ω, ((ρ ω - σ ω : ℕ) : ℝ) ∂μ ≤ (h : ℝ) := by
      have hint_d : Integrable (fun ω => ((ρ ω - σ ω : ℕ) : ℝ)) μ := by
        refine Integrable.of_bound
          ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
            (hρ_st.measurable.sub hσ_st.measurable)).aestronglyMeasurable
          (h : ℝ) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact hdiff_le ω)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono hint_d (integrable_const (h : ℝ)) hdiff_le
    have hhc : (h : ℝ) * c ≤ δ + c := by
      have hlt : (h : ℝ) < δ / c + 1 := Nat.ceil_lt_add_one (div_nonneg hδ.le hc.le)
      have := mul_lt_mul_of_pos_right hlt hc
      rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at this
      exact this.le
    have hL2' : ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ ≤ 3 * B * (δ + c) := by
      have hstep := hL2.trans (mul_le_mul_of_nonneg_left hdiff_exp (by positivity))
      nlinarith
    have hE2r_meas : MeasurableSet (E2r r) := by
      have hm1 : Measurable (τ (r + 1)) :=
        (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut (r + 1)).measurable
      have hm0 : Measurable (τ r) := (isDiscreteStoppingTime_greedyExit y (ε / 2) Mcut r).measurable
      have hset : E2r r = (τ (r + 1) ⁻¹' {k | k ≤ Mcut}) ∩
          ((fun ω => τ (r + 1) ω - τ r ω) ⁻¹' {k | k < h}) := by
        ext ω; rfl
      rw [hset]
      exact (hm1 MeasurableSet.of_discrete).inter ((hm1.sub hm0) MeasurableSet.of_discrete)
    have hmeas_sq : Measurable (fun ω : ℕ → S => (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2) := by
      have hfn (ζ : (ℕ → S) → ℕ) (hζ : IsDiscreteStoppingTime ζ) (hζM : ∀ ω, ζ ω ≤ Mcut) :
          Measurable (fun ω : ℕ → S => y (ω (ζ ω))) := by
        have hfin : (fun ω : ℕ → S => y (ω (ζ ω))) =
            fun ω => ∑ j ∈ range (Mcut + 1), if ζ ω = j then y (ω j) else 0 := by
          funext ω
          rw [Finset.sum_eq_single (ζ ω)]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hζM ω))) hnot
        rw [hfin]
        exact Finset.measurable_sum _ fun j _ => Measurable.ite
          (hζ.measurable (measurableSet_singleton j))
          ((Measurable.of_discrete (f := y)).comp (measurable_pi_apply j)) measurable_const
      exact ((hfn ρ hρ_st hρM).sub (hfn σ hσ_st (fun ω => min_le_right _ _))).pow_const 2
    have hint_sq : Integrable (fun ω => (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2) μ := by
      refine Integrable.of_bound hmeas_sq.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1' := hy01 (ω (ρ ω))
      have h2' := hy01 (ω (σ ω))
      nlinarith [h1'.1, h1'.2, h2'.1, h2'.2]
    have hmarkov : (ε / 2) ^ 2 * μ.real (E2r r) ≤ ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ := by
      have h1' : ∫ ω in E2r r, (ε / 2) ^ 2 ∂μ ≤
          ∫ ω in E2r r, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint_sq.integrableOn
          hE2r_meas fun ω hω => by
            have hle1 : τ (r + 1) ω ≤ Mcut := hω.1
            have hle0 : τ r ω ≤ Mcut := (greedyExit_mono_step y (ε / 2) Mcut r ω).trans hle1
            have hdiff_lt : τ (r + 1) ω - τ r ω < h := hω.2
            have hle_h : τ (r + 1) ω ≤ τ r ω + h := by omega
            have hσeq : σ ω = τ r ω := min_eq_left hle0
            have hρeq : ρ ω = τ (r + 1) ω := by
              dsimp only [ρ]
              rw [min_eq_left hle_h, min_eq_left hle1]
            rw [hσeq, hρeq]
            have hgt : ε / 2 < |y (ω (τ (r + 1) ω)) - y (ω (τ r ω))| := greedyExit_jump_gt hle1
            have hsq := mul_self_le_mul_self (by positivity) hgt.le
            rwa [abs_mul_abs_self, ← sq, ← sq] at hsq
      have h2' :=
        setIntegral_le_integral (s := E2r r) hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1'
      exact h1'.trans h2'
    have hreal : μ.real (E2r r) ≤ 12 * B * (δ + c) / ε ^ 2 := by
      have hdiv := (le_div_iff₀' hε2).mpr (hmarkov.trans hL2')
      refine hdiv.trans_eq ?_
      field_simp
      ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E2r r))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hE2 : μ E2 ≤ ENNReal.ofReal (12 * (R : ℝ) * B * (δ + c) / ε ^ 2) := by
    calc μ E2 ≤ ∑ r ∈ range R, μ (E2r r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ range R, ENNReal.ofReal (12 * B * (δ + c) / ε ^ 2) :=
          Finset.sum_le_sum fun r _ => hE2r r
      _ = (R : ℝ≥0∞) * ENNReal.ofReal (12 * B * (δ + c) / ε ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (12 * (R : ℝ) * B * (δ + c) / ε ^ 2) := by
          rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
          congr 1; ring
  -- Bound 3: tail `[Mcut, M]`
  have hE3 : μ E3 ≤ ENNReal.ofReal (12 * B * (δ + 2 * c) / ε ^ 2) := by
    let σ (ω : ℕ → S) : ℕ := Mcut
    let ρ (ω : ℕ → S) : ℕ := min (nextExitStep y (ε / 2) M Mcut ω) M
    have hσ_st : IsDiscreteStoppingTime σ := isDiscreteStoppingTime_const Mcut
    have hρ_st : IsDiscreteStoppingTime ρ := isDiscreteStoppingTime_nextExit_const y (ε / 2) M Mcut
    have hσρ : ∀ ω, σ ω ≤ ρ ω := fun ω =>
      le_min (lt_nextExitStep y (ε / 2) M Mcut hMcut_M ω).le hMcut_M
    have hρM : ∀ ω, ρ ω ≤ M := fun ω => min_le_right _ _
    have hdiff_le : ∀ ω, ((ρ ω - σ ω : ℕ) : ℝ) ≤ ((M - Mcut : ℕ) : ℝ) := fun ω => by
      exact_mod_cast (show ρ ω - σ ω ≤ M - Mcut by dsimp only [σ, ρ]; omega)
    have hL2 := finChain_stopping_sq_increment_le C x y hy01 M hB hc.le h1 h2
      hσ_st hρ_st hσρ hρM
    have hdiff_exp : ∫ ω, ((ρ ω - σ ω : ℕ) : ℝ) ∂μ ≤ ((M - Mcut : ℕ) : ℝ) := by
      have hint_d : Integrable (fun ω => ((ρ ω - σ ω : ℕ) : ℝ)) μ := by
        refine Integrable.of_bound
          ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
            (hρ_st.measurable.sub hσ_st.measurable)).aestronglyMeasurable
          ((M - Mcut : ℕ) : ℝ) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact hdiff_le ω)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono hint_d (integrable_const _) hdiff_le
    have hgap_c : ((M - Mcut : ℕ) : ℝ) * c ≤ δ + 2 * c := by
      rw [Nat.cast_sub hMcut_M]
      have hM_le : (M : ℝ) * c ≤ T := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hT.le hc.le))
      have hMcut_gt : T - δ < ((Mcut : ℝ) + 1) * c :=
        (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one ((T - δ) / c))
      nlinarith
    have hL2' : ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ ≤ 3 * B * (δ + 2 * c) := by
      have hstep := hL2.trans (mul_le_mul_of_nonneg_left hdiff_exp (by positivity))
      nlinarith
    have hE3_eq : E3 = ⋃ l ∈ Finset.Icc Mcut M, {ω | ε / 2 < |y (ω l) - y (ω Mcut)|} := by
      ext ω
      simp only [E3, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop, and_assoc]
    have hE3_meas : MeasurableSet E3 := by
      rw [hE3_eq]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) fun l _ => ?_
      have hml : Measurable (fun ω : ℕ → S => |y (ω l) - y (ω Mcut)|) :=
        continuous_abs.measurable.comp
          (((Measurable.of_discrete (f := y)).comp (measurable_pi_apply l)).sub
            ((Measurable.of_discrete (f := y)).comp (measurable_pi_apply Mcut)))
      exact measurableSet_lt measurable_const hml
    have hmeas_sq : Measurable (fun ω : ℕ → S => (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2) := by
      have hfin : (fun ω : ℕ → S => y (ω (ρ ω))) =
          fun ω => ∑ j ∈ range (M + 1), if ρ ω = j then y (ω j) else 0 := by
        funext ω
        rw [Finset.sum_eq_single (ρ ω)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hρM ω))) hnot
      have hmρ : Measurable (fun ω : ℕ → S => y (ω (ρ ω))) := by
        rw [hfin]
        exact Finset.measurable_sum _ fun j _ => Measurable.ite
          (hρ_st.measurable (measurableSet_singleton j))
          ((Measurable.of_discrete (f := y)).comp (measurable_pi_apply j)) measurable_const
      exact (hmρ.sub
        ((Measurable.of_discrete (f := y)).comp (measurable_pi_apply Mcut))).pow_const 2
    have hint_sq : Integrable (fun ω => (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2) μ := by
      refine Integrable.of_bound hmeas_sq.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1' := hy01 (ω (ρ ω))
      have h2' := hy01 (ω (σ ω))
      nlinarith [h1'.1, h1'.2, h2'.1, h2'.2]
    have hmarkov : (ε / 2) ^ 2 * μ.real E3 ≤ ∫ ω, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ := by
      have h1' : ∫ ω in E3, (ε / 2) ^ 2 ∂μ ≤
          ∫ ω in E3, (y (ω (ρ ω)) - y (ω (σ ω))) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint_sq.integrableOn
          hE3_meas fun ω hω => by
            obtain ⟨l, hl1, hl2, hgt⟩ := hω
            have hlt : Mcut < l := by
              rcases eq_or_lt_of_le hl1 with rfl | hlt
              · simp only [sub_self, abs_zero] at hgt; linarith
              · exact hlt
            have hmem : l ∈ (Finset.Ioc Mcut M).filter fun j => ε / 2 < |y (ω j) - y (ω Mcut)| :=
              mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hl2⟩, hgt⟩
            have hne : ((Finset.Ioc Mcut M).filter fun j =>
                ε / 2 < |y (ω j) - y (ω Mcut)|).Nonempty := ⟨l, hmem⟩
            have hleM : nextExitStep y (ε / 2) M Mcut ω ≤ M := by
              classical
              unfold nextExitStep
              rw [dite_eq_left hne]
              exact (Finset.min'_le _ l hmem).trans hl2
            have hρeq : ρ ω = nextExitStep y (ε / 2) M Mcut ω := min_eq_left hleM
            rw [hρeq]
            have hgt' := nextExitStep_gt_eps hleM
            have hsq := mul_self_le_mul_self (by positivity) hgt'.le
            rwa [abs_mul_abs_self, ← sq, ← sq] at hsq
      have h2' :=
        setIntegral_le_integral (s := E3) hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1'
      exact h1'.trans h2'
    have hreal : μ.real E3 ≤ 12 * B * (δ + 2 * c) / ε ^ 2 := by
      have hdiv := (le_div_iff₀' hε2).mpr (hmarkov.trans hL2')
      refine hdiv.trans_eq ?_
      field_simp
      ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E3)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc C.observedGridBorelLaw hc x y
        {p : HalfLineCadlag ℝ | separatedMeshOscillationBound (p.restrict T) δ ε}ᶜ
      ≤ μ {ω | ¬ separatedMeshOscillationBound (integerGridPath c hT (fun k => y (ω k))) δ ε} :=
        hpre
    _ ≤ μ (E1 ∪ E2 ∪ E3) := measure_mono hsub
    _ ≤ μ (E1 ∪ E2) + μ E3 := measure_union_le _ _
    _ ≤ μ E1 + μ E2 + μ E3 := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal (12 * B * T / ((R : ℝ) * ε ^ 2)) +
          ENNReal.ofReal (12 * (R : ℝ) * B * (δ + c) / ε ^ 2) +
          ENNReal.ofReal (12 * B * (δ + 2 * c) / ε ^ 2) :=
        add_le_add (add_le_add hE1 hE2) hE3
    _ = ENNReal.ofReal (12 * B * T / ((R : ℝ) * ε ^ 2) +
          12 * (R : ℝ) * B * (δ + c) / ε ^ 2 +
          12 * B * (δ + 2 * c) / ε ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Source: billingsley1999, ch. 3, sec. 16, Thm 16.8; ethier_kurtz1986, ch. 3, sec. 8, Thm 8.6. -/
theorem isTight_averagedHalfLine_of_generator_secondMoment_bound
    {S : ℕ → Type*} [∀ N, Fintype (S N)]
    [∀ N, MeasurableSpace (S N)] [∀ N, DiscreteMeasurableSpace (S N)]
    (C : ∀ N, FinChain (S N)) (x0 : ∀ N, S N) (y : ∀ N, S N → ℝ)
    (hy01 : ∀ N z, y N z ∈ Set.Icc (0 : ℝ) 1)
    (c : ℕ → ℝ) (hc_pos : ∀ N, 0 < c N) (hc_zero : Tendsto c atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ᶠ N in atTop, ∀ z : S N, |(C N).expect (y N) z - y N z| ≤ B * c N)
    (h2 : ∀ᶠ N in atTop, ∀ z : S N,
      |(C N).expect (fun w => (y N w) ^ 2) z - (y N z) ^ 2| ≤ B * c N) :
    @IsTightMeasureSet (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))
      (averagedHalfLineTopology ℝ)
      (Set.range fun N => (C N).observedGridBorelLaw (hc_pos N) (x0 N) (y N)) := by
  classical
  let _ : MeasurableSpace (HalfLineCadlag ℝ) := @borel _ (averagedHalfLineTopology ℝ)
  refine isTight_averagedHalfLine_of_compactContainment_separatedMeshOscillation _ ?_ ?_
  · intro j η _
    refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hbridge := observedGridBorelLaw_restrict_compl_le (C N) (x0 N) (y N)
      (hc_pos N) (windowEnd_pos j) (fun p => ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    have hempty : {ω : ℕ → S N | ¬ ∀ t, integerGridPath (c N) (windowEnd_pos j)
        (fun k => y N (ω k)) t ∈ Set.Icc (0 : ℝ) 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro t
      rw [integerGridPath_apply (hc_pos N) (windowEnd_pos j)]
      exact hy01 N _
    rw [hempty, measure_empty] at hbridge
    exact hbridge.trans bot_le
  · intro j ε hε η hη
    set T := windowEnd j
    have hT : 0 < T := windowEnd_pos j
    let ζ : ℝ≥0∞ := min η 1
    have hζ_pos : 0 < ζ := lt_min hη zero_lt_one
    have hζ_top : ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let ηr : ℝ := ζ.toReal
    have hηr : 0 < ηr := ENNReal.toReal_pos hζ_pos.ne' hζ_top
    have hηr_le : ENNReal.ofReal ηr ≤ η := by
      rw [ENNReal.ofReal_toReal hζ_top]
      exact min_le_left _ _
    obtain ⟨R, hR_gt⟩ := exists_nat_gt (max 1 (36 * B * T / (ηr * ε ^ 2)))
    have hR1 : 1 ≤ R := by
      have : (1 : ℝ) < R := (le_max_left _ _).trans_lt hR_gt
      exact_mod_cast this.le
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hterm1 : 12 * B * T / ((R : ℝ) * ε ^ 2) ≤ ηr / 3 := by
      have hgt : 36 * B * T / (ηr * ε ^ 2) < R := (le_max_right _ _).trans_lt hR_gt
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < ηr * ε ^ 2)).mp hgt
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) * ε ^ 2)]
      nlinarith
    let δ0 : ℝ := min (T / 2) (ηr * ε ^ 2 / (72 * ((R : ℝ) * B + B + 1)))
    have hδ0 : 0 < δ0 := lt_min (by positivity) (by positivity)
    have hδ0T : δ0 < T := (min_le_left _ _).trans_lt (by linarith)
    have hδ0_bound : δ0 ≤ ηr * ε ^ 2 / (72 * ((R : ℝ) * B + B + 1)) := min_le_right _ _
    have hev : ∀ᶠ N in atTop,
        (∀ z : S N, |(C N).expect (y N) z - y N z| ≤ B * c N) ∧
        (∀ z : S N, |(C N).expect (fun w => (y N w) ^ 2) z - (y N z) ^ 2| ≤ B * c N) ∧
        c N ≤ δ0 / 2 :=
      h1.and (h2.and (hc_zero.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ0 / 2))))
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
    have hdet : ∀ N : ℕ, ∃ d > 0, ∀ w : ℕ → ℝ,
        separatedMeshOscillationBound (integerGridPath (c N) hT w) d ε :=
      fun N => integerGridPath_separatedMeshOscillation_deterministic (hc_pos N) hT hε.le
    choose dDet hdDet hDetBound using hdet
    let Sfin : Finset ℝ := insert δ0 ((range N0).image dDet)
    have hSfin_ne : Sfin.Nonempty := ⟨δ0, mem_insert_self _ _⟩
    let δ : ℝ := Sfin.min' hSfin_ne
    have hδ_pos : 0 < δ := by
      have hm := Finset.min'_mem Sfin hSfin_ne
      rcases mem_insert.mp hm with heq | hmem
      · rw [show δ = δ0 from heq]; exact hδ0
      · obtain ⟨N, _, hNeq⟩ := mem_image.mp hmem
        rw [show δ = dDet N from hNeq.symm]; exact hdDet N
    have hδ_le0 : δ ≤ δ0 := Finset.min'_le Sfin δ0 (mem_insert_self _ _)
    have hδ_leDet : ∀ N < N0, δ ≤ dDet N := fun N hN =>
      Finset.min'_le Sfin (dDet N) (mem_insert_of_mem (mem_image.mpr ⟨N, mem_range.mpr hN, rfl⟩))
    refine ⟨δ, hδ_pos, ?_⟩
    rintro _ ⟨N, rfl⟩
    by_cases hN : N0 ≤ N
    · obtain ⟨h1N, h2N, hcN⟩ := hN0 N hN
      have hδT : δ < T := hδ_le0.trans_lt hδ0T
      have hstep := finChain_separatedMeshOscillation_compl_le (C N) (x0 N) (y N) (hy01 N)
        hB (hc_pos N) hT hε hδ_pos hδT R hR1 h1N h2N
      have hden : (0 : ℝ) < 72 * ((R : ℝ) * B + B + 1) := by positivity
      have hmul0 := (le_div_iff₀ hden).mp hδ0_bound
      have hRB : 0 ≤ (R : ℝ) * B := by positivity
      have hterm2 : 12 * (R : ℝ) * B * (δ + c N) / ε ^ 2 ≤ ηr / 3 := by
        rw [div_le_iff₀ (pow_pos hε 2)]
        have hsum : δ + c N ≤ 2 * δ0 := by linarith
        have h1' : 12 * (R : ℝ) * B * (δ + c N) ≤ 24 * ((R : ℝ) * B + B + 1) * δ0 := by
          nlinarith
        nlinarith
      have hterm3 : 12 * B * (δ + 2 * c N) / ε ^ 2 ≤ ηr / 3 := by
        rw [div_le_iff₀ (pow_pos hε 2)]
        have hsum : δ + 2 * c N ≤ 2 * δ0 := by linarith
        have h1' : 12 * B * (δ + 2 * c N) ≤ 24 * ((R : ℝ) * B + B + 1) * δ0 := by
          nlinarith [hRB, hδ0]
        nlinarith
      exact hstep.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans hηr_le)
    · have hlt : N < N0 := by omega
      have hbridge := observedGridBorelLaw_restrict_compl_le (C N) (x0 N) (y N)
        (hc_pos N) hT (fun p => separatedMeshOscillationBound p δ ε)
      have hempty : {ω : ℕ → S N | ¬ separatedMeshOscillationBound
          (integerGridPath (c N) hT (fun k => y N (ω k))) δ ε} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        obtain ⟨n, a, ha, hosc⟩ := hDetBound N (fun k => y N (ω k))
        exact ⟨n, a, fun i j hij => (add_le_add le_rfl (hδ_leDet N hlt)).trans (ha i j hij), hosc⟩
      rw [hempty, measure_empty] at hbridge
      exact hbridge.trans bot_le

end AldousTightness

end Rhone.Coalescent
