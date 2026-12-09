/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionWordReversal
public import Rhone.MarkovChain.TwoTypeAncestry.ExcursionLaw
public import Rhone.MarkovChain.JumpProcesses.FiniteReverseExcursion
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.MarkovChain.JumpProcesses.QuietExcursionWordMixture

/-! # Reversal of the actual count excursion law in the finite population -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

def clampCount (N j : ℕ) : Fin (N + 1) := ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def finiteCountProcess {N : ℕ} (C : FinChain (Fin (N + 1))) : DiscreteProcess ℕ where
  step :=
    { toFun := fun j => (C.kernel (clampCount N j)).map Fin.val
      measurable' := measurable_of_countable _ }
  isMarkov := ⟨fun j => by
    change IsProbabilityMeasure ((C.kernel (clampCount N j)).map Fin.val)
    infer_instance⟩

theorem finiteCountProcess_step_real {N : ℕ} (C : FinChain (Fin (N + 1))) (i j : ℕ) :
    ((finiteCountProcess C).step i).real {j} =
      if hj : j ≤ N then C.P (clampCount N i) ⟨j, Nat.lt_succ_of_le hj⟩ else 0 := by
  change ((C.kernel (clampCount N i)).map Fin.val).real {j} = _
  rw [map_measureReal_apply (measurable_of_countable Fin.val) (measurableSet_singleton _)]
  by_cases h : j ≤ N
  · rw [dite_eq_left h]
    have he : Fin.val ⁻¹' ({j} : Set ℕ) = ({(⟨j, Nat.lt_succ_of_le h⟩ : Fin (N + 1))} : Set _) := by
      ext k
      change k.val = j ↔ k = (⟨j, Nat.lt_succ_of_le h⟩ : Fin (N + 1))
      exact ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    rw [he, C.kernel_real_singleton]
  · rw [dite_eq_right h]
    have he : (Fin.val : Fin (N + 1) → ℕ) ⁻¹' ({j} : Set ℕ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro k hk
      have hj : k.val = j := hk
      exact h (hj ▸ Nat.lt_succ_iff.mp k.isLt)
    rw [he, measureReal_empty]

@[simp] theorem clampCount_finVal {N : ℕ} (j : Fin (N + 1)) : clampCount N j.val = j :=
  Fin.ext (min_eq_left (Nat.lt_succ_iff.mp j.isLt))

theorem map_pathLaw_finiteCountProcess {N : ℕ} (C : FinChain (Fin (N + 1))) (x : Fin (N + 1)) :
    (C.pathLaw x).map (fun ω i => (ω i).val) = (finiteCountProcess C).pathLaw x.val := by
  have hF : Measurable fun (ω : ℕ → Fin (N + 1)) i => (ω i).val :=
    measurable_pi_iff.2 fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  refine measure_ext_of_cylinder fun n z => ?_
  have hCyl : MeasurableSet {ω : ℕ → ℕ | ∀ i ≤ n, ω i = z i} := by
    rw [show {ω : ℕ → ℕ | ∀ i ≤ n, ω i = z i} =
        ⋂ i : ℕ, ⋂ (_ : i ≤ n), (fun ω => ω i) ⁻¹' {z i} by ext ω; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_pi_apply i (measurableSet_singleton _)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  rw [← measureReal_def, ← measureReal_def, map_measureReal_apply hF hCyl,
    DiscreteProcess.pathLaw_real_cylinder]
  by_cases hz : ∀ i ≤ n, z i ≤ N
  · let z' := fun i => clampCount N (z i)
    have hpre : (fun (ω : ℕ → Fin (N + 1)) i => (ω i).val) ⁻¹'
        {ω | ∀ i ≤ n, ω i = z i} = {ω | ∀ i ≤ n, ω i = z' i} := by
      ext ω
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have hzi : (z' i).val = z i := min_eq_left (hz i hi)
      exact ⟨fun h => Fin.ext (h.trans hzi.symm), fun h => (congrArg Fin.val h).trans hzi⟩
    rw [hpre, FinChain.pathLaw_real_cylinder]
    congr 1
    · have hz₀ : (z' 0).val = z 0 := min_eq_left (hz 0 (Nat.zero_le _))
      have hstart : (x = z' 0) ↔ x.val = z 0 :=
        ⟨fun h => (congrArg Fin.val h).trans hz₀, fun h => Fin.ext (h.trans hz₀.symm)⟩
      simp only [hstart]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hzi := hz (i + 1) (by simpa using Finset.mem_range.mp hi)
      rw [finiteCountProcess_step_real, dite_eq_left hzi]
      exact congrArg (C.P (z' i)) (Fin.ext (min_eq_left hzi))
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    obtain ⟨hin, hi⟩ := not_forall.mp hi
    have hi := lt_of_not_ge hi
    have hpre : (fun (ω : ℕ → Fin (N + 1)) i => (ω i).val) ⁻¹'
        {ω | ∀ i ≤ n, ω i = z i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hω
      have he : (ω i).val = z i := hω i hin
      exact (not_le_of_gt hi) (he ▸ Nat.lt_succ_iff.mp (ω i).isLt)
    rw [hpre, measureReal_empty]
    cases i with
    | zero =>
      have hne : x.val ≠ z 0 := fun h => (not_le_of_gt hi) (h ▸ Nat.lt_succ_iff.mp x.isLt)
      simp [hne]
    | succ i =>
      have hp : ∏ j ∈ Finset.range n, ((finiteCountProcess C).step (z j)).real {z (j + 1)} = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 (by omega : i < n)) (by
          rw [finiteCountProcess_step_real, dite_eq_right (not_le_of_gt hi)])
      rw [hp, mul_zero]

theorem FinChain.Lumps.map_pathLaw_finiteCountProcess {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {N : ℕ}
    {A : FinChain S} {C : FinChain (Fin (N + 1))} {count : S → Fin (N + 1)}
    (hL : A.Lumps count C) (x : S) :
    (A.pathLaw x).map (fun ω i => (count (ω i)).val) =
      (finiteCountProcess C).pathLaw (count x).val := by
  have hcount : Measurable fun (ω : ℕ → S) i => count (ω i) :=
    measurable_pi_iff.2 fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  have hval : Measurable fun (ω : ℕ → Fin (N + 1)) i => (ω i).val :=
    measurable_pi_iff.2 fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  classical
  rw [← Rhone.MarkovChain.map_pathLaw_finiteCountProcess C, ← hL.map_pathLaw x,
    Measure.map_map hval hcount]
  rfl

theorem finiteCountProcess_twoTypeCountChain (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    finiteCountProcess (twoTypeCountChain N w ρ ε hw hρ hε) =
      twoTypeCountProcess N w ρ ε hw hρ hε := by
  let A := finiteCountProcess (twoTypeCountChain N w ρ ε hw hρ hε)
  let B := twoTypeCountProcess N w ρ ε hw hρ hε
  have he : A.step = B.step := by
    ext x : 1
    apply Measure.ext_of_singleton
    intro j
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change (A.step x).real {j} = (B.step x).real {j}
    rw [show (A.step x).real {j} = _ from finiteCountProcess_step_real _ _ _,
      show (B.step x).real {j} = _ from twoTypeCountProcess_step_real _ _ _ _ _ _ _ _ _]
    by_cases h : j ≤ N
    · rw [dite_eq_left h]
      rfl
    · rw [dite_eq_right h, binomRow, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      simp
  have hProc (X Y : DiscreteProcess ℕ) (h : X.step = Y.step) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  exact hProc A B he

private theorem departureWordLaw_finite (P : DiscreteProcess ℕ) :
    IsFiniteMeasure P.departureWordLaw := by
  constructor
  rw [DiscreteProcess.departureWordLaw, ExcursionWord.law_apply_univ]
  exact measure_lt_top _ _

theorem twoTypeCount_reverse_departureWordLaw (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ x, 0 ≤ π x)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = π) (hq : π 0 ≠ 0) :
    (DiscreteProcess.departureWordLaw
        (finiteCountProcess ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ))).map
      ExcursionWord.reverse = (twoTypeCountProcess N w ρ ε hw hρ hε).departureWordLaw := by
  let C := twoTypeCountChain N w ρ ε hw hρ hε
  let D := C.stationaryReverse π hπ₀ hπ
  let W (k : ℕ) := if hk : k ≤ N then π ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hBal (i j : ℕ) :
      W i * ((finiteCountProcess D).step i).real {j} =
        W j * ((finiteCountProcess C).step j).real {i} := by
    rw [finiteCountProcess_step_real, finiteCountProcess_step_real]
    by_cases hi : i ≤ N <;> by_cases hj : j ≤ N
    · have h1 : clampCount N i = ⟨i, Nat.lt_succ_of_le hi⟩ := Fin.ext (min_eq_left hi)
      have h2 : clampCount N j = ⟨j, Nat.lt_succ_of_le hj⟩ := Fin.ext (min_eq_left hj)
      simp only [W, dite_eq_left hi, dite_eq_left hj, h1, h2]
      exact C.mul_stationaryReverse hπ₀ hπ _ _
    · simp [W, hi, hj]
    · simp [W, hi, hj]
    · simp [W, hi, hj]
  have : IsFiniteMeasure (finiteCountProcess D).departureWordLaw := departureWordLaw_finite _
  have : IsFiniteMeasure (finiteCountProcess C).departureWordLaw := departureWordLaw_finite _
  have h := DiscreteProcess.map_departureWordLaw_reverse (finiteCountProcess C)
    (finiteCountProcess D) W hBal (by simpa [W] using hq)
  simpa [C, D, finiteCountProcess_twoTypeCountChain] using h

open DiscreteProcess in
theorem twoTypeQuietExcursionProb_eq_forwardWordIntegral
    {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {N : ℕ} (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = π) (hπpos : π 0 ≠ 0)
    {A : FinChain S} {count : S → Fin (N + 1)}
    (hL : A.Lumps count ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ))
    [DecidableEq {s : S // (count s).val = 0}] (x y : {s : S // (count s).val = 0})
    (hexit : (A.kernel x).real ({s | (count s).val = 0} : Set S)ᶜ ≠ 0) :
    A.toProcess.quietExcursionProb {s | (count s).val = 0} x y =
      ∫ v, excursionWordEntry (A.pathLaw x) (fun s => (count s).val) y v.reverse
        ∂(twoTypeCountProcess N w ρ ε hw hρ hε).departureWordLaw := by
  let D := finiteCountProcess ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ)
  have hpath : (A.pathLaw x).map (fun ω i => (count (ω i)).val) = D.pathLaw 0 := by
    rw [hL.map_pathLaw_finiteCountProcess x.val, x.property]
  rw [quietExcursionProb_eq_integral_wordEntry A.toProcess D Measurable.of_discrete x y hpath hexit]
  rw [← twoTypeCount_reverse_departureWordLaw N w ρ ε hw hρ hε π hπ₀ hπ hπpos]
  rw [integral_map
    (Measurable.of_discrete (f := ExcursionWord.reverse)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with v
  rw [ExcursionWord.reverse_involutive v]
  rfl

open DiscreteProcess in
theorem twoTypeQuietExcursionProb_fin_eq_forwardWordIntegral
    {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {N : ℕ} (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = π) (hπpos : π 0 ≠ 0)
    {A : FinChain S} {count : S → Fin (N + 1)}
    (hL : A.Lumps count ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ))
    [DecidableEq {s : S // count s = 0}] (x y : {s : S // count s = 0})
    (hexit : (A.kernel x).real ({s | count s = 0} : Set S)ᶜ ≠ 0) :
    A.toProcess.quietExcursionProb {s | count s = 0} x y =
      ∫ v, excursionWordEntry (A.pathLaw x) (fun s => (count s).val) y v.reverse
        ∂(twoTypeCountProcess N w ρ ε hw hρ hε).departureWordLaw := by
  classical
  have hQ : ({s | (count s).val = 0} : Set S) = {s | count s = 0} :=
    Set.ext fun s => Fin.val_eq_zero_iff
  have hE : (A.kernel x).real ({s | (count s).val = 0} : Set S)ᶜ ≠ 0 := by
    simpa only [hQ] using hexit
  let x' : {s : S // (count s).val = 0} := ⟨x.val, Fin.val_eq_zero_iff.mpr x.property⟩
  let y' : {s : S // (count s).val = 0} := ⟨y.val, Fin.val_eq_zero_iff.mpr y.property⟩
  have h := twoTypeQuietExcursionProb_eq_forwardWordIntegral w ρ ε hw hρ hε π hπ₀ hπ hπpos hL
    x' y' hE
  have hE' : (A.toProcess.step x').real ({s | (count s).val = 0} : Set S)ᶜ ≠ 0 := hE
  have hexit' : (A.toProcess.step x).real ({s | count s = 0} : Set S)ᶜ ≠ 0 := hexit
  rw [quietExcursionProb, ite_eq_right hE'] at h
  rw [quietExcursionProb, ite_eq_right hexit']
  change A.toProcess.quietExcursionReturnMass {s | (count s).val = 0} x.val y.val /
    (A.kernel x).real {s | (count s).val = 0}ᶜ = _ at h
  rw [hQ] at h
  exact h

end Rhone.MarkovChain
