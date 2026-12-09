/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FixationTrajectory
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Calendar-time neutral substitution in the infinite-sites Wright–Fisher model -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset MeasureTheory Filter Topology

variable {N : ℕ}

structure NeutralMutationSlots {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hN : 0 < N) (μ : ℝ) where
  marked : ℕ → Fin N → Set Ω
  path : ℕ → Fin N → Ω → ℕ → Fin (N + 1)
  measurable_marked : ∀ g i, MeasurableSet (marked g i)
  measurable_path : ∀ g i, Measurable (path g i)
  marked_path_law : ∀ g i, ((P.restrict (marked g i)).map (path g i)) =
    ENNReal.ofReal μ • (wfChain N).pathLaw ⟨1, by omega⟩

private def fixedByAge (N age : ℕ) : Set (ℕ → Fin (N + 1)) :=
  {ω | ∃ n ≤ age, ω n = Fin.last N}

private theorem measurableSet_fixedByAge (N age : ℕ) : MeasurableSet (fixedByAge N age) := by
  have heq : fixedByAge N age = ⋃ n, ⋃ (_ : n ≤ age), (fun ω => ω n) ⁻¹' {Fin.last N} := by
    ext ω
    simp [fixedByAge]
  rw [heq]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ : n ≤ age =>
    (measurable_pi_apply n) (MeasurableSet.singleton (Fin.last N))))

private theorem wf_founder_tendsto_fixationByAge (hN : 0 < N) :
    Tendsto (fun age => ((wfChain N).pathLaw ⟨1, by omega⟩).real (fixedByAge N age))
      atTop (𝓝 (1 / (N : ℝ))) := by
  let Q := (wfChain N).pathLaw ⟨1, by omega⟩
  have hmono : Monotone (fixedByAge N) :=
    fun i j hij _ ⟨n, hn, he⟩ => ⟨n, hn.trans hij, he⟩
  have hu : (⋃ age, fixedByAge N age) = {ω | ∃ n, ω n = Fin.last N} := by
    ext ω
    simp only [Set.mem_iUnion, fixedByAge, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩⟩
  have hQ : Q.real (⋃ age, fixedByAge N age) = 1 / (N : ℝ) := by
    rw [hu]
    simpa only [Q, Fin.val_mk, Nat.cast_one] using wf_fixation_real hN ⟨1, by omega⟩
  rw [← hQ]
  exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
    (tendsto_measure_iUnion_atTop hmono)

namespace NeutralMutationSlots

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {hN : 0 < N} {μ : ℝ}

private def slotFixedBy (M : NeutralMutationSlots P hN μ) (g : ℕ) (i : Fin N) (age : ℕ) :
    Set Ω :=
  M.marked g i ∩ M.path g i ⁻¹' fixedByAge N age

private theorem measurableSet_slotFixedBy (M : NeutralMutationSlots P hN μ) (g : ℕ)
    (i : Fin N) (age : ℕ) : MeasurableSet (M.slotFixedBy g i age) :=
  (M.measurable_marked g i).inter (M.measurable_path g i (measurableSet_fixedByAge N age))

noncomputable def fixationsBy (M : NeutralMutationSlots P hN μ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ g ∈ range T, ∑ i : Fin N,
    (M.marked g i ∩ {ω' | ∃ n ≤ T - 1 - g, M.path g i ω' n = Fin.last N}).indicator 1 ω

private theorem integrable_slotFixedBy [IsProbabilityMeasure P]
    (M : NeutralMutationSlots P hN μ) (g : ℕ) (i : Fin N) (age : ℕ) :
    Integrable ((M.slotFixedBy g i age).indicator (1 : Ω → ℝ)) P :=
  (integrable_const (1 : ℝ)).indicator (M.measurableSet_slotFixedBy g i age)

private theorem integrable_fixationsBy [IsProbabilityMeasure P]
    (M : NeutralMutationSlots P hN μ) (T : ℕ) : Integrable (M.fixationsBy T) P := by
  change Integrable (fun ω => ∑ g ∈ range T, ∑ i : Fin N,
    (M.slotFixedBy g i (T - 1 - g)).indicator 1 ω) P
  exact integrable_finsetSum _ fun g _ =>
    integrable_finsetSum _ fun i _ => M.integrable_slotFixedBy g i (T - 1 - g)

private theorem integral_slotFixedBy [IsProbabilityMeasure P] (M : NeutralMutationSlots P hN μ)
    (hμ : 0 ≤ μ) (g : ℕ) (i : Fin N) (age : ℕ) :
    ∫ ω, (M.slotFixedBy g i age).indicator (1 : Ω → ℝ) ω ∂P =
      μ * ((wfChain N).pathLaw ⟨1, by omega⟩).real (fixedByAge N age) := by
  rw [integral_indicator_one (M.measurableSet_slotFixedBy g i age)]
  simp only [measureReal_def, slotFixedBy, Set.inter_comm (M.marked g i)]
  rw [← Measure.restrict_apply (M.measurable_path g i (measurableSet_fixedByAge N age)),
    ← Measure.map_apply (M.measurable_path g i) (measurableSet_fixedByAge N age),
    M.marked_path_law g i, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hμ]

theorem integral_fixationsBy [IsProbabilityMeasure P] (M : NeutralMutationSlots P hN μ)
    (hμ : 0 ≤ μ) (T : ℕ) :
    ∫ ω, M.fixationsBy T ω ∂P =
      (N : ℝ) * μ * ∑ age ∈ range T,
        ((wfChain N).pathLaw ⟨1, by omega⟩).real {ω | ∃ n ≤ age, ω n = Fin.last N} := by
  classical
  have hi (g : ℕ) (i : Fin N) :
      Integrable ((M.slotFixedBy g i (T - 1 - g)).indicator (1 : Ω → ℝ)) P :=
    M.integrable_slotFixedBy g i (T - 1 - g)
  change (∫ ω, ∑ g ∈ range T, ∑ i : Fin N,
    (M.slotFixedBy g i (T - 1 - g)).indicator 1 ω ∂P) = _
  rw [integral_finsetSum _ (fun g _ => integrable_finsetSum _ (fun i _ => hi g i))]
  simp_rw [integral_finsetSum _ (fun i _ => hi _ i), M.integral_slotFixedBy hμ,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_sum]
  rw [sum_range_reflect (fun age =>
    ((wfChain N).pathLaw ⟨1, by omega⟩).real (fixedByAge N age)) T]
  rfl

theorem integral_fixationsBy_succ_sub [IsProbabilityMeasure P]
    (M : NeutralMutationSlots P hN μ) (hμ : 0 ≤ μ) (T : ℕ) :
    ∫ ω, (M.fixationsBy (T + 1) ω - M.fixationsBy T ω) ∂P =
      (N : ℝ) * μ *
        ((wfChain N).pathLaw ⟨1, by omega⟩).real {ω | ∃ n ≤ T, ω n = Fin.last N} := by
  rw [integral_sub (M.integrable_fixationsBy (T + 1)) (M.integrable_fixationsBy T),
    M.integral_fixationsBy hμ, M.integral_fixationsBy hμ,
    sum_range_succ, mul_add, add_sub_cancel_left]

/-- Source: kimura1968molecular, p. 625. -/
theorem tendsto_integral_fixationsBy_succ_sub [IsProbabilityMeasure P]
    (M : NeutralMutationSlots P hN μ) (hμ : 0 ≤ μ) :
    Tendsto (fun T => ∫ ω, (M.fixationsBy (T + 1) ω - M.fixationsBy T ω) ∂P)
      atTop (𝓝 μ) := by
  have hc := (wf_founder_tendsto_fixationByAge hN).const_mul ((N : ℝ) * μ)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N : ℝ) * μ * (1 / (N : ℝ)) = μ by field_simp] at hc
  exact hc.congr fun T => (M.integral_fixationsBy_succ_sub hμ T).symm

theorem tendsto_integral_fixationsBy_div [IsProbabilityMeasure P]
    (M : NeutralMutationSlots P hN μ) (hμ : 0 ≤ μ) :
    Tendsto (fun T => (∫ ω, M.fixationsBy T ω ∂P) / (T : ℝ)) atTop (𝓝 μ) := by
  have hc := (wf_founder_tendsto_fixationByAge hN).cesaro.const_mul ((N : ℝ) * μ)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N : ℝ) * μ * (1 / (N : ℝ)) = μ by field_simp] at hc
  refine hc.congr fun T => ?_
  rw [M.integral_fixationsBy hμ]
  simp only [div_eq_mul_inv, fixedByAge]
  ring

end NeutralMutationSlots
end Rhone.MarkovChain
