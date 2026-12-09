/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Shift
public import Mathlib.Probability.Process.Stopping

/-! # Restart at countable-state Markov chain stopping times -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

theorem pathLaw_real_inter_eval_succ (x : S) (n : ℕ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B)
    {A : Set S} (hA : MeasurableSet A) :
    (P.pathLaw x).real (B ∩ (fun ω => ω (n + 1)) ⁻¹' A) =
      ∫ ω in B, (P.step (ω n)).real A ∂P.pathLaw x := by
  let f : S → ℝ := A.indicator (fun _ => 1)
  have hBound (s : S) : |f s| ≤ 1 := by
    by_cases hs : s ∈ A <;> simp [f, hs]
  have hfun : (fun ω : ℕ → S => f (ω (n + 1))) =
      ((fun ω : ℕ → S => ω (n + 1)) ⁻¹' A).indicator (fun _ => 1) := by
    funext ω
    rfl
  have heq := P.setIntegral_eval_succ x n (measurable_const.indicator hA) hBound hB
  change (∫ ω in B, f (ω (n + 1)) ∂P.pathLaw x) = _ at heq
  rw [hfun, setIntegral_indicator (hA.preimage (measurable_pi_apply _)), setIntegral_const,
    smul_eq_mul, mul_one] at heq
  exact heq.trans (setIntegral_congr_fun ((Filtration.piLE.le n) B hB)
    (fun ω _ => integral_indicator_one hA))

theorem pathLaw_real_inter_eval_succ_of_state (x : S) (n : ℕ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B) (s : S)
    (hs : ∀ ω ∈ B, ω n = s) {A : Set S} (hA : MeasurableSet A) :
    (P.pathLaw x).real (B ∩ (fun ω => ω (n + 1)) ⁻¹' A) =
      (P.pathLaw x).real B * (P.step s).real A := by
  rw [P.pathLaw_real_inter_eval_succ x n hB hA]
  rw [setIntegral_congr_fun ((Filtration.piLE.le n) B hB)
    (g := fun _ => (P.step s).real A) (fun ω hω => by rw [hs ω hω])]
  rw [setIntegral_const, smul_eq_mul]

theorem pathLaw_real_avoid_le_geometric (x : S) {Q : Set S} (hQ : MeasurableSet Q)
    {q : ℝ} (hq : q ≤ 1) (hstep : ∀ y ∉ Q, q ≤ (P.step y).real Q) (n : ℕ) :
    (P.pathLaw x).real {ω | ∀ i ≤ n, ω i ∉ Q} ≤ (1 - q) ^ n := by
  let B (m : ℕ) : Set (ℕ → S) := {ω | ∀ i ≤ m, ω i ∉ Q}
  have hB (m : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) m] (B m) := by
    have heq : B m = ⋂ i, ⋂ (_ : i ≤ m), (fun ω => ω i) ⁻¹' Qᶜ := by
      ext ω
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      (Filtration.piLE (X := fun _ : ℕ => S)).mono hi _ (measurable_eval_piLE i hQ.compl)
  change (P.pathLaw x).real (B n) ≤ _
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : B (n + 1) = B n ∩ (fun ω => ω (n + 1)) ⁻¹' Qᶜ := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · intro hω
        exact ⟨fun i hi => hω i (Nat.le_succ_of_le hi), hω (n + 1) le_rfl⟩
      · rintro ⟨hω, hlast⟩ i hi
        rcases Nat.le_or_eq_of_le_succ hi with h | rfl
        · exact hω i h
        · exact hlast
    have hA : Integrable (fun ω : ℕ → S => (P.step (ω n)).real Qᶜ) (P.pathLaw x) := by
      have hm : Measurable fun ω : ℕ → S => (P.step (ω n)).real Qᶜ :=
        ((P.step.measurable_coe hQ.compl).ennreal_toReal).comp (measurable_pi_apply n)
      refine Integrable.of_bound hm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [heq, P.pathLaw_real_inter_eval_succ x n (hB n) hQ.compl, pow_succ]
    calc
      _ ≤ ∫ ω in B n, (1 - q) ∂P.pathLaw x :=
        setIntegral_mono_on hA.integrableOn (integrable_const _).integrableOn
          ((Filtration.piLE.le n) _ (hB n)) (fun ω hω => by
            rw [probReal_compl_eq_one_sub hQ]
            exact sub_le_sub_left (hstep (ω n) (hω n le_rfl)) 1)
      _ = (P.pathLaw x).real (B n) * (1 - q) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq)

theorem pathLaw_avoid_forever_eq_zero (x : S) {Q : Set S} (hQ : MeasurableSet Q)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hstep : ∀ y ∉ Q, q ≤ (P.step y).real Q) :
    (P.pathLaw x) {ω | ∀ i, ω i ∉ Q} = 0 := by
  have hle (n : ℕ) : (P.pathLaw x).real {ω | ∀ i, ω i ∉ Q} ≤ (1 - q) ^ n := by
    have hsub : {ω : ℕ → S | ∀ i, ω i ∉ Q} ⊆ {ω | ∀ i ≤ n, ω i ∉ Q} :=
      fun _ hω i _ => hω i
    exact (measureReal_mono hsub).trans (P.pathLaw_real_avoid_le_geometric x hQ hq₁ hstep n)
  have hlim : Tendsto (fun n : ℕ => (1 - q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq₁) (by linarith)
  have hnonpos := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
    (le_antisymm hnonpos measureReal_nonneg)

section Cylinders

variable [MeasurableSingletonClass S]

private theorem measurableSet_shiftCylinder (n k m : ℕ) (h : n + k ≤ m) (z : ℕ → S) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) m]
      {ω | ∀ i ≤ k, ω (n + i) = z i} := by
  have hset : {ω : ℕ → S | ∀ i ≤ k, ω (n + i) = z i} =
      ⋂ i, ⋂ (_ : i ≤ k), (fun ω : ℕ → S => ω (n + i)) ⁻¹' {z i} := by
    ext ω
    simp
  rw [hset]
  refine .iInter fun i => .iInter fun hi => ?_
  exact (Filtration.piLE (X := fun _ : ℕ => S)).mono ((Nat.add_le_add_left hi n).trans h) _
    (measurable_eval_piLE (n + i) (measurableSet_singleton (z i)))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem shiftCylinder_succ (n k : ℕ) (z : ℕ → S) :
    {ω : ℕ → S | ∀ i ≤ k + 1, ω (n + i) = z i} =
      {ω | ∀ i ≤ k, ω (n + i) = z i} ∩
        (fun ω => ω (n + k + 1)) ⁻¹' {z (k + 1)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h (k + 1) le_rfl⟩
  · rintro ⟨h, hlast⟩ i hi
    rcases Nat.le_or_eq_of_le_succ hi with hlt | rfl
    · exact h i hlt
    · exact hlast

theorem pathLaw_real_eval_zero_singleton (x s : S) [Decidable (x = s)] :
    (P.pathLaw x).real ((fun ω => ω 0) ⁻¹' {s}) = if x = s then 1 else 0 := by
  unfold Measure.real
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s), P.map_eval_zero,
    Measure.dirac_apply' _ (measurableSet_singleton s)]
  by_cases h : x = s <;> simp [Set.indicator, h]

private theorem pathLaw_real_inter_shiftCylinder (x s : S) (n : ℕ)
    {B : Set (ℕ → S)} (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B)
    (hs : ∀ ω ∈ B, ω n = s) (z : ℕ → S) (k : ℕ) :
    (P.pathLaw x).real (B ∩ {ω | ∀ i ≤ k, ω (n + i) = z i}) =
      (P.pathLaw x).real B * (P.pathLaw s).real {ω | ∀ i ≤ k, ω i = z i} := by
  classical
  induction k with
  | zero =>
    have hzero : {ω : ℕ → S | ∀ i ≤ 0, ω i = z i} =
        (fun ω => ω 0) ⁻¹' {z 0} := by ext ω; simp
    rw [hzero, P.pathLaw_real_eval_zero_singleton]
    by_cases h : s = z 0
    · have heq : B ∩ {ω | ∀ i ≤ 0, ω (n + i) = z i} = B := by
        apply Set.inter_eq_left.mpr
        intro ω hω
        simpa using (hs ω hω).trans h
      rw [heq]
      simp [h]
    · have heq : B ∩ {ω | ∀ i ≤ 0, ω (n + i) = z i} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨hω, hz⟩
        exact h ((hs ω hω).symm.trans (hz 0 le_rfl))
      rw [heq]
      simp [h]
  | succ k ih =>
    let D : Set (ℕ → S) := {ω | ∀ i ≤ k, ω (n + i) = z i}
    let E : Set (ℕ → S) := {ω | ∀ i ≤ k, ω i = z i}
    have hD : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) (n + k)] (B ∩ D) :=
      ((Filtration.piLE (X := fun _ : ℕ => S)).mono (by omega : n ≤ n + k) B hB).inter
        (measurableSet_shiftCylinder n k (n + k) le_rfl z)
    have hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] E := by
      simpa only [E, Nat.zero_add] using measurableSet_shiftCylinder 0 k k (by omega) z
    have hds (ω : ℕ → S) (hω : ω ∈ B ∩ D) : ω (n + k) = z k := hω.2 k le_rfl
    have hes (ω : ℕ → S) (hω : ω ∈ E) : ω k = z k := hω k le_rfl
    rw [shiftCylinder_succ n k z, ← Set.inter_assoc]
    have hright : {ω : ℕ → S | ∀ i ≤ k + 1, ω i = z i} =
        E ∩ (fun ω => ω (k + 1)) ⁻¹' {z (k + 1)} := by
      simpa [E] using shiftCylinder_succ 0 k z
    rw [hright, P.pathLaw_real_inter_eval_succ_of_state x (n + k) hD (z k) hds
        (measurableSet_singleton _),
      P.pathLaw_real_inter_eval_succ_of_state s k hE (z k) hes (measurableSet_singleton _)]
    exact congrArg (fun t : ℝ => t * (P.step (z k)).real {z (k + 1)}) ih |>.trans (mul_assoc _ _ _)

variable [Countable S]

theorem pathLaw_map_shift_restrict_of_state (x s : S) (n : ℕ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B)
    (hs : ∀ ω ∈ B, ω n = s) :
    ((P.pathLaw x).restrict B).map (fun ω k => ω (n + k)) =
      (P.pathLaw x) B • P.pathLaw s := by
  have : IsFiniteMeasure ((P.pathLaw x) B • P.pathLaw s) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  apply measure_ext_of_cylinder
  intro k z
  let C : Set (ℕ → S) := {ω | ∀ i ≤ k, ω i = z i}
  have hCk : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] C := by
    simpa only [C, Nat.zero_add] using measurableSet_shiftCylinder 0 k k (by omega) z
  have hC : MeasurableSet C := (Filtration.piLE.le k) _ hCk
  change ((P.pathLaw x).restrict B).map (fun ω k => ω (n + k)) C =
    ((P.pathLaw x) B • P.pathLaw s) C
  rw [Measure.map_apply (measurable_shift n) hC,
    Measure.restrict_apply (hC.preimage (measurable_shift n)), Measure.smul_apply, smul_eq_mul,
    Set.inter_comm]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.pathLaw x) _),
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top (P.pathLaw x) _)
      (measure_ne_top (P.pathLaw s) _)), ENNReal.toReal_mul]
  exact congrArg ENNReal.ofReal (P.pathLaw_real_inter_shiftCylinder x s n hB hs z k)

theorem pathLaw_restart_at_stoppingTime (x s : S) {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) τ)
    {B : Set (ℕ → S)} (hB : MeasurableSet[hτ.measurableSpace] B)
    {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    (P.pathLaw x) {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s ∧ (fun k => ω (n + k)) ∈ A} =
      (P.pathLaw x) {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s} * (P.pathLaw s) A := by
  let E : ℕ → Set (ℕ → S) := fun n => (B ∩ {ω | τ ω = n}) ∩ {ω | ω n = s}
  let F : ℕ → Set (ℕ → S) := fun n => E n ∩ (fun ω k => ω (n + k)) ⁻¹' A
  have hE (n : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] (E n) :=
    ((hτ.measurableSet_inter_eq_iff B n).1
      (hB.inter (hτ.measurableSet_eq_of_countable' n))).inter
      (measurable_eval_piLE n (measurableSet_singleton s))
  have hEm (n : ℕ) : MeasurableSet (E n) := (Filtration.piLE.le n) _ (hE n)
  have hFm (n : ℕ) : MeasurableSet (F n) :=
    (hEm n).inter (hA.preimage (measurable_shift n))
  have hpair : Pairwise (fun n m => Disjoint (E n) (E m)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (WithTop.coe_injective (hi.1.2.symm.trans hj.1.2))
  have hpairF : Pairwise (fun n m => Disjoint (F n) (F m)) :=
    fun _ _ h => (hpair h).mono Set.inter_subset_left Set.inter_subset_left
  have heq (n : ℕ) : (P.pathLaw x) (F n) = (P.pathLaw x) (E n) * (P.pathLaw s) A := by
    have h := congrArg (fun μ : Measure (ℕ → S) => μ A)
      (P.pathLaw_map_shift_restrict_of_state x s n (hE n) (fun _ hω => hω.2))
    rw [Measure.map_apply (measurable_shift n) hA,
      Measure.restrict_apply (hA.preimage (measurable_shift n)), Set.inter_comm,
      Measure.smul_apply, smul_eq_mul] at h
    exact h
  have hleft : {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s ∧ (fun k => ω (n + k)) ∈ A} =
      ⋃ n, F n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, E, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hω, n, hn, hs, hAω⟩
      exact ⟨n, ⟨⟨hω, hn⟩, hs⟩, hAω⟩
    · rintro ⟨n, ⟨⟨hω, hn⟩, hs⟩, hAω⟩
      exact ⟨hω, n, hn, hs, hAω⟩
  have hright : {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s} = ⋃ n, E n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_inter_iff]
    constructor
    · rintro ⟨hω, n, hn, hs⟩
      exact ⟨n, ⟨hω, hn⟩, hs⟩
    · rintro ⟨n, ⟨hω, hn⟩, hs⟩
      exact ⟨hω, n, hn, hs⟩
  rw [hleft, hright, measure_iUnion hpairF hFm, measure_iUnion hpair hEm, ← ENNReal.tsum_mul_right]
  exact tsum_congr heq

end Cylinders

end Rhone.MarkovChain.DiscreteProcess
