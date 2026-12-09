/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSetVisits
public import Rhone.MarkovChain.JumpProcesses.QuietSetOccupation

/-! # A bound for changing between the trace and original clocks -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FinChain

variable {U : Type*} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]

omit [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U] in
private theorem pathChange_eq_union (j : ℕ) :
    {w : ℕ → U | w (j + 1) ≠ w j} =
      ⋃ y : U, ((fun w => w j) ⁻¹' {y}) ∩ ((fun w => w (j + 1)) ⁻¹' {y}ᶜ) := by
  ext w
  constructor
  · intro hw
    exact Set.mem_iUnion.mpr ⟨w j, rfl, hw⟩
  · intro hw
    obtain ⟨y, hstate, hn⟩ := Set.mem_iUnion.mp hw
    have h : w j = y := hstate
    exact fun heq => hn (heq.trans h)

omit [Fintype U] in
theorem measurableSet_pathChange [Countable U] (j : ℕ) :
    MeasurableSet {w : ℕ → U | w (j + 1) ≠ w j} := by
  rw [pathChange_eq_union]
  exact MeasurableSet.iUnion fun y =>
    (measurable_pi_apply j (measurableSet_singleton y)).inter
      (measurable_pi_apply (j + 1) (measurableSet_singleton y).compl)

theorem pathLaw_real_pathChange_le (C : FinChain U) (x : U) (j : ℕ) {δ : ℝ}
    (hδ : ∀ y, 1 - C.P y y ≤ δ) :
    (C.pathLaw x).real {w | w (j + 1) ≠ w j} ≤ δ := by
  classical
  let E (y : U) : Set (ℕ → U) := (fun w => w j) ⁻¹' {y}
  let F (y : U) : Set (ℕ → U) := E y ∩ ((fun w => w (j + 1)) ⁻¹' {y}ᶜ)
  have hE (y : U) : MeasurableSet (E y) := measurable_pi_apply _ (measurableSet_singleton _)
  have hd : Pairwise (fun y z : U => Disjoint (E y) (E z)) := by
    intro y z hyz
    rw [Set.disjoint_left]
    intro w hy hz
    exact hyz (Eq.symm hy |>.trans hz)
  have hm : ∑ y, (C.pathLaw x).real (E y) = 1 := by
    rw [← measureReal_iUnion_fintype hd hE]
    have hu : (⋃ y, E y) = Set.univ := Set.eq_univ_of_forall
      (fun w => Set.mem_iUnion.mpr ⟨w j, rfl⟩)
    rw [hu, probReal_univ]
  rw [pathChange_eq_union]
  change (C.pathLaw x).real (⋃ y, F y) ≤ δ
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ y : U, (C.pathLaw x).real (E y) * δ := by
      apply sum_le_sum
      intro y _
      have heq : (C.pathLaw x).real (F y) =
          (C.pathLaw x).real (E y) * (1 - C.P y y) := by
        change (C.toProcess.pathLaw x).real (E y ∩ ((fun w => w (j + 1)) ⁻¹' {y}ᶜ)) =
          (C.toProcess.pathLaw x).real (E y) * (1 - C.P y y)
        rw [C.toProcess.pathLaw_real_inter_eval_succ_of_state x j
          (DiscreteProcess.measurable_eval_piLE j (measurableSet_singleton y)) y
          (fun _ h => h) (measurableSet_singleton y).compl,
          probReal_compl_eq_one_sub (measurableSet_singleton y)]
        exact congrArg (fun a : ℝ => (C.toProcess.pathLaw x).real (E y) * (1 - a))
          (C.kernel_real_singleton y y)
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hδ y) measureReal_nonneg
    _ = δ := by rw [← sum_mul, hm, one_mul]

end FinChain

namespace DiscreteProcess

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  (P : DiscreteProcess S)

theorem pathLaw_real_lostTime_gt_le {Q : Set S} [Finite Q] (hQ : MeasurableSet Q)
    (x : Q) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (htail : ∀ (y : Q) (n : ℕ), (∑ j ∈ range n, P.quietAvoidProb Q y (j + 1)) ≤ M)
    {d : ℕ} (hd : 0 < d) :
    (P.pathLaw x).real {ω | d < k - quietVisitCount Q ω k} ≤ ((k : ℝ) * M) / d := by
  classical
  have hm (i : ℕ) : MeasurableSet {w : ℕ → S | w (i + 1) ∉ Q} :=
    hQ.compl.preimage (measurable_pi_apply _)
  let L (ω : ℕ → S) : ℝ := ∑ i ∈ range k,
      {w : ℕ → S | w (i + 1) ∉ Q}.indicator (fun _ => (1 : ℝ)) ω
  have hL_eq (ω : ℕ → S) : ((k - quietVisitCount Q ω k : ℕ) : ℝ) = L ω :=
    quietLostTime_eq_sum_indicator Q ω k
  have hInt : Integrable L (P.pathLaw x) := by
    apply integrable_finsetSum
    intro i _
    exact (integrable_const (1 : ℝ)).indicator (hm i)
  have hLpos : 0 ≤ᵐ[P.pathLaw x] L := Filter.Eventually.of_forall fun ω => by
    rw [← hL_eq]
    positivity
  have hsubset : {ω | d < k - quietVisitCount Q ω k} ⊆ {ω | (d : ℝ) ≤ L ω} := by
    intro ω hω
    change (d : ℝ) ≤ L ω
    rw [← hL_eq]
    exact_mod_cast (Nat.le_of_lt hω)
  apply (measureReal_mono hsubset).trans
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hd').2
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg hLpos hInt _).trans
    (P.integral_quietLostTime_le hQ x.property k hM htail)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
private theorem eq_of_no_adjacent_change {Q : Set S} (v : ℕ → Q) (l k : ℕ)
    (h : ∀ i : Fin (k - l), v (l + (i : ℕ) + 1) = v (l + (i : ℕ))) :
    ∀ j ∈ Icc l k, v j = v l := by
  have heq : ∀ t ≤ k - l, v (l + t) = v l := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      exact (h ⟨t, by omega⟩).trans (ih (by omega))
  intro j hj
  have hj' := mem_Icc.mp hj
  have h' := heq (j - l) (by omega)
  rwa [show l + (j - l) = j by omega] at h'

theorem pathLaw_real_originalClock_mismatch_le {Q : Set S} [Fintype Q]
    (hQ : MeasurableSet Q) (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0)
    (x : Q) (k : ℕ) {d : ℕ} (hd : 0 < d) {M δ : ℝ} (hM : 0 ≤ M)
    (htail : ∀ (y : Q) (n : ℕ), (∑ j ∈ range n, P.quietAvoidProb Q y (j + 1)) ≤ M)
    (hδ : ∀ y : Q, 1 - (P.quietTrace Q hQ hreturn).P y y ≤ δ) :
    (P.pathLaw x).real {ω | ω k ≠ (quietTracePath Q x ω k : S)} ≤
      (P.pathLaw x).real {ω | ω k ∉ Q} + ((k : ℝ) * M) / d + ((k - (k - d) : ℕ) : ℝ) * δ := by
  classical
  let μ := P.pathLaw x
  let l := k - d
  let H (i : Fin (k - l)) : Set (ℕ → Q) := {v | v (l + (i : ℕ) + 1) ≠ v (l + (i : ℕ))}
  let E (i : Fin (k - l)) := (quietTracePath Q x) ⁻¹' H i
  let A : Set (ℕ → S) := {ω | ω k ∉ Q}
  let B : Set (ℕ → S) := {ω | d < k - quietVisitCount Q ω k}
  let F : Set (ℕ → S) := {ω | ω k ≠ (quietTracePath Q x ω k : S)}
  let G : Set (ℕ → S) := {ω | ∀ i, ∃ y : Q, ω ∈ quietVisitAt Q i y}
  have hg : μ Gᶜ = 0 := ae_iff.1 <| ae_all_iff.2
    (fun i => P.pathLaw_ae_quietVisitAt hQ hreturn x i)
  have hcontain : F ∩ G ⊆ (A ∪ B) ∪ ⋃ i, E i := by
    intro ω hω
    by_contra! hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    have hvalid (i : ℕ) (hi : i ≤ k) :
        ω ∈ quietVisitAt Q i (quietTracePath Q x ω i) := by
      obtain ⟨y, hy⟩ := hω.2 i
      rwa [quietTracePath_eq_of_quietVisitAt x hy]
    have hconst : ∀ j ∈ Icc l k, quietTracePath Q x ω j = quietTracePath Q x ω l :=
      eq_of_no_adjacent_change (quietTracePath Q x ω) l k (fun i => by
        have hi := hn.2 i
        change ¬ quietTracePath Q x ω (l + (i : ℕ) + 1) ≠ quietTracePath Q x ω (l + (i : ℕ)) at hi
        exact not_ne_iff.mp hi)
    have hquiet : ω k ∈ Q := not_not.mp hn.1.1
    have hloss : k - quietVisitCount Q ω k ≤ d := le_of_not_gt hn.1.2
    have hmatch := originalClock_eq_quietVisit_of_constant_window (quietTracePath Q x ω)
      hquiet hloss hvalid hconst
    have hsame := hconst k (mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
    exact hω.1 (hmatch.trans (congrArg Subtype.val hsame.symm))
  have hE (i : Fin (k - l)) : μ.real (E i) ≤ δ := by
    have hm : MeasurableSet (H i) := FinChain.measurableSet_pathChange _
    have hmap := congrArg (fun ν : Measure (ℕ → Q) => ν (H i))
      (P.pathLaw_map_quietTracePath hQ hreturn x)
    rw [Measure.map_apply (measurable_quietTracePath hQ x) hm] at hmap
    change μ.real ((quietTracePath Q x) ⁻¹' H i) ≤ δ
    unfold Measure.real
    rw [hmap]
    exact (P.quietTrace Q hQ hreturn).pathLaw_real_pathChange_le x _ hδ
  change μ.real F ≤ _
  calc
    _ = μ.real (F ∩ G) := congrArg ENNReal.toReal (measure_inter_conull hg).symm
    _ ≤ μ.real ((A ∪ B) ∪ ⋃ i, E i) := measureReal_mono hcontain
    _ ≤ μ.real (A ∪ B) + μ.real (⋃ i, E i) := measureReal_union_le _ _
    _ ≤ (μ.real A + ((k : ℝ) * M) / d) + ∑ _ : Fin (k - l), δ := by
      apply add_le_add
      · exact (measureReal_union_le _ _).trans
          (add_le_add le_rfl (P.pathLaw_real_lostTime_gt_le hQ x k hM htail hd))
      · exact (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => hE i)
    _ = _ := by simp [A, μ, l]

end DiscreteProcess

end Rhone.MarkovChain
