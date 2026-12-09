/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaTimeLaw

/-! # Finite chain laws on time tuples with repeated observations -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset
open scoped NNReal ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem finiteChain_fdd_duplicate_ae (R : RateChain S) (x : S) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (j : Fin k) (hj : t j.castSucc = t j.succ) :
    ∀ᵐ y ∂R.fdd x t, y j.castSucc = y j.succ := by
  classical
  rw [RateChain.fdd, ae_finsetSum_measure_iff]
  intro y hy
  by_cases hyy : y j.castSucc = y j.succ
  · exact Measure.ae_smul_measure (by simpa using hyy) _
  · have hz : R.fddMass x t y = 0 := by
      unfold RateChain.fddMass
      apply Finset.prod_eq_zero (Finset.mem_univ j.succ)
      rw [← Fin.succ_castSucc, Fin.cons_succ, hj, sub_self, R.semigroup_zero]
      exact Matrix.one_apply_ne hyy
    rw [hz, ENNReal.ofReal_zero, zero_smul]
    simp

theorem finiteChain_fddFinset_map_strictMono (R : RateChain S) (x : S) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : StrictMono t) :
    (R.fddFinset x (Finset.univ.image t)).map
      (fun y i => y ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩) =
      R.fdd x (fun i => (t i : ℝ)) := by
  classical
  let I := Finset.univ.image t
  let e := I.orderIsoOfFin rfl
  let f : Fin k → Fin I.card := fun i => e.symm
    ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hf : StrictMono f := fun a b hab => e.symm.strictMono (ht hab)
  have hm : Measurable (fun y : I → S => fun i : Fin k =>
      y ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have he : Measurable (fun y : Fin I.card → S => fun j : I => y (e.symm j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  change ((R.fdd x (fun i => ((e i).val : ℝ))).map
    (fun y j => y (e.symm j))).map _ = _
  rw [Measure.map_map hm he]
  have h := finiteChain_fdd_map_strictMono R x f hf (fun i => ((e i).val : ℝ))
    (NNReal.coe_mono.comp ((Subtype.mono_coe _).comp e.monotone))
    (fun i => (e i).val.coe_nonneg)
  change (R.fdd x (fun i => ((e i).val : ℝ))).map (fun y i => y (f i)) = _
  rw [h]
  congr 1
  funext i
  simp [f]

theorem finiteChain_fdd_map_duplicate (R : RateChain S) (x : S) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i)
    (j : Fin k) (hj : t j.castSucc = t j.succ) :
    (R.fdd x (Fin.removeNth j.succ t)).map
      (fun y : Fin k → S => j.succ.insertNth (α := fun _ => S) (y j) y) = R.fdd x t := by
  classical
  have hm : Measurable (Fin.removeNth j.succ : (Fin (k + 1) → S) → Fin k → S) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hi : Measurable (fun y : Fin k → S =>
      j.succ.insertNth (α := fun _ => S) (y j) y) :=
    Measurable.of_discrete
  rw [← finiteChain_fdd_map_removeNth R x t ht h0 j.succ, Measure.map_map hi hm]
  calc
    (R.fdd x t).map ((fun y : Fin k → S => j.succ.insertNth (y j) y) ∘
        Fin.removeNth j.succ) = (R.fdd x t).map id := by
      apply Measure.map_congr
      filter_upwards [finiteChain_fdd_duplicate_ae R x t j hj] with y hy
      change j.succ.insertNth (Fin.removeNth j.succ y j) (Fin.removeNth j.succ y) = y
      have heq : Fin.removeNth j.succ y j = y j.succ := by
        simpa only [Fin.removeNth, Fin.succAbove_succ_self] using hy
      simp only [heq, Fin.insertNth_removeNth, Function.update_eq_self]
    _ = R.fdd x t := Measure.map_id

theorem finiteChain_hasFDD_of_fddFinset (R : RateChain S) (x : S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (hX : ∀ t, Measurable (X t))
    (hfin : ∀ I : Finset ℝ≥0,
      P.map (fun ω (t : I) => X t.val ω) = R.fddFinset x I) :
    R.HasFDD x P X := by
  classical
  have hstrictLaw (k : ℕ) (t : Fin k → ℝ≥0) (ht : StrictMono t) :
      P.map (fun ω i => X (t i) ω) = R.fdd x (fun i => (t i : ℝ)) := by
    let I := Finset.univ.image t
    have hm : Measurable (fun y : I → S => fun i : Fin k =>
        y ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hobs : Measurable (fun ω (i : I) => X i.val ω) :=
      measurable_pi_iff.mpr fun i => hX i.val
    have h := congrArg (fun μ : Measure (I → S) =>
      μ.map (fun y i => y ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)) (hfin I)
    rw [Measure.map_map hm hobs, finiteChain_fddFinset_map_strictMono R x t ht] at h
    exact h
  refine ⟨hX, ?_⟩
  intro k
  induction k with
  | zero =>
    intro t ht
    exact hstrictLaw 0 t (fun i => i.elim0)
  | succ k ih =>
    intro t ht
    by_cases hstrict : StrictMono t
    · exact hstrictLaw (k + 1) t hstrict
    · have hex : ∃ j : Fin k, t j.castSucc = t j.succ := by
        by_contra h
        push Not at h
        apply hstrict
        apply Fin.strictMono_iff_lt_succ.mpr
        intro j
        exact lt_of_le_of_ne (ht (Fin.castSucc_le_succ j)) (h j)
      obtain ⟨j, hj⟩ := hex
      let ins : (Fin k → S) → Fin (k + 1) → S :=
        fun y => j.succ.insertNth (y j) y
      have hins : Measurable ins := Measurable.of_discrete
      have htime : Monotone (Fin.removeNth j.succ t) :=
        ht.comp (Fin.strictMono_succAbove j.succ).monotone
      have hsmall := ih (Fin.removeNth j.succ t) htime
      have heq : (fun ω i => X (t i) ω) =
          ins ∘ (fun ω i => X (Fin.removeNth j.succ t i) ω) := by
        funext ω
        change (fun i => X (t i) ω) =
          j.succ.insertNth (X (Fin.removeNth j.succ t j) ω)
            (Fin.removeNth j.succ (fun i => X (t i) ω))
        have he : X (Fin.removeNth j.succ t j) ω = X (t j.succ) ω := by
          simpa only [Fin.removeNth, Fin.succAbove_succ_self] using congrArg (fun a => X a ω) hj
        simp only [he, Fin.insertNth_removeNth, Function.update_eq_self]
      rw [heq, ← Measure.map_map hins
        (measurable_pi_iff.mpr fun i => hX (Fin.removeNth j.succ t i)), hsmall]
      exact finiteChain_fdd_map_duplicate R x (fun i => (t i : ℝ))
        (NNReal.coe_mono.comp ht) (fun i => (t i).coe_nonneg) j
        (congrArg (fun a : ℝ≥0 => (a : ℝ)) hj)

theorem finiteChainPathLaw_hasFDD (R : RateChain S) (x : S) :
    R.HasFDD x (finiteChainPathLaw R x) (fun t y => y t) := by
  exact finiteChain_hasFDD_of_fddFinset R x (finiteChainPathLaw R x)
    (fun t y => y t) (fun t => measurable_pi_apply t) (finiteChainPathLaw_projective R x)

end Rhone.Coalescent
