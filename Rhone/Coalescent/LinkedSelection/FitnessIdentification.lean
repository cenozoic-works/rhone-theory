/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.ForwardProjection
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Rhone.MarkovChain.PathProduct

/-! # Identifying genic fitness from the physical pedigree's count observations -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Set

theorem wfSelectedFrequency_injective {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Function.Injective (fun s => wfSelectedFrequency s x) := by
  intro s t h
  have hz (a : ℝ) := (wfSelectionNormalizer_pos a ⟨hx.le,hx'.le⟩).ne'
  change Real.exp s*x/wfSelectionNormalizer s x = Real.exp t*x/wfSelectionNormalizer t x at h
  have he := (div_eq_div_iff (hz s) (hz t)).mp h
  unfold wfSelectionNormalizer at he
  apply Real.exp_injective
  apply mul_right_cancel₀ (b:=x*(1-x)) (mul_pos hx (sub_pos.mpr hx')).ne'
  linarith only [show Real.exp s*(x*(1-x))-Real.exp t*(x*(1-x)) = 0 by
    linear_combination he]

theorem wfSelectedRow_allHigh_identifies {N : ℕ} (hN : 0 < N) (i : Fin (N+1))
    (hi : 0 < i.val) (hi' : i.val < N) {s t : ℝ} :
    wfSelectedRow N s i (Fin.last N) = wfSelectedRow N t i (Fin.last N) ↔ s=t := by
  constructor
  · intro h
    have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
    have hx : 0 < ((i:ℕ):ℝ)/N := div_pos (Nat.cast_pos.mpr hi) hn
    have hx' : ((i:ℕ):ℝ)/N < 1 := (div_lt_one hn).mpr (by exact_mod_cast hi')
    apply wfSelectedFrequency_injective hx hx'
    apply (pow_left_inj₀ (wfSelectedFrequency_mem s ⟨hx.le,hx'.le⟩).1
      (wfSelectedFrequency_mem t ⟨hx.le,hx'.le⟩).1 hN.ne').mp
    simpa [wfSelectedRow,binomRow] using h
  · rintro rfl
    rfl

theorem linkedGeneration_counts_eq_iff {N : ℕ} (hN : 0 < N) (z : LinkedGeneration N)
    (h0 : 0 < (linkedGenerationCount z).val) (h1 : (linkedGenerationCount z).val < N)
    (s t : ℝ) (r q : unitInterval) :
    ((linkedGenerationChain hN s r).pathLaw z).map (fun ω k => linkedGenerationCount (ω k)) =
      ((linkedGenerationChain hN t q).pathLaw z).map (fun ω k => linkedGenerationCount (ω k)) ↔ s=t := by
  rw [linkedGeneration_counts_pathLaw,linkedGeneration_counts_pathLaw]
  constructor
  · intro h
    let i := linkedGenerationCount z
    let y : ℕ → Fin (N+1) := fun k => if k=0 then i else Fin.last N
    have he := congrArg (fun μ : Measure (ℕ → Fin (N+1)) => μ.real {ω | ∀ k ≤ 1, ω k = y k}) h
    rw [FinChain.pathLaw_real_cylinder,FinChain.pathLaw_real_cylinder] at he
    apply (wfSelectedRow_allHigh_identifies hN i h0 h1).mp
    simpa [y,i,wfSelectedChain] using he
  · rintro rfl
    rfl

theorem linkedGeneration_fixed_count_law {N : ℕ} (hN : 0 < N) (z : LinkedGeneration N)
    (hf : linkedGenerationCount z ∈ fixationBoundary N) (s : ℝ) (r : unitInterval) :
    ((linkedGenerationChain hN s r).pathLaw z).map (fun ω k => linkedGenerationCount (ω k)) =
      Measure.dirac (fun _ : ℕ => linkedGenerationCount z) := by
  rw [linkedGeneration_counts_pathLaw]
  let i := linkedGenerationCount z
  let C := wfSelectedChain N s
  have ha : C.IsAbsorbing i := (wfSelectedChain_boundary hN s).1 i hf
  have hs : C.IsAbsorbingSet ({i} : Finset _) := by
    intro j hj
    simpa only [Finset.mem_singleton.mp hj] using ha
  have he : (id : (ℕ → Fin (N+1)) → _) =ᵐ[C.pathLaw i] (fun _ _ => i) := by
    filter_upwards [C.ae_eval_zero i,hs.isClosedSet.ae_stays_mem i] with ω h0 hnext
    funext n
    change ω n = i
    induction n with
    | zero => exact h0
    | succ n ih => simpa only [Finset.mem_singleton] using hnext n (Finset.mem_singleton.mpr ih)
  calc
    C.pathLaw i = (C.pathLaw i).map id := Measure.map_id.symm
    _ = (C.pathLaw i).map (fun _ _ => i) := Measure.map_congr he
    _ = Measure.dirac (fun _ => i) := by rw [Measure.map_const,measure_univ,one_smul]

end Rhone.MarkovChain.TwoTypeAugmented
