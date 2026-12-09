/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.WrightFisherAbsorption
public import Mathlib.Data.Fintype.Sigma

/-! # Finite three-type Wright–Fisher fixation with an equal-effect class

Source: durrett2008, §8.3, pp. 334–336, for the diffusion comparison. -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory

abbrev EqualEffectCount (M : ℕ) := Σ k : Fin (M + 1), Fin (k.val + 1)

instance instMeasurableSpaceEqualEffectCount (M : ℕ) : MeasurableSpace (EqualEffectCount M) := ⊤
instance instDiscreteMeasurableSpaceEqualEffectCount (M : ℕ) :
    DiscreteMeasurableSpace (EqualEffectCount M) := ⟨fun _ => trivial⟩

noncomputable def equalEffectRatio {M : ℕ} (i : EqualEffectCount M) : ℝ :=
  (i.2.val : ℝ) / i.1.val

theorem equalEffectRatio_mem {M : ℕ} (i : EqualEffectCount M) :
    equalEffectRatio i ∈ Set.Icc 0 1 := by
  have h := i.2.is_le
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

noncomputable def equalEffectCountChain {M : ℕ} (C : FinChain (Fin (M + 1))) :
    FinChain (EqualEffectCount M) where
  P i j := C.P i.1 j.1 * binomRow j.1.val (equalEffectRatio i) j.2.val
  nonneg i j := mul_nonneg (C.nonneg _ _)
    (binomRow_nonneg (equalEffectRatio_mem i).1 (equalEffectRatio_mem i).2 _)
  row_sum i := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ k, C.P i.1 k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        change (∑ j : Fin (k.val + 1), C.P i.1 k * binomRow k.val (equalEffectRatio i) j.val) = _
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, sum_binomRow, mul_one]
      _ = 1 := C.row_sum i.1

def equalEffectAllFocal (M : ℕ) : EqualEffectCount M := ⟨Fin.last M, Fin.last M⟩
private def allRival (M : ℕ) : EqualEffectCount M := ⟨Fin.last M, 0⟩
private def allNeutral (M : ℕ) : EqualEffectCount M := ⟨0, 0⟩

private theorem equalEffectRatio_focal {M : ℕ} (hM : 0 < M) :
    equalEffectRatio (equalEffectAllFocal M) = 1 := by
  simp [equalEffectRatio, equalEffectAllFocal, Nat.ne_of_gt hM]

private theorem equalEffectRatio_rival {M : ℕ} : equalEffectRatio (allRival M) = 0 := by
  simp [equalEffectRatio, allRival]

private theorem equalEffectRatio_neutral {M : ℕ} : equalEffectRatio (allNeutral M) = 0 := by
  simp [equalEffectRatio, allNeutral]

private theorem equalEffectCountChain_boundaries {M : ℕ} (hM : 0 < M)
    (C : FinChain (Fin (M + 1))) (h0 : C.IsAbsorbing 0) (h1 : C.IsAbsorbing (Fin.last M))
    (hpos : ∀ i, 0 < C.P i 0 ∨ 0 < C.P i (Fin.last M)) :
    let K := equalEffectCountChain C
    K.IsAbsorbingSet {equalEffectAllFocal M} ∧ K.IsAbsorbingSet {allNeutral M, allRival M} ∧
      Disjoint ({equalEffectAllFocal M} : Finset _) {allNeutral M, allRival M} ∧
      K.Reaches ({equalEffectAllFocal M} ∪ {allNeutral M, allRival M}) := by
  dsimp only
  have hneq0 : equalEffectAllFocal M ≠ allNeutral M := by
    intro h
    have hval := congrArg (fun i : EqualEffectCount M => i.1.val) h
    simp [equalEffectAllFocal, allNeutral, hM.ne'] at hval
  have hneq1 : equalEffectAllFocal M ≠ allRival M := by
    intro h
    have he := congrArg equalEffectRatio h
    simp [equalEffectRatio_focal hM, equalEffectRatio_rival] at he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    change C.P (Fin.last M) (Fin.last M) * binomRow M (equalEffectRatio (equalEffectAllFocal M)) M = 1
    rw [show C.P (Fin.last M) (Fin.last M) = 1 from h1, equalEffectRatio_focal hM]
    simp [binomRow]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change C.P 0 0 * binomRow 0 (equalEffectRatio (allNeutral M)) 0 = 1
      rw [show C.P 0 0 = 1 from h0]
      simp [binomRow]
    · obtain rfl := Finset.mem_singleton.mp hi
      change C.P (Fin.last M) (Fin.last M) * binomRow M (equalEffectRatio (allRival M)) 0 = 1
      rw [show C.P (Fin.last M) (Fin.last M) = 1 from h1, equalEffectRatio_rival]
      simp [binomRow]
  · simp [Finset.disjoint_singleton_left, hneq0, hneq1]
  · intro i
    rcases hpos i.1 with hp | hp
    · refine ⟨1, allNeutral M, by simp, ?_⟩
      rw [FinChain.stepN_one]
      change 0 < C.P i.1 0 * binomRow 0 (equalEffectRatio i) 0
      simpa [binomRow] using hp
    · by_cases h : equalEffectRatio i = 0
      · refine ⟨1, allRival M, by simp, ?_⟩
        rw [FinChain.stepN_one]
        change 0 < C.P i.1 (Fin.last M) * binomRow M (equalEffectRatio i) 0
        simpa [binomRow, h] using hp
      · refine ⟨1, equalEffectAllFocal M, by simp, ?_⟩
        rw [FinChain.stepN_one]
        change 0 < C.P i.1 (Fin.last M) * binomRow M (equalEffectRatio i) M
        simp only [binomRow, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        exact mul_pos hp (pow_pos (lt_of_le_of_ne (equalEffectRatio_mem i).1 (Ne.symm h)) _)

/-- Source: durrett2008, §8.3, Theorem 8.15, for the corresponding diffusion formula. -/
theorem equalEffectCountChain_focal_fixation {M : ℕ} (hM : 0 < M)
    (C : FinChain (Fin (M + 1))) (h0 : C.IsAbsorbing 0) (h1 : C.IsAbsorbing (Fin.last M))
    (hpos : ∀ i, 0 < C.P i 0 ∨ 0 < C.P i (Fin.last M)) (i : EqualEffectCount M) :
    ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal M} =
      C.enterProb {Fin.last M} i.1 * equalEffectRatio i := by
  obtain ⟨hF, hL, hdis, hreach⟩ := equalEffectCountChain_boundaries hM C h0 h1 hpos
  let K := equalEffectCountChain C
  have hspec := finchain_fixation_prob (C := K) hF hL hdis hreach
  have hc1 : C.IsAbsorbingSet {Fin.last M} := by simpa [FinChain.IsAbsorbingSet] using h1
  have hc0 : C.IsAbsorbingSet {0} := by simpa [FinChain.IsAbsorbingSet] using h0
  have hclass := hc1.isClosedSet
  let f := C.enterProb {Fin.last M}
  have hf0 : f 0 = 0 := by
    exact hc0.isClosedSet.enterProb_of_mem_of_disjoint
      (disjoint_last_zero hM) (by simp)
  have hf1 : f (Fin.last M) = 1 := hclass.enterProb_of_mem (by simp)
  have hsol : IsFixationSolution K {equalEffectAllFocal M} {allNeutral M, allRival M}
      (fun j => f j.1 * equalEffectRatio j) := by
    refine ⟨?_, ?_, ?_⟩
    · funext start
      rw [FinChain.expect_apply, Fintype.sum_sigma]
      calc
        _ = ∑ k, (C.P start.1 k * f k) * equalEffectRatio start := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          change (∑ j : Fin (k.val + 1),
            (C.P start.1 k * binomRow k.val (equalEffectRatio start) j.val) *
              (f k * (j.val / (k.val : ℝ)))) = _
          by_cases hk : k.val = 0
          · have hk' : k = 0 := Fin.ext (by simpa using hk)
            simp [hk', hf0]
          · have hkR : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
            calc
              _ = (C.P start.1 k * f k / (k.val : ℝ)) *
                  (∑ j : Fin (k.val + 1), binomRow k.val (equalEffectRatio start) j.val * j.val) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun _ _ => by ring)
              _ = _ := by
                rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
                  binomRow k.val (equalEffectRatio start) j * (j : ℝ)) (k.val + 1), sum_binomRow_mul]
                field_simp
        _ = _ := by
          rw [← Finset.sum_mul, ← FinChain.expect_apply,
            show C.expect f = f from hclass.enterProb_isHarmonic]
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      change f (Fin.last M) * equalEffectRatio (equalEffectAllFocal M) = 1
      rw [equalEffectRatio_focal hM]
      simp [hf1]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [equalEffectRatio_neutral]
      · obtain rfl := Finset.mem_singleton.mp hj
        simp [equalEffectRatio_rival]
  simpa only [Finset.mem_singleton] using
    (hspec.1 i).trans (congrFun (hspec.2.2 _ hsol) i).symm

theorem diploid_equalEffect_selected_class_probability {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
    Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 q = q + s * q * (1 - q) / (1 + 2 * s * q) := by
  have hmean : Rhone.Dynamics.meanFit (1 + 2 * s) (1 + s) 1 q = 1 + 2 * s * q := by
    unfold Rhone.Dynamics.meanFit
    ring
  have hdiff : Rhone.Dynamics.selBracket (1 + 2 * s) (1 + s) 1 q = s := by
    unfold Rhone.Dynamics.selBracket
    ring
  have hpos : 0 < 1 + 2 * s * q := by positivity
  have hstep := Rhone.Dynamics.selStep_sub (1 + 2 * s) (1 + s) 1 q (hmean.symm ▸ hpos.ne')
  rw [hmean, hdiff, show q * (1 - q) * s = s * q * (1 - q) by ring] at hstep
  linarith only [hstep]

/-- Source: durrett2008, §8.2, p. 322 and §8.3, p. 334. -/
theorem diploid_equalEffect_focal_fixation {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount (2 * N)) :
    let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal (2 * N)} =
      C.enterProb {Fin.last (2 * N)} i.1 * equalEffectRatio i := by
  dsimp only
  let C := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
    (by positivity) (by positivity) (by norm_num)
  have hC : C.IsAbsorbingSet (fixationBoundary (2 * N)) :=
    (diploidSelectedCountChain_boundary hN _ _ _ (by positivity)
      (by positivity) (by norm_num)).1
  have h0 : C.IsAbsorbing 0 := hC _ (by simp [mem_fixationBoundary])
  have h1 : C.IsAbsorbing (Fin.last (2 * N)) := hC _ (by simp [mem_fixationBoundary])
  refine equalEffectCountChain_focal_fixation (by omega) C h0 h1 (fun k => ?_) i
  let p := Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 ((k : ℝ) / (2 * N : ℕ))
  by_cases hp : p = 1
  · right
    change 0 < binomRow (2 * N) p (2 * N)
    simp [hp, binomRow]
  · left
    have hne : C.P k 0 ≠ 0 := by
      change binomRow (2 * N) p 0 ≠ 0
      simpa [binomRow] using (pow_ne_zero (2 * N) (sub_ne_zero.mpr (Ne.symm hp)))
    exact lt_of_le_of_ne (C.nonneg k 0) hne.symm

end Rhone.MarkovChain
