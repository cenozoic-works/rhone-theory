/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeIrreducible

/-! # Reversible second-moment dissipation for the degree chain -/

@[expose] public section

namespace Rhone.Diffusion

variable (b : ℝ) (hb : 0 < b)

local notation "p" => wfDegreeInvariantMass b
local notation "P" => wfUnboundedTransition b 0 hb.le le_rfl

theorem wfUnboundedTransition_le_one (i j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P t i j ≤ 1 :=
  le_hasSum (hasSum_wfUnboundedTransition b 0 hb.le le_rfl i ht) j
    (fun k _ => wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i k)

include hb in
theorem summable_wfDegreeInvariantMass_mul_of_unit (f : ℕ → ℝ)
    (hf : ∀ j, |f j| ≤ 1) : Summable (fun j => p j * f j) := by
  apply Summable.of_norm_bounded (hasSum_wfDegreeInvariantMass b hb).summable
  intro j
  have h := wfDegreeInvariantMass_nonneg b hb j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf j) h

theorem wfDegreeInvariantMass_tsum_transition_mul (f : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑' i, p i * ∑' j, P t i j * f j) = ∑' j, p j * f j := by
  let g (i j : ℕ) := p i * P t i j * f j
  have hg (i j : ℕ) : 0 ≤ g i j := mul_nonneg
    (mul_nonneg (wfDegreeInvariantMass_nonneg b hb i)
      (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j)) (h0 j)
  have hs (i : ℕ) : Summable (g i) := by
    refine ((hasSum_wfUnboundedTransition b 0 hb.le le_rfl i ht).summable.mul_left
      (p i)).of_nonneg_of_le (hg i) ?_
    intro j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 j)
      (mul_nonneg (wfDegreeInvariantMass_nonneg b hb i)
        (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j))
  have hr (i : ℕ) : ∑' j, g i j ≤ p i := by
    have h := (hasSum_wfUnboundedTransition b 0 hb.le le_rfl i ht).mul_left (p i)
    rw [← mul_one (p i)] at ⊢
    rw [← h.tsum_eq]
    exact (hs i).tsum_le_tsum (fun j => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 j)
        (mul_nonneg (wfDegreeInvariantMass_nonneg b hb i)
          (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j))) h.summable
  have hS : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg (show 0 ≤ Function.uncurry g from fun ij => hg ij.1 ij.2)).mpr
      ⟨hs, (hasSum_wfDegreeInvariantMass b hb).summable.of_nonneg_of_le
        (fun i => tsum_nonneg (hg i)) hr⟩
  calc
    _ = ∑' i, ∑' j, g i j := by simp_rw [g, mul_assoc, tsum_mul_left]
    _ = ∑' j, ∑' i, g i j := hS.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro j
      simp_rw [g, tsum_mul_right, (hasSum_wfDegreeInvariantMass_transition b hb j ht).tsum_eq]

private theorem wfDegree_square_defect (f : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let m := ∑' j, P t i j * f j
    HasSum (fun j => P t i j * (f j - m)^2)
      ((∑' j, P t i j * (f j)^2) - m^2) := by
  intro m
  have hP := hasSum_wfUnboundedTransition b 0 hb.le le_rfl i ht
  have hfS : Summable (fun j => P t i j * f j) := by
    refine hP.summable.of_nonneg_of_le (fun j => mul_nonneg
      (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j) (h0 j)) (fun j => ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 j)
      (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j)
  have hffS : Summable (fun j => P t i j * (f j)^2) := by
    refine hP.summable.of_nonneg_of_le (fun j => mul_nonneg
      (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j) (sq_nonneg _)) (fun j => ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (h0 j) (h1 j)) (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i j)
  have h := (hffS.hasSum.sub (hfS.hasSum.mul_right (2 * m))).add (hP.mul_right (m^2))
  have hm : (∑' j, P t i j * f j) = m := rfl
  rw [hm, one_mul, show (∑' j, P t i j * f j ^ 2) - m * (2 * m) + m ^ 2 =
    (∑' j, P t i j * f j ^ 2) - m ^ 2 by ring] at h
  exact h.congr_fun fun j => by ring

theorem wfDegree_square_dissipation (f : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    let m (i : ℕ) := ∑' j, P t i j * f j
    p i * P t i j * (f j - m i)^2 ≤
      (∑' k, p k * (f k)^2) - ∑' k, p k * (m k)^2 := by
  intro m
  have hP (k : ℕ) := hasSum_wfUnboundedTransition b 0 hb.le le_rfl k ht
  have hM (k : ℕ) : 0 ≤ m k ∧ m k ≤ 1 := by
    have hP₀ := wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht k
    have hn (l : ℕ) : 0 ≤ P t k l * f l := mul_nonneg (hP₀ l) (h0 l)
    have hle (l : ℕ) : P t k l * f l ≤ P t k l :=
      ((mul_le_mul_of_nonneg_left (h1 l) (hP₀ l)).trans_eq (mul_one _))
    have hs := (hP k).summable.of_nonneg_of_le hn hle
    exact ⟨tsum_nonneg hn, (hs.tsum_le_tsum hle (hP k).summable).trans_eq (hP k).tsum_eq⟩
  let q (k : ℕ) := ∑' l, P t k l * (f l)^2
  have hQ (k : ℕ) : 0 ≤ q k ∧ q k ≤ 1 := by
    have hP₀ := wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht k
    have hn (l : ℕ) : 0 ≤ P t k l * (f l)^2 := mul_nonneg (hP₀ l) (sq_nonneg _)
    have hle (l : ℕ) : P t k l * (f l)^2 ≤ P t k l :=
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ (h0 l) (h1 l)) (hP₀ l)).trans_eq (mul_one _))
    have hs := (hP k).summable.of_nonneg_of_le hn hle
    exact ⟨tsum_nonneg hn, (hs.tsum_le_tsum hle (hP k).summable).trans_eq (hP k).tsum_eq⟩
  have hS := summable_wfDegreeInvariantMass_mul_of_unit b hb q (fun k => by
    rw [abs_of_nonneg (hQ k).1]; exact (hQ k).2)
  have hS' := summable_wfDegreeInvariantMass_mul_of_unit b hb (fun k => (m k)^2)
    (fun k => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hM k).1 (hM k).2)
  have hD (k : ℕ) := wfDegree_square_defect b hb f h0 h1 k ht
  have hD₀ (k l : ℕ) : 0 ≤ P t k l * (f l - m k)^2 :=
    mul_nonneg (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht k l) (sq_nonneg _)
  have hA (k l : ℕ) : P t k l * (f l - m k)^2 ≤ q k - (m k)^2 :=
    le_hasSum (hD k) l (fun z _ => hD₀ k z)
  have hNonneg (k : ℕ) : 0 ≤ p k * q k - p k * (m k)^2 := by
    rw [← mul_sub]
    exact mul_nonneg (wfDegreeInvariantMass_nonneg b hb k) ((hD₀ k 0).trans (hA k 0))
  calc
    _ ≤ p i * (q i - (m i)^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA i j) (wfDegreeInvariantMass_nonneg b hb i)
    _ ≤ (∑' k, p k * q k) - ∑' k, p k * (m k)^2 := by
      rw [← hS.tsum_sub hS', mul_sub]
      exact
        (hS.sub hS').le_tsum i (fun k _ => hNonneg k)
    _ = _ := by
      rw [wfDegreeInvariantMass_tsum_transition_mul b hb _
        (fun k => sq_nonneg (f k)) (fun k => pow_le_one₀ (h0 k) (h1 k)) ht]

end Rhone.Diffusion
