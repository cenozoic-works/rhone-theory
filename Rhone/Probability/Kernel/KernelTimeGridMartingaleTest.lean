/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Kernel.KernelCoordinateTimeGrid
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Finite-grid martingale tests for a kernel preserving an observable -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {S : Type*} [MeasurableSpace S]
variable (K : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (K h)]

theorem lintegral_timeGrid_cons {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0)
    (x : S) {F : (Fin (n + 1) → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂timeGrid K s t x =
      ∫⁻ y, ∫⁻ q, F (Fin.cons (α := fun _ => S) y q)
        ∂timeGrid K (t 0) (Fin.tail t) y ∂K (t 0 - s) x := by
  rw [timeGrid, Kernel.lintegral_comp _ _ _ hF]
  apply lintegral_congr
  intro y
  rw [Kernel.map_apply _ (measurable_timeGrid_cons n),
    lintegral_map hF (measurable_timeGrid_cons n)]
  exact Kernel.lintegral_id_prod (hF.comp (measurable_timeGrid_cons n)) _ _

theorem lintegral_timeGrid_transition_test {g : S → ℝ≥0∞} (hg : Measurable g)
    {n : ℕ} (s : ℝ≥0) (t : Fin (n + 2) → ℝ≥0) (x : S)
    {F : (Fin (n + 1) → S) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (fun i => p i.castSucc) * g (p (Fin.last (n + 1))) ∂timeGrid K s t x) =
      ∫⁻ p, F (fun i => p i.castSucc) *
        (∫⁻ y, g y ∂K (t (Fin.last (n + 1)) - t (Fin.last n).castSucc) (p (Fin.last n).castSucc))
          ∂timeGrid K s t x := by
  induction n generalizing s x with
  | zero =>
    have hm : Measurable (fun (p : Fin 2 → S) (i : Fin 1) => p i.castSucc) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
    have hLeft : Measurable (fun p : Fin (2) → S =>
        F (fun i => p i.castSucc) * g (p (Fin.last (1)))) :=
      (hF.comp hm).mul (hg.comp (measurable_pi_apply _))
    have hRight : Measurable (fun p : Fin (2) → S =>
        F (fun i => p i.castSucc) * ∫⁻ y, g y ∂
          K (t (Fin.last (1)) - t (Fin.last (0)).castSucc) (p (Fin.last (0)).castSucc)) :=
      (hF.comp hm).mul ((hg.lintegral_kernel (κ := K _)).comp (measurable_pi_apply _))
    rw [lintegral_timeGrid_cons K s t x hLeft, lintegral_timeGrid_cons K s t x hRight]
    apply lintegral_congr
    intro y
    have h0 (q : Fin 1 → S) (i : Fin 1) : Fin.cons (α := fun _ => S) y q i.castSucc = y := by
      have : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    simp_rw [h0]
    change (∫⁻ q : Fin 1 → S, F (fun _ => y) * g (q 0) ∂timeGrid K (t 0) (Fin.tail t) y) =
      ∫⁻ q : Fin 1 → S, F (fun _ => y) *
        (∫⁻ z, g z ∂K (t 1 - t 0) y) ∂timeGrid K (t 0) (Fin.tail t) y
    have hEval : Measurable (fun q : Fin 1 → S => q 0) := measurable_pi_apply 0
    have hGe : Measurable (fun q : Fin 1 → S => g (q 0)) := hg.comp hEval
    rw [lintegral_const_mul _ hGe, lintegral_const, measure_univ, mul_one]
    congr 1
    rw [← lintegral_map hg hEval, ← Kernel.map_apply _ hEval, timeGrid_map_first]; rfl
  | succ n ih =>
    have hm : Measurable (fun (p : Fin (n + 3) → S) (i : Fin (n + 2)) => p i.castSucc) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
    have hLeft : Measurable (fun p : Fin (n + 3) → S =>
        F (fun i => p i.castSucc) * g (p (Fin.last (n + 2)))) :=
      (hF.comp hm).mul (hg.comp (measurable_pi_apply _))
    have hRight : Measurable (fun p : Fin (n + 3) → S =>
        F (fun i => p i.castSucc) * ∫⁻ y, g y ∂
          K (t (Fin.last (n + 2)) - t (Fin.last (n + 1)).castSucc)
            (p (Fin.last (n + 1)).castSucc)) :=
      (hF.comp hm).mul ((hg.lintegral_kernel (κ := K _)).comp (measurable_pi_apply _))
    rw [lintegral_timeGrid_cons K s t x hLeft, lintegral_timeGrid_cons K s t x hRight]
    apply lintegral_congr
    intro y
    let F' (q : Fin (n + 1) → S) := F (Fin.cons (α := fun _ => S) y q)
    have hm' : Measurable (fun q : Fin (n + 1) → S => Fin.cons (α := fun _ => S) y q) :=
      (measurable_timeGrid_cons (n + 1)).comp (measurable_const.prodMk measurable_id)
    have he (p : Fin (n + 2) → S) :
        (fun i : Fin (n + 2) => Fin.cons (α := fun _ => S) y p i.castSucc) =
          Fin.cons (α := fun _ => S) y (fun i : Fin (n + 1) => p i.castSucc) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    simp_rw [he]
    change (∫⁻ p, F' (fun i => p i.castSucc) * g (p (Fin.last (n + 1))) ∂
      timeGrid K (t 0) (Fin.tail t) y) =
      ∫⁻ p, F' (fun i => p i.castSucc) *
        (∫⁻ z, g z ∂K (Fin.tail t (Fin.last (n + 1)) -
          Fin.tail t (Fin.last n).castSucc) (p (Fin.last n).castSucc)) ∂
          timeGrid K (t 0) (Fin.tail t) y
    exact ih (s := t 0) (t := Fin.tail t) (x := y) (F := F') (hF.comp hm')

theorem lintegral_timeGrid_martingale_test {g : S → ℝ≥0∞} (hg : Measurable g)
    (hKg : ∀ t x, ∫⁻ y, g y ∂K t x = g x)
    {n : ℕ} (s : ℝ≥0) (t : Fin (n + 2) → ℝ≥0) (x : S)
    {F : (Fin (n + 1) → S) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (fun i => p i.castSucc) * g (p (Fin.last (n + 1))) ∂timeGrid K s t x) =
      ∫⁻ p, F (fun i => p i.castSucc) * g (p (Fin.last n).castSucc) ∂timeGrid K s t x := by
  simpa only [hKg] using lintegral_timeGrid_transition_test K hg s t x hF

end Rhone.Probability
