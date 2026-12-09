/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.PathProductComparison

/-! # Occupation-weighted comparison of arbitrary finite-prefix tests -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Finset MeasureTheory ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S] (C D : FinChain S)

omit [DecidableEq S] in
noncomputable def pathPrefix : (N : ℕ) → ((Fin N → S) → ℝ) → S → ℝ
  | 0, f, _ => f Fin.elim0
  | N + 1, f, x => C.expect (pathPrefix N (fun w => f (Fin.cons x w))) x

omit [DecidableEq S] in
theorem pathPrefix_mem_Icc (N : ℕ) (f : (Fin N → S) → ℝ)
    (hf : ∀ w, f w ∈ Set.Icc 0 1) (x : S) :
    C.pathPrefix N f x ∈ Set.Icc 0 1 := by
  classical
  induction N generalizing x with
  | zero => exact hf _
  | succ N ih =>
    change C.expect (C.pathPrefix N (fun w => f (Fin.cons x w))) x ∈ Set.Icc 0 1
    have h₀ : 0 ≤ C.expectN 1 (C.pathPrefix N (fun w => f (Fin.cons x w))) x :=
      C.expectN_nonneg 1 (fun y => (ih _ (fun w => hf (Fin.cons x w)) y).1) x
    have h₁ := C.expectN_mono 1 (g := fun _ => 1)
      (fun y => (ih _ (fun w => hf (Fin.cons x w)) y).2) x
    rw [C.expectN_const, C.expectN_one] at h₁
    exact ⟨by simpa only [C.expectN_one] using h₀, h₁⟩

theorem abs_pathPrefix_sub_le_occupation
    (R : S → S → Prop) (hR : ∀ x, R x x)
    (hd : ∀ f x y, R x y → D.expect f x = D.expect f y) (e : S → ℝ)
    (hLocal : ∀ f, (∀ x y, R x y → f x = f y) → (∀ x, f x ∈ Set.Icc 0 1) →
      ∀ x, |C.expect f x - D.expect f x| ≤ e x)
    (N : ℕ) (f : (Fin N → S) → ℝ)
    (hf : ∀ u v, (∀ i, R (u i) (v i)) → f u = f v)
    (hb : ∀ w, f w ∈ Set.Icc 0 1) (x : S) :
    |C.pathPrefix N f x - D.pathPrefix N f x| ≤ ∑ t ∈ range N, C.expectN t e x := by
  have hPath (n : ℕ) (g : (Fin n → S) → ℝ)
      (hg : ∀ u v, (∀ i, R (u i) (v i)) → g u = g v) (u v : S) (huv : R u v) :
      D.pathPrefix n g u = D.pathPrefix n g v := by
    cases n with
    | zero => rfl
    | succ n =>
      have hHead : (fun w => g (Fin.cons u w)) = fun w => g (Fin.cons v w) := by
        funext w
        apply hg
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using huv
        · simpa only [Fin.cons_succ] using hR (w j)
      change D.expect (D.pathPrefix n (fun w => g (Fin.cons u w))) u =
        D.expect (D.pathPrefix n (fun w => g (Fin.cons v w))) v
      rw [hHead]
      exact hd _ _ _ huv
  induction N generalizing x with
  | zero => simp [pathPrefix]
  | succ N ih =>
    let g (w : Fin N → S) := f (Fin.cons x w)
    have hg (u v : Fin N → S) (h : ∀ i, R (u i) (v i)) : g u = g v := by
      apply hf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hR x
      · simpa only [Fin.cons_succ] using h j
    let F := C.pathPrefix N g
    let G := D.pathPrefix N g
    let E (y : S) := ∑ t ∈ range N, C.expectN t e y
    change |C.expect F x - D.expect G x| ≤ _
    calc
      _ ≤ |C.expect F x - C.expect G x| + |C.expect G x - D.expect G x| := abs_sub_le _ _ _
      _ ≤ C.expect E x + e x :=
        add_le_add
          (C.abs_expect_sub_le_expect F G E (fun y => ih g hg (fun w => hb (Fin.cons x w)) y) x)
          (hLocal G (hPath N g hg) (D.pathPrefix_mem_Icc N g (fun w => hb (Fin.cons x w))) x)
      _ = _ := by rw [add_comm, C.expect_occupation_succ]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [DecidableEq S] in
theorem integral_pathPrefix (N : ℕ) (f : (Fin N → S) → ℝ) (x : S) :
    ∫ ω, f (fun i : Fin N => ω i.val) ∂C.pathLaw x = C.pathPrefix N f x := by
  classical
  induction N generalizing x with
  | zero =>
    have he (w : ℕ → S) : (fun i : Fin 0 => w i.val) = Fin.elim0 := funext (fun i => i.elim0)
    simp [pathPrefix, he]
  | succ N ih =>
    let g (ω' : ℕ → S) := f (Fin.cons x (fun i : Fin N => ω' i.val))
    have hG : Measurable g :=
      Measurable.of_discrete.comp
        (Measurable.of_eval fun i => Fin.cases measurable_const
          (fun j => measurable_pi_apply j.val) i)
    obtain ⟨K, hK⟩ := Finite.exists_le fun w : Fin (N + 1) → S => ‖f w‖
    have hGi (μ : Measure (ℕ → S)) [IsFiniteMeasure μ] : Integrable g μ :=
      Integrable.of_bound hG.aestronglyMeasurable K (ae_of_all _ fun _ => hK _)
    have hEq : (fun ω => f (fun i : Fin (N + 1) => ω i.val)) =ᵐ[C.pathLaw x]
        (fun ω => g (fun j => ω (1 + j))) := by
      filter_upwards [C.ae_eval_zero x] with w hw
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.val_zero, Fin.cons_zero] using hw
      · simp only [Fin.val_succ, Fin.cons_succ, Nat.add_comm]
    have hMap : (C.pathLaw x).map (fun ω j => ω (1 + j)) =
        (C.toProcess.traj ∘ₖ C.kernel) x := by
      rw [Kernel.comp_apply]
      exact C.map_shift_one x
    rw [integral_congr_ae hEq, ← integral_map (DiscreteProcess.measurable_shift 1).aemeasurable
      hG.aestronglyMeasurable, hMap, Kernel.integral_comp (hGi _)]
    have hInner (y : S) : (∫ w, g w ∂C.toProcess.traj y) =
        C.pathPrefix N (fun v => f (Fin.cons x v)) y :=
      ih (fun v => f (Fin.cons x v)) y
    simp_rw [hInner, C.integral_kernel, pathPrefix]

end Rhone.MarkovChain.FinChain
