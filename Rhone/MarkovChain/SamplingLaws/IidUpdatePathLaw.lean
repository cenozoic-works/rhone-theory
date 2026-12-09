/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.PathPrefixComparison
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.Probability.ProcessConstruction.NatClockHeadTail
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite-chain paths from independent random updates -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory ProbabilityTheory

variable {S U : Type*}

def iidUpdateTrace (update : S → U → S) (x : S) (noise : ℕ → U) : ℕ → S
  | 0 => x
  | n + 1 => update (iidUpdateTrace update x noise n) (noise n)

theorem iidUpdateTrace_succ (update : S → U → S) (x : S) (noise : ℕ → U) (n : ℕ) :
    iidUpdateTrace update x noise (n + 1) =
      iidUpdateTrace update (update x (noise 0)) (fun j => noise (j + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iidUpdateTrace, ih, iidUpdateTrace]

variable [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace U]

theorem measurable_iidUpdateTrace (update : S → U → S)
    (hu : ∀ s, Measurable (update s)) (x : S) :
    Measurable (iidUpdateTrace update x) := by
  have hU : Measurable (fun p : S × U => update p.1 p.2) :=
    measurable_from_prod_countable_right hu
  have hEval : ∀ n, Measurable (fun w => iidUpdateTrace update x w n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact hU.comp (ih.prodMk (measurable_pi_apply n))
  exact Measurable.of_eval hEval

variable [Fintype S] (C : FinChain S)

theorem integral_iidUpdateTrace_prefix (noise : Measure U) [IsProbabilityMeasure noise]
    (update : S → U → S) (hu : ∀ s, Measurable (update s))
    (hRow : ∀ s, noise.map (update s) = C.kernel s)
    (n : ℕ) (f : (Fin n → S) → ℝ) (x : S) :
    (∫ w, f (fun i : Fin n => iidUpdateTrace update x w i.val)
      ∂Measure.infinitePi (fun _ : ℕ => noise)) = C.pathPrefix n f x := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ => noise)
  induction n generalizing x with
  | zero =>
    have he (w : ℕ → U) : (fun i : Fin 0 => iidUpdateTrace update x w i.val) = Fin.elim0 :=
      funext fun i => i.elim0
    simp [pathPrefix, he]
  | succ n ih =>
    let g (p : U × (ℕ → U)) := f (Fin.cons x
      (fun i : Fin n => iidUpdateTrace update (update x p.1) p.2 i.val))
    have hTrace : Measurable (fun p : S × (ℕ → U) =>
        fun i : Fin n => iidUpdateTrace update p.1 p.2 i.val) := by
      apply measurable_from_prod_countable_right
      intro s
      exact Measurable.of_eval fun i =>
        (measurable_pi_apply i.val).comp (measurable_iidUpdateTrace update hu s)
    have hCons : Measurable (fun w : Fin n → S => (Fin.cons x w : Fin (n + 1) → S)) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin n → S => x))
      · simpa only [Fin.cons_succ] using (measurable_pi_apply (X := fun _ : Fin n => S) j)
    have hG : Measurable g :=
      Measurable.of_discrete.comp (hCons.comp (hTrace.comp
        (((hu x).comp measurable_fst).prodMk measurable_snd)))
    obtain ⟨K, hK⟩ := Finite.exists_le fun q : Fin (n + 1) → S => ‖f q‖
    have hGi : Integrable g (noise.prod P) :=
      Integrable.of_bound hG.aestronglyMeasurable K (ae_of_all _ fun _ => hK _)
    have he (w : ℕ → U) :
        (fun i : Fin (n + 1) => iidUpdateTrace update x w i.val) =
          Fin.cons x (fun i : Fin n =>
            iidUpdateTrace update (update x (w 0)) (fun j => w (j + 1)) i.val) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simpa only [Fin.val_succ, Fin.cons_succ] using iidUpdateTrace_succ update x w j.val
    have hHead := Rhone.Probability.measurePreserving_natHeadTail_infinitePi noise
    have hPost : (∫ p, g p ∂noise.prod P) =
        ∫ u, C.pathPrefix n (fun v => f (Fin.cons x v)) (update x u) ∂noise := by
      rw [integral_prod _ hGi]
      apply integral_congr_ae
      exact ae_of_all _ fun u => ih (fun v => f (Fin.cons x v)) (update x u)
    calc
      _ = ∫ w, g (w 0, fun j => w (j + 1)) ∂P :=
        integral_congr_ae (ae_of_all _ fun w => congrArg f (he w))
      _ = ∫ p, g p ∂noise.prod P := by
        rw [← hHead.map_eq, integral_map hHead.measurable.aemeasurable hG.aestronglyMeasurable]
      _ = _ := by
        have hMeas : Measurable (C.pathPrefix n (fun v => f (Fin.cons x v))) :=
          Measurable.of_discrete
        rw [hPost, ← integral_map (hu x).aemeasurable hMeas.aestronglyMeasurable, hRow x,
          C.integral_kernel, pathPrefix]

theorem map_iidUpdateTrace_eq_pathLaw (noise : Measure U) [IsProbabilityMeasure noise]
    (update : S → U → S) (hu : ∀ s, Measurable (update s))
    (hRow : ∀ s, noise.map (update s) = C.kernel s) (x : S) :
    (Measure.infinitePi (fun _ : ℕ => noise)).map (iidUpdateTrace update x) = C.pathLaw x := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ => noise)
  have hTrace := measurable_iidUpdateTrace update hu x
  have : IsProbabilityMeasure (P.map (iidUpdateTrace update x)) :=
    (Measure.isProbabilityMeasure_map_iff hTrace.aemeasurable).2 inferInstance
  refine Rhone.MarkovChain.measure_ext_of_cylinder fun n z => ?_
  let E : Set (Fin (n + 1) → S) := {fun i => z i.val}
  let F : Set (ℕ → S) := {w | ∀ i ≤ n, w i = z i}
  let f : (Fin (n + 1) → S) → ℝ := E.indicator (fun _ => 1)
  let pre (w : ℕ → S) (i : Fin (n + 1)) := w i.val
  have hMeas : Measurable pre := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hF : pre ⁻¹' E = F := by
    ext w
    constructor
    · intro hw i hi
      exact congrFun hw (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1))
    · intro hw
      exact funext fun i => hw i.val (Nat.le_of_lt_succ i.isLt)
  have he : f ∘ pre = F.indicator (fun _ => (1 : ℝ)) := by
    rw [← hF]
    rfl
  have hMeasF : MeasurableSet F := hF ▸ hMeas (measurableSet_singleton _)
  have hInt := (C.integral_iidUpdateTrace_prefix noise update hu hRow (n + 1) f x).trans
    (C.integral_pathPrefix (n + 1) f x).symm
  change (∫ w, (f ∘ pre) (iidUpdateTrace update x w) ∂P) =
    ∫ w, (f ∘ pre) w ∂C.pathLaw x at hInt
  rw [← integral_map hTrace.aemeasurable
      ((Measurable.of_discrete (f := f)).comp hMeas).aestronglyMeasurable,
    he, integral_indicator_const (1 : ℝ) hMeasF, integral_indicator_const (1 : ℝ) hMeasF] at hInt
  simp only [smul_eq_mul, mul_one] at hInt
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hInt

end Rhone.MarkovChain.FinChain
