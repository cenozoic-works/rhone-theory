/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Kernel.KernelTimeGrid
public import Rhone.Probability.ProcessConstruction.CompactProjectiveExtension
public import Mathlib.Data.Finset.Sort

/-! # Finite observation laws of a Markov kernel semigroup -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Rhone.Probability

variable {S : Type*} [MeasurableSpace S]
variable (K : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (K h)]
variable (hK : ∀ s t, K (s + t) = K t ∘ₖ K s)

include hK in
theorem timeGrid_map_strictMono {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (s : ℝ≥0) (t : Fin n → ℝ≥0) (ht : Monotone t) (hs : ∀ i, s ≤ t i) :
    (timeGrid K s t).map (fun (y : Fin n → S) i => y (f i)) =
      timeGrid K s (fun i => t (f i)) := by
  classical
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f hf.injective
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    have he : f = id := hf.eq_id
    simp [he]
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst m
      have he : f = id := hf.eq_id
      simp [he]
    have hj : ∃ j : Fin (n + 1), ∀ i, f i ≠ j := by
      by_contra h
      push Not at h
      have hc := Fintype.card_le_of_surjective f h
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨j, hj⟩ := hj
    have hchoose (i : Fin m) : ∃ z : Fin n, j.succAbove z = f i :=
      Fin.exists_succAbove_eq (hj i)
    let g : Fin m → Fin n := fun i => Classical.choose (hchoose i)
    have hg (i : Fin m) : j.succAbove (g i) = f i := Classical.choose_spec (hchoose i)
    have hgm : StrictMono g := by
      intro a b hab
      apply (Fin.strictMono_succAbove j).lt_iff_lt.mp
      rw [hg, hg]
      exact hf hab
    have hmg : Measurable (fun (y : Fin n → S) i => y (g i)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (g i)
    have he : (fun (y : Fin (n + 1) → S) i => y (f i)) =
        (fun (y : Fin n → S) i => y (g i)) ∘ Fin.removeNth j := by
      funext y i
      change y (f i) = y (j.succAbove (g i))
      rw [hg]
    rw [he, Kernel.map_comp_right _ (measurable_removeNth j) hmg,
      timeGrid_map_removeNth K hK s t ht hs j,
      ih g hgm (Fin.removeNth j t) (ht.comp (Fin.strictMono_succAbove j).monotone)
        (fun i => hs _) (by omega)]
    congr 1
    funext i
    change t (j.succAbove (g i)) = t (f i)
    rw [hg]

noncomputable def kernelFiniteTimeLaw (x : S) (J : Finset ℝ≥0) : Measure (J → S) :=
  (timeGrid K 0 (fun i => (J.orderIsoOfFin rfl i : ℝ≥0)) x).map
    (fun p j => p ((J.orderIsoOfFin rfl).symm j))

theorem isProbabilityMeasure_kernelFiniteTimeLaw (x : S) (J : Finset ℝ≥0) :
    IsProbabilityMeasure (kernelFiniteTimeLaw K x J) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr
      (fun j => measurable_pi_apply ((J.orderIsoOfFin rfl).symm j))).aemeasurable).mpr
      inferInstance

include hK in
theorem kernelFiniteTimeLaw_projective (x : S) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 => S) (kernelFiniteTimeLaw K x) := by
  intro J I hIJ
  let a := I.orderIsoOfFin rfl
  let b := J.orderIsoOfFin rfl
  let inc (i : I) : J := ⟨i.1, hIJ i.2⟩
  let f (i : Fin I.card) : Fin J.card := b.symm (inc (a i))
  have hf : StrictMono f := by
    intro i j hij
    apply b.symm.strictMono
    exact a.strictMono hij
  let t (j : Fin J.card) : ℝ≥0 := b j
  have ht : Monotone t := fun _ _ h => b.monotone h
  have ht' : (fun i => (a i : ℝ≥0)) = t ∘ f := by
    funext i
    simp [t, f, inc]
  have hg : Measurable (fun (p : Fin J.card → S) i => p (f i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (f i)
  have hm : (timeGrid K 0 t x).map (fun (p : Fin J.card → S) i => p (f i)) =
      timeGrid K 0 (t ∘ f) x := by
    have he := congrArg (fun P : Kernel S (Fin I.card → S) => P x)
      (timeGrid_map_strictMono K hK f hf 0 t ht (fun _ => by positivity))
    rw [Kernel.map_apply _ hg] at he
    exact he
  have ha : Measurable (fun (p : Fin I.card → S) i => p (a.symm i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (a.symm i)
  have hb : Measurable (fun (p : Fin J.card → S) j => p (b.symm j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (b.symm j)
  change (timeGrid K 0 (fun i => (a i : ℝ≥0)) x).map (fun p i => p (a.symm i)) =
    ((timeGrid K 0 t x).map (fun p j => p (b.symm j))).map
      (Finset.restrict₂ (π := fun _ : ℝ≥0 => S) hIJ)
  have hr : Measurable (Finset.restrict₂ (π := fun _ : ℝ≥0 => S) hIJ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (inc i)
  rw [ht', ← hm, Measure.map_map ha hg, Measure.map_map hr hb]
  congr 1
  funext p i
  change p (b.symm (inc (a (a.symm i)))) = p (b.symm (inc i))
  rw [a.apply_symm_apply]

section CompactState

variable [Nonempty S] [MetricSpace S] [CompactSpace S] [BorelSpace S]

include hK in
theorem existsUnique_kernelCoordinateLaw (x : S) :
    ∃! L : Measure (ℝ≥0 → S),
      IsProjectiveLimit (α := fun _ : ℝ≥0 => S) L (kernelFiniteTimeLaw K x) := by
  let _ (J : Finset ℝ≥0) : IsProbabilityMeasure (kernelFiniteTimeLaw K x J) :=
    isProbabilityMeasure_kernelFiniteTimeLaw K x J
  exact exists_projectiveLimit_of_compactState _ (kernelFiniteTimeLaw_projective K hK x)

end CompactState

theorem timeGrid_map_first {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) :
    (timeGrid K s t).map (fun p => p 0) = K (t 0 - s) := by
  rw [timeGrid, Kernel.map_comp, ← Kernel.map_comp_right _
    (measurable_timeGrid_cons n) (measurable_pi_apply 0)]
  have he : ((fun p : Fin (n + 1) → S => p 0) ∘
      (fun p : S × (Fin n → S) => Fin.cons (α := fun _ => S) p.1 p.2)) = Prod.fst := rfl
  rw [he, ← Kernel.fst_eq, Kernel.fst_prod, Kernel.id_comp]

omit [∀ h, IsMarkovKernel (K h)] in
theorem kernelFiniteTimeLaw_eq_card (x : S) (J : Finset ℝ≥0) {n : ℕ} (h : J.card = n) :
    kernelFiniteTimeLaw K x J =
      (timeGrid K 0 (fun i => (J.orderIsoOfFin h i : ℝ≥0)) x).map
        (fun p j => p ((J.orderIsoOfFin h).symm j)) := by
  subst n
  rfl

theorem kernelFiniteTimeLaw_map_singleton (x : S) (t : ℝ≥0) :
    (kernelFiniteTimeLaw K x {t}).map (fun p => p ⟨t, mem_singleton_self t⟩) = K t x := by
  let J : Finset ℝ≥0 := {t}
  let a := J.orderIsoOfFin (card_singleton t)
  let T (i : Fin 1) : ℝ≥0 := a i
  let j : J := ⟨t, mem_singleton_self t⟩
  have ht : T 0 = t := mem_singleton.mp (a 0).property
  change (kernelFiniteTimeLaw K x J).map (fun p => p j) = _
  rw [kernelFiniteTimeLaw_eq_card K x J (card_singleton t)]
  change Measure.map (fun p : J → S => p j)
    ((timeGrid K 0 T x).map (fun p i => p (a.symm i))) = _
  have ha : Measurable (fun (p : Fin 1 → S) (i : J) => p (a.symm i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (a.symm i)
  rw [Measure.map_map (measurable_pi_apply j) ha]
  have he : (fun (p : J → S) => p j) ∘ (fun (p : Fin 1 → S) i => p (a.symm i)) =
      (fun p => p 0) := by
    funext p
    change p (a.symm j) = p 0
    rw [Fin.eq_zero (a.symm j)]
  rw [he, ← Kernel.map_apply _ (measurable_pi_apply 0), timeGrid_map_first, ht, tsub_zero]

theorem kernelCoordinateLaw_map_eval (x : S) {L : Measure (ℝ≥0 → S)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => S) L (kernelFiniteTimeLaw K x))
    (t : ℝ≥0) : L.map (fun ω => ω t) = K t x := by
  let J : Finset ℝ≥0 := {t}
  let j : J := ⟨t, mem_singleton_self t⟩
  have h := congrArg (fun N : Measure (J → S) => N.map (fun p => p j)) (hL J)
  have hr : Measurable (J.restrict : (ℝ≥0 → S) → J → S) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  rw [Measure.map_map (measurable_pi_apply j) hr] at h
  exact h.trans (kernelFiniteTimeLaw_map_singleton K x t)

end Rhone.Probability
