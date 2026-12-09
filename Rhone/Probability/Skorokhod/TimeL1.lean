/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.ObservationIntegral
public import Rhone.Probability.WeakConvergence.WeakApproximationTransfer
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

/-! # Coding compact finite-state paths in time L1 -/

@[expose] public section

namespace Rhone.MarkovChain

noncomputable section

open Filter MeasureTheory Topology External.RandomTrees.Skorokhod
open scoped ENNReal

variable {T : ℝ} {S : Type*} [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

variable (hT : 0 ≤ T) (κ : Measure (Set.Icc (0 : ℝ) T)) [IsFiniteMeasure κ]
local instance : MeasurableSpace (Lp ℝ 1 κ) := borel _
local instance : BorelSpace (Lp ℝ 1 κ) := ⟨rfl⟩

variable (g : S → ℝ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C)

include hT hC in
theorem integrable_pathTimeCode (p : D T S) :
    Integrable (fun t : (Set.Icc (0 : ℝ) T) => g (p t)) κ := by
  have hg : Measurable g := Measurable.of_discrete
  have hpair : Measurable (fun t : Set.Icc (0 : ℝ) T => (p, t)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (fun t : Set.Icc (0 : ℝ) T => g (p t)) :=
    hg.comp ((measurable_skorokhod_jointEval_finite hT).comp hpair)
  exact (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun _ => hC _)

noncomputable def pathTimeL1 (p : D T S) : Lp ℝ 1 κ :=
  (integrable_pathTimeCode hT κ g C hC p).toL1 (fun t : (Set.Icc (0 : ℝ) T) => g (p t))

omit [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)] in
include hC in
theorem integrable_dyadicTimeCode (n : ℕ)
    (z : Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1) → S) :
    Integrable (fun t => g (z (dyadicTimeIndex n t))) κ := by
  have hm : Measurable (fun i => g (z i)) := Measurable.of_discrete
  exact (integrable_const C).mono' (hm.comp (measurable_dyadicTimeIndex n)).aestronglyMeasurable
    (.of_forall fun _ => hC _)

noncomputable def dyadicCodeL1 (n : ℕ)
    (z : Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1) → S) : Lp ℝ 1 κ :=
  (integrable_dyadicTimeCode κ g C hC n z).toL1 (fun t => g (z (dyadicTimeIndex n t)))

noncomputable def pathTimeL1Approx (n : ℕ) (p : D T S) : Lp ℝ 1 κ :=
  dyadicCodeL1 κ g C hC n (fun i => p (dyadicGridTime hT n i))

theorem measurable_pathTimeL1Approx (n : ℕ) :
    Measurable (pathTimeL1Approx hT κ g C hC n) := by
  have hg : Measurable (dyadicCodeL1 κ g C hC n) := Measurable.of_discrete
  exact hg.comp (Measurable.of_eval fun i => measurable_skorokhod_eval_finite _)

omit [IsFiniteMeasure κ] in
private theorem integral_dist_eq_dist_toL1 {f q : (Set.Icc (0 : ℝ) T) → ℝ}
    (hf : Integrable f κ) (hq : Integrable q κ) :
    dist (hf.toL1 f) (hq.toL1 q) = ∫ t, dist (f t) (q t) ∂κ := by
  rw [dist_edist, Integrable.edist_toL1_toL1]
  change (∫⁻ t, edist (f t) (q t) ∂κ).toReal = _
  simp_rw [edist_dist]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => dist_nonneg)]
  exact hf.aestronglyMeasurable.dist hq.aestronglyMeasurable

theorem pathTimeL1_dist_approx (p : D T S) (n : ℕ) :
    dist (pathTimeL1 hT κ g C hC p) (pathTimeL1Approx hT κ g C hC n p) =
      ∫ t : Set.Icc (0 : ℝ) T,
        dist (g (p t)) (g (p (dyadicGridTime hT n (dyadicTimeIndex n t)))) ∂κ := by
  exact integral_dist_eq_dist_toL1 κ (integrable_pathTimeCode hT κ g C hC p)
    (integrable_dyadicTimeCode κ g C hC n (fun i => p (dyadicGridTime hT n i)))

omit [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)] in
private theorem tendsto_pathTimeCode (p : D T S) (t : (Set.Icc (0 : ℝ) T)) :
    Tendsto (fun n => g (p (dyadicGridTime hT n (dyadicTimeIndex n t)))) atTop
      (𝓝 (g (p t))) := by
  have hr := (External.RandomTrees.Skorokhod.isCadlag p).isRightContinuous t
  have ht := (continuousWithinAt_Ioi_iff_Ici.mp hr).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicGridTime_index hT t,
      .of_forall fun n => dyadicGridTime_index_le hT n t⟩)
  exact (continuous_of_discreteTopology.tendsto _).comp ht

theorem tendsto_pathTimeL1Approx (p : D T S) :
    Tendsto (fun n => pathTimeL1Approx hT κ g C hC n p) atTop
      (𝓝 (pathTimeL1 hT κ g C hC p)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  rw [show (fun n => dist (pathTimeL1Approx hT κ g C hC n p) (pathTimeL1 hT κ g C hC p)) =
    (fun n => ∫ t : Set.Icc (0 : ℝ) T,
        dist (g (p t)) (g (p (dyadicGridTime hT n (dyadicTimeIndex n t)))) ∂κ)
    by funext n; rw [dist_comm, pathTimeL1_dist_approx]]
  have hlim (t : (Set.Icc (0 : ℝ) T)) : Tendsto
      (fun n => dist (g (p t)) (g (p (dyadicGridTime hT n (dyadicTimeIndex n t))))) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := g (p t))).dist (tendsto_pathTimeCode hT g p t)
  have h := tendsto_integral_of_dominated_convergence (fun _ : (Set.Icc (0 : ℝ) T) => 2 * C)
    (fun n => (integrable_pathTimeCode hT κ g C hC p).aestronglyMeasurable.dist
      (integrable_dyadicTimeCode κ g C hC n (fun i =>
        p (dyadicGridTime hT n i))).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun t => by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact (dist_le_norm_add_norm _ _).trans (by
        linarith [hC (p t), hC (p (dyadicGridTime hT n (dyadicTimeIndex n t)))]))
    (.of_forall hlim)
  simpa only [integral_zero] using h

theorem measurable_pathTimeL1 : Measurable (pathTimeL1 hT κ g C hC) :=
  measurable_of_tendsto_metrizable (measurable_pathTimeL1Approx hT κ g C hC)
    (tendsto_pi_nhds.mpr (tendsto_pathTimeL1Approx hT κ g C hC))

theorem pathTimeL1_injective
    (hg : Function.Injective g)
    (hκtop : 0 < κ {⟨T, hT, le_rfl⟩})
    (hκright : ∀ t : Set.Icc (0 : ℝ) T, (t : ℝ) < T → ∀ δ : ℝ, 0 < δ →
      0 < κ (Metric.ball t δ ∩ Set.Ioi t)) :
    Function.Injective (pathTimeL1 hT κ g C hC) := by
  intro p q hpq
  have hae := (Integrable.toL1_eq_toL1_iff
    (fun t => g (p t)) (fun t => g (q t))
    (integrable_pathTimeCode hT κ g C hC p) (integrable_pathTimeCode hT κ g C hC q)).1 hpq
  have hz : κ {b | p b ≠ q b} = 0 := ae_iff.1 (hae.mono fun _ hb => hg hb)
  apply External.RandomTrees.Skorokhod.ext
  intro t
  by_contra hne
  by_cases ht : (t : ℝ) = T
  · have he : t = ⟨T, hT, le_rfl⟩ := Subtype.ext ht
    have hsub : {t} ⊆ {b | p b ≠ q b} := by rintro b rfl; exact hne
    have hpos : 0 < κ {t} := he ▸ hκtop
    exact (not_le_of_gt hpos) ((measure_mono hsub).trans_eq hz)
  · have hlocal (f : D T S) : ∀ᶠ b in 𝓝[Set.Ioi t] t, f b = f t := by
      have h := ((External.RandomTrees.Skorokhod.isCadlag f).isRightContinuous t).tendsto
      rw [nhds_discrete S, tendsto_pure] at h
      exact h
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.1 ((hlocal p).and (hlocal q))
    have hs : Metric.ball t δ ∩ Set.Ioi t ⊆ {b | p b ≠ q b} := by
      intro b hb he
      obtain ⟨hp, hq⟩ := hnear hb
      exact hne (hp.symm.trans (he.trans hq))
    exact (not_le_of_gt (hκright t (lt_of_le_of_ne t.property.2 ht) δ hδ))
      ((measure_mono hs).trans_eq hz)

theorem tendsto_pathTimeL1_of_orderedFDD
    (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i}))) :
    Tendsto (fun N => (μ N).map (pathTimeL1 hT κ g C hC)) atTop
      (𝓝 (ν.map (pathTimeL1 hT κ g C hC))) := by
  let F := pathTimeL1 hT κ g C hC
  let G := pathTimeL1Approx hT κ g C hC
  have hF : Measurable F := measurable_pathTimeL1 hT κ g C hC
  have hG (j : ℕ) : Measurable (G j) := measurable_pathTimeL1Approx hT κ g C hC j
  have hGconv (j : ℕ) : Tendsto (fun N => (μ N).map (G j)) atTop (𝓝 (ν.map (G j))) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    intro f
    have he (P : ProbabilityMeasure (D T S)) :
        (∫ y, f y ∂(P.map (G j)).toMeasure) = ∫ p, f (G j p) ∂P.toMeasure :=
      integral_map (hG j).aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp_rw [he]
    exact tendsto_integral_pathObservationScore μ ν hfdd (dyadicGridTime hT j)
      (fun z => f (dyadicCodeL1 κ g C hC j z))
  let q (j : ℕ) (t : Set.Icc (0 : ℝ) T) := dyadicGridTime hT j (dyadicTimeIndex j t)
  have hq (j : ℕ) : Measurable (q j) :=
    (Measurable.of_discrete (f := dyadicGridTime hT j)).comp (measurable_dyadicTimeIndex j)
  have hB (x y : S) : dist (g x) (g y) ≤ 2 * C :=
    (dist_le_norm_add_norm _ _).trans (by linarith [hC x, hC y])
  let d (j : ℕ) (p : D T S) := dist (F p) (G j p)
  have hcore (j : ℕ) : Measurable (fun z : D T S × Set.Icc (0 : ℝ) T =>
      dist (g (z.1 z.2)) (g (z.1 (q j z.2)))) := by
    have hg : Measurable g := Measurable.of_discrete
    have he := measurable_skorokhod_jointEval_finite (S := S) hT
    exact (hg.comp he).dist
      (hg.comp (he.comp (measurable_fst.prodMk ((hq j).comp measurable_snd))))
  have hd (j : ℕ) : Measurable (d j) := by
    simp_rw [d, F, G, pathTimeL1_dist_approx]
    exact (hcore j).stronglyMeasurable.integral_prod_right'.measurable
  have hScore (j : ℕ) (p : D T S) :
      Integrable (fun t : Set.Icc (0 : ℝ) T => dist (g (p t)) (g (p (q j t)))) κ := by
    have hi := (integrable_pathTimeCode hT κ g C hC p).sub
      (integrable_dyadicTimeCode κ g C hC j (fun i => p (dyadicGridTime hT j i)))
    simpa only [dist_eq_norm, Pi.sub_apply] using hi.norm
  have hC' (j : ℕ) (p : D T S) : ‖d j p‖ ≤ 2 * C * κ.real Set.univ := by
    rw [Real.norm_of_nonneg dist_nonneg]
    change dist (pathTimeL1 hT κ g C hC p) (pathTimeL1Approx hT κ g C hC j p) ≤ _
    rw [pathTimeL1_dist_approx]
    calc
      _ ≤ ∫ _ : Set.Icc (0 : ℝ) T, 2 * C ∂κ :=
        integral_mono (hScore j p) (integrable_const _) (fun t => hB (p t) (p (q j t)))
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hint (j : ℕ) (p : ProbabilityMeasure (D T S)) : Integrable (d j) p.toMeasure :=
    (integrable_const (μ := p.toMeasure) (2 * C * κ.real Set.univ)).mono'
      (hd j).aestronglyMeasurable (.of_forall (hC' j))
  have hDlim : Tendsto (fun j => ∫ p, d j p ∂ν.toMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
      (fun _ : D T S => 2 * C * κ.real Set.univ)
      (fun j => (hd j).aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall (hC' j))
      (.of_forall fun p => by
        have hp := tendsto_iff_dist_tendsto_zero.1 (tendsto_pathTimeL1Approx hT κ g C hC p)
        simpa only [d, dist_comm] using hp)
    simpa only [integral_zero] using h
  have hD (j : ℕ) : Tendsto (fun N => ∫ p, d j p ∂(μ N).toMeasure) atTop
      (𝓝 (∫ p, d j p ∂ν.toMeasure)) := by
    let sched (t : Set.Icc (0 : ℝ) T) : Fin 2 → Set.Icc (0 : ℝ) T := ![t, q j t]
    have hsched : Measurable sched := Measurable.of_eval fun i => by
      fin_cases i
      · exact measurable_id
      · exact hq j
    let score (z : Fin 2 → S) := dist (g (z 0)) (g (z 1))
    have he (p : ProbabilityMeasure (D T S)) : (∫ f, d j f ∂p.toMeasure) =
        ∫ t, ∫ f, score (fun i => f (t i)) ∂p.toMeasure ∂(κ.map sched) := by
      have hpInt : Integrable (fun z : D T S × Set.Icc (0 : ℝ) T =>
          dist (g (z.1 z.2)) (g (z.1 (q j z.2)))) (p.toMeasure.prod κ) := by
        apply (integrable_const (2 * C)).mono' (hcore j).aestronglyMeasurable
        exact .of_forall fun z => by simpa only [Real.norm_of_nonneg dist_nonneg] using hB _ _
      have hM : StronglyMeasurable (fun t : Fin 2 → Set.Icc (0 : ℝ) T =>
          ∫ f, score (fun i => f (t i)) ∂p.toMeasure) :=
        (measurable_pathObservationScore hT score).stronglyMeasurable.integral_prod_left'
      rw [integral_map hsched.aemeasurable hM.aestronglyMeasurable]
      simp_rw [d, F, G, pathTimeL1_dist_approx]
      exact integral_integral_swap hpInt
    simp_rw [he]
    exact tendsto_integrated_pathObservationScore hT μ ν hfdd (κ.map sched)
      score (2 * C) (fun z => by
        change ‖dist (g (z 0)) (g (z 1))‖ ≤ 2 * C
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hB _ _)
  exact tendsto_map_probabilityMeasure_of_approximation μ ν F G hF hG hGconv hD
    (fun j N => hint j (μ N)) (fun j => hint j ν) hDlim

end

end Rhone.MarkovChain
