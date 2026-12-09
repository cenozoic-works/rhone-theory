/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridSeparatedMesh
public import Rhone.MarkovChain.PathConvergence.SkorokhodMismatchLaw
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Weak convergence of one-change generation paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory Topology External.RandomTrees.Skorokhod
open scoped ENNReal

variable {T : ℝ} {S : Type*} [Fintype S] [DecidableEq S] [PartialOrder S] [MetricSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

private def clampTime (hT : 0 ≤ T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem clampTime_eq {hT : 0 ≤ T} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    clampTime hT t = ⟨t, ht⟩ := by
  apply Subtype.ext
  exact congrArg (max 0) (min_eq_right ht.2) |>.trans (max_eq_right ht.1)

private theorem monotone_clampTime (hT : 0 ≤ T) : Monotone (clampTime hT) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

omit [PartialOrder S] in
private theorem eventually_pathMismatch_small
    (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (D T S)) (R : RateChain S) (x : S)
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 ((R.pathProbabilityMeasure x hT).toMeasure.real {p | ∀ i, p (t i) = z i})))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (ζ : ℝ≥0∞) (hζ : 0 < ζ) :
    ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, ∀ᶠ N in atTop,
      (μ N).toMeasure (pathMismatch (clampTime hT.le (t - δ)) (clampTime hT.le (t + δ))) ≤ ζ := by
  obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  let a (δ : ℝ) := clampTime hT.le (t - δ)
  let c (δ : ℝ) := clampTime hT.le (t + δ)
  have ha : Tendsto (fun δ => (a δ : ℝ)) (𝓝[Set.Ioi 0] 0) (𝓝 t) := by
    have h : Continuous (fun δ => (a δ : ℝ)) := by
      unfold a clampTime
      fun_prop
    have hv : (a 0 : ℝ) = t := by simp [a, clampTime_eq ht]
    rw [← hv]
    exact h.continuousAt.continuousWithinAt
  have hc : Tendsto (fun δ => (c δ : ℝ)) (𝓝[Set.Ioi 0] 0) (𝓝 t) := by
    have h : Continuous (fun δ => (c δ : ℝ)) := by
      unfold c clampTime
      fun_prop
    have hv : (c 0 : ℝ) = t := by simp [c, clampTime_eq ht]
    rw [← hv]
    exact h.continuousAt.continuousWithinAt
  have hI : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, 0 < δ := self_mem_nhdsWithin
  have hac : ∀ᶠ δ in 𝓝[Set.Ioi 0] 0, a δ ≤ c δ := hI.mono fun δ hδ =>
    monotone_clampTime _ (by linarith)
  have h := R.tendsto_pathProbabilityMeasure_real_pathMismatch_zero x hT ha hc hac
  filter_upwards [hac, h.eventually_lt_const hbr] with δ hδ hh
  have htmono : Monotone (![a δ, c δ] : Fin 2 → Set.Icc (0 : ℝ) T) :=
    Fin.monotone_iff_le_succ.2 fun i => Fin.fin_one_eq_zero i ▸ hδ
  have htend := tendsto_measureReal_pathMismatch μ (R.pathProbabilityMeasure x hT)
    (a δ) (c δ) (hfdd _ htmono)
  filter_upwards [htend.eventually_lt_const hh] with N hN
  have hN' := ENNReal.ofReal_le_ofReal hN.le
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hN'
  exact hN'.trans (by simpa using hbζ.le)

omit [Fintype S] [DecidableEq S] [SecondCountableTopology S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)] in
private theorem gridPath_mem_mismatch_of_change {c : ℝ}
    (hT : 0 < T) (hc : 0 < c) (w : ℕ → S) (hw : Monotone w)
    (a b : Set.Icc (0 : ℝ) T) (i : ℕ) (hne : w i ≠ w (i + 1))
    (ha : (a : ℝ) < ((i + 1 : ℕ) : ℝ) * c) (hb : ((i + 1 : ℕ) : ℝ) * c ≤ (b : ℝ)) :
    integerGridPath c hT w ∈ pathMismatch a b := by
  have h₁ : ⌊(a : ℝ) / c⌋₊ ≤ i := Nat.le_of_lt_succ <|
    (Nat.floor_lt (div_nonneg a.property.1 hc.le)).2 ((div_lt_iff₀ hc).2 ha)
  have h₂ : i + 1 ≤ ⌊(b : ℝ) / c⌋₊ :=
    (Nat.le_floor_iff (div_nonneg b.property.1 hc.le)).2 ((le_div_iff₀ hc).2 hb)
  change integerGridPath c hT w a ≠ integerGridPath c hT w b
  rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT]
  exact ((lt_of_le_of_ne (hw (Nat.le_succ i)) hne).trans_le (hw h₂) |>.trans_le' (hw h₁)).ne

theorem tendsto_integerGridPath_of_monotone_singleChange
    (hT : 0 < T) (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (P : ℕ → ProbabilityMeasure (ℕ → S))
    (hmono : ∀ N, ∀ᵐ w ∂(P N).toMeasure, Monotone w)
    (hone : ∀ N, ∀ᵐ w ∂(P N).toMeasure, (gridChangeIndices w ⌊T / c N⌋₊).card ≤ 1)
    (R : RateChain S) (x : S)
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => ((P N).map (integerGridPath (c N) hT)).toMeasure.real
        {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 ((R.pathProbabilityMeasure x hT).toMeasure.real {p | ∀ i, p (t i) = z i}))) :
    Tendsto (fun N => (P N).map (integerGridPath (c N) hT)) atTop
      (𝓝 (R.pathProbabilityMeasure x hT)) := by
  let G (N : ℕ) := integerGridPath (S := S) (c N) hT
  let μ (N : ℕ) := (P N).map (G N)
  let ν := R.pathProbabilityMeasure x hT
  have hm (N : ℕ) : Measurable (G N) := measurable_integerGridPath _ _
  have hmap (N : ℕ) {B : Set (D T S)} (hB : MeasurableSet B) :
      (μ N).toMeasure B = (P N).toMeasure ((G N) ⁻¹' B) := Measure.map_apply (hm N) hB
  have hsmall {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    eventually_pathMismatch_small hT μ R x hfdd ht
  have hmesh (ζ : ℝ≥0∞) (hζ : 0 < ζ) : ∃ K : Set (D T S),
      IsCompact K ∧ K ⊆ finiteMeshPaths T S ∧ ∀ N, (μ N).toMeasure Kᶜ ≤ ζ := by
    let zero : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    let last : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    have hdpos : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, 0 < δ := self_mem_nhdsWithin
    have hdT : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, δ < T :=
      nhdsWithin_le_nhds (Iio_mem_nhds hT)
    have hζ₂ : 0 < ζ / 2 := ENNReal.div_pos hζ.ne' ENNReal.ofNat_ne_top
    obtain ⟨δ, hd, hdT', hzero, hlast⟩ := (hdpos.and (hdT.and
      ((hsmall zero.property _ hζ₂).and (hsmall last.property _ hζ₂)))).exists
    let a : Set.Icc (0 : ℝ) T := ⟨δ, hd.le, hdT'.le⟩
    let b : Set.Icc (0 : ℝ) T := ⟨T - δ, sub_nonneg.2 hdT'.le, sub_le_self _ hd.le⟩
    have hzero' : ∀ᶠ N in atTop, (μ N).toMeasure (pathMismatch zero a) ≤ ζ / 2 := by
      simpa only [show (zero : ℝ) = 0 from rfl, zero_sub,
        show clampTime hT.le δ = a from clampTime_eq ⟨hd.le, hdT'.le⟩,
        show clampTime hT.le (-δ) = zero by
          apply Subtype.ext
          exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.mpr hd.le)),
        zero_add] using hzero
    have hlast' : ∀ᶠ N in atTop, (μ N).toMeasure (pathMismatch b last) ≤ ζ / 2 := by
      simpa only [show (last : ℝ) = T from rfl,
        show clampTime hT.le (T - δ) = b from clampTime_eq b.property,
        show clampTime hT.le (T + δ) = last by
          apply Subtype.ext
          change max 0 (min T (T + δ)) = T
          rw [min_eq_left (le_add_of_nonneg_right hd.le), max_eq_right hT.le]] using hlast
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hc.and (hzero'.and hlast'))
    let K₀ : Set (D T S) := {f | ∃ n ≤ 1, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → S,
      (∀ i j, i < j → (a.val i : ℝ) + δ ≤ a.val j) ∧ f = timeMeshPath a z}
    let K := K₀ ∪ ⋃ N : Fin N₀, Set.range (G N.val)
    have hK₀ : IsCompact K₀ := isCompact_separated_timeMeshPaths hd 1
    have hK : IsCompact K := hK₀.union (isCompact_iUnion fun N =>
      (finite_integerGridPath_range hT (c N.val)).isCompact)
    refine ⟨K, hK, Set.union_subset ?_ ?_, ?_⟩
    · rintro _ ⟨n, _, a, z, _, rfl⟩
      exact Set.mem_iUnion.2 ⟨n, (a, z), rfl⟩
    · apply Set.iUnion_subset
      intro N
      rintro _ ⟨w, rfl⟩
      unfold G integerGridPath
      exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
    · intro N
      rw [hmap N hK.isClosed.measurableSet.compl]
      by_cases hn : N < N₀
      · have hempty : G N ⁻¹' Kᶜ = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          exact fun w hw => hw (Or.inr (Set.mem_iUnion.2 ⟨⟨N, hn⟩, w, rfl⟩))
        rw [hempty, measure_empty]
        exact zero_le
      · obtain ⟨hcN, hleft, hright⟩ := hN₀ N (le_of_not_gt hn)
        let U := pathMismatch (S := S) zero a
        let V := pathMismatch (S := S) b last
        have hU : MeasurableSet U := measurableSet_pathMismatch zero a
        have hV : MeasurableSet V := measurableSet_pathMismatch b last
        have hsub : ∀ᵐ w ∂(P N).toMeasure, w ∈ G N ⁻¹' Kᶜ → w ∈ G N ⁻¹' (U ∪ V) := by
          filter_upwards [hmono N, hone N] with w hmw hcount hbad
          by_contra hgood
          have hborder (i : ℕ) (hi : i ∈ gridChangeIndices w ⌊T / c N⌋₊) :
              δ ≤ ((i + 1 : ℕ) : ℝ) * c N ∧ ((i + 1 : ℕ) : ℝ) * c N + δ ≤ T := by
            obtain ⟨hi', hne⟩ := mem_gridChangeIndices.1 hi
            have hp : 0 < ((i + 1 : ℕ) : ℝ) * c N := by positivity
            have hle : ((i + 1 : ℕ) : ℝ) * c N ≤ T :=
              (le_div_iff₀ hcN).mp ((Nat.le_floor_iff (div_nonneg hT.le hcN.le)).mp
                (Nat.succ_le_of_lt hi'))
            constructor
            · by_contra! h
              exact hgood (Or.inl (gridPath_mem_mismatch_of_change hT hcN w hmw zero a i hne
                hp h.le))
            · by_contra! h
              exact hgood (Or.inr (gridPath_mem_mismatch_of_change hT hcN w hmw b last i hne
                (by change T - δ < _; linarith) hle))
          have hgap (i : ℕ) (hi : i ∈ gridChangeIndices w ⌊T / c N⌋₊)
              (j : ℕ) (hj : j ∈ gridChangeIndices w ⌊T / c N⌋₊) (hij : i < j) :
              ((i + 1 : ℕ) : ℝ) * c N + δ ≤ ((j + 1 : ℕ) : ℝ) * c N :=
            (hij.ne (Finset.card_le_one.mp hcount i hi j hj)).elim
          exact hbad (Or.inl (integerGridPath_has_separated_timeMesh hcN hT hd hdT'.le w 1
            hcount hborder hgap))
        calc
          _ ≤ (P N).toMeasure (G N ⁻¹' (U ∪ V)) := measure_mono_ae hsub
          _ = (μ N).toMeasure (U ∪ V) := (hmap N (hU.union hV)).symm
          _ ≤ (μ N).toMeasure U + (μ N).toMeasure V := measure_union_le _ _
          _ ≤ ζ := (add_le_add hleft hright).trans_eq (ENNReal.add_halves ζ)
  refine tendsto_skorokhod_probabilityMeasure_of_tight_fdd hT.le μ ν ?_ ?_ ?_ ?_ ?_
  · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
    intro ζ hζ
    obtain ⟨K, hK, _, hmass⟩ := hmesh ζ hζ
    exact ⟨K, hK, by rintro _ ⟨N, rfl⟩; exact hmass N⟩
  · intro ζ hζ
    obtain ⟨K, hK, hsub, hmass⟩ := hmesh ζ hζ
    exact ⟨K, hK, hsub, Eventually.of_forall hmass⟩
  · exact R.pathProbabilityMeasure_ae_finiteMesh x hT
  · intro t ht htT ζ hζ
    have hdpos : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hd, hsmall'⟩ := (hdpos.and (hsmall ⟨ht.le, htT.le⟩ ζ hζ)).exists
    let a := clampTime hT.le (t - δ)
    let b := clampTime hT.le (t + δ)
    refine ⟨δ, hd, ?_⟩
    filter_upwards [hc, hsmall'] with N hcN hN
    have hA : MeasurableSet (pathOscillatesOn (T := T) (S := S) (t - δ) (t + δ)) :=
      (isOpen_pathOscillatesOn _ _).measurableSet
    have hB : MeasurableSet (pathMismatch (S := S) a b) := measurableSet_pathMismatch a b
    rw [hmap N hA]
    change (μ N).toMeasure (pathMismatch a b) ≤ ζ at hN
    rw [hmap N hB] at hN
    refine (measure_mono_ae ?_).trans hN
    filter_upwards [hmono N] with w hw
    rintro ⟨l, u, hl₀, hl₁, hu₀, hu₁, hne⟩ he
    have hbound (s : Set.Icc (0 : ℝ) T) (hs₀ : t - δ < s) (hs₁ : (s : ℝ) < t + δ) :
        G N w s = G N w a := by
      have has : a ≤ s := max_le s.property.1 ((min_le_right _ _).trans hs₀.le)
      have hsb : s ≤ b := (le_min s.property.2 hs₁.le).trans (le_max_right _ _)
      have hw' : Monotone (⇑(G N w)) := by
        intro v v' hv
        simp only [G, integerGridPath_apply hcN hT]
        exact hw (Nat.floor_mono (div_le_div_of_nonneg_right hv hcN.le))
      exact le_antisymm ((hw' hsb).trans_eq he.symm) (hw' has)
    exact hne ((hbound l hl₀ hl₁).trans (hbound u hu₀ hu₁).symm)
  · intro I z
    exact tendsto_skorokhodEvalMarginals_of_monotoneFDD hT.le
      (fun N => (μ N).toMeasure) ν.toMeasure hfdd I z

end Rhone.MarkovChain
