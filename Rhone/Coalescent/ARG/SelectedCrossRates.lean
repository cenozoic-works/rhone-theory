/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.SelectedCrossIdentifiers
public import Rhone.Coalescent.TwoLocusIntervalGenerator

/-! # Marker rates for cross-probe ancestry on the full interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open SmcSupport MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def crossJoinMarker (x y : GenomicProbe) (z w : AugmentedState) (a b : ℕ) :
    ℝ≥0∞ := if ancestorStep z.1 w.2.2 x a = ancestorStep z.1 w.2.2 y b then 1 else 0

theorem crossJoinMarker_measurable (x y : GenomicProbe) (z : AugmentedState) (a b : ℕ) :
    Measurable fun w => crossJoinMarker x y z w a b := by
  have hs (q : GenomicProbe) (c : ℕ) :
      Measurable fun w : AugmentedState => ancestorStep z.1 w.2.2 q c :=
    (ancestorStep_measurable q).comp
      (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const))
  exact Measurable.ite (measurableSet_eq_fun (hs x a) (hs y b)) measurable_const measurable_const

private theorem ancestorStep_split_cross_ne (s : State) (x y : GenomicProbe)
    (hv : Valid s) (i : Fin s.2.2.1) (c : ℝ) {a b : ℕ}
    (ha : ancestorCarried s (x.val : ℝ) a)
    (hb : ancestorCarried s (y.val : ℝ) b) (hab : a ≠ b) :
    ancestorStep s (.inr (.inr (i.val, c))) x a ≠
      ancestorStep s (.inr (.inr (i.val, c))) y b := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact fun he => hab ((ancestorStep_split_cross_eq_iff s x y hxy hv i c ha hb).mp he).1
  · exact ancestorStep_split_ne s x hv i c ha hb hab
  · intro he
    exact hab (((ancestorStep_split_cross_eq_iff s y x hyx hv i c hb ha).mp he.symm).1.symm)

theorem eventKernel_crossJoinMarker (R : ℝ) (x y : GenomicProbe) (z : AugmentedState)
    (hv : Valid z.1) {a b : ℕ} (ha : ancestorCarried z.1 (x.val : ℝ) a)
    (hb : ancestorCarried z.1 (y.val : ℝ) b) (hab : a ≠ b) :
    ∫⁻ w, crossJoinMarker x y z w a b ∂eventKernel false R z =
      ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  classical
  wlog hord : ∃ i j : Fin z.1.2.2.1, i.val < j.val ∧
      a = (z.1.2.2.2 i).1 ∧ b = (z.1.2.2.2 j).1 generalizing x y a b
  · obtain ⟨i, hi, -⟩ := id ha
    obtain ⟨j, hj, -⟩ := id hb
    have hne : i.val ≠ j.val := by
      intro he
      exact hab (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1)
        (Fin.ext he)).trans hj))
    have hlt : j.val < i.val := by
      by_contra! hn
      exact hord ⟨i, j, by omega, hi.symm, hj.symm⟩
    rw [← this y x hb ha hab.symm ⟨j, i, hlt, hj.symm, hi.symm⟩]
    exact lintegral_congr fun w => by simp [crossJoinMarker, eq_comm]
  obtain ⟨i, j, hij, hai, hbj⟩ := hord
  have hactive : 1 < z.1.2.2.1 := by have := j.isLt; omega
  let t : ActionIndex z.1 := .inl (i, j)
  let lam : ℝ := totalRate false R z.1
  suffices h : ∀ e : ActionIndex z.1,
      ∫⁻ w, crossJoinMarker x y z w a b
        ∂(ENNReal.ofReal ((candidateRate false R z.1 e : ℝ) / lam) •
          (unitUniform.prod unitUniform).map (argActionStep R z e)) =
      if e = t then ENNReal.ofReal (1 / lam) else 0 by
    rw [eventKernel_ARG_action_mixture R z hactive, lintegral_finsetSum_measure,
      Finset.sum_congr rfl (fun e _ => h e)]
    simp [lam]
  intro e
  rw [lintegral_smul_measure, lintegral_map (crossJoinMarker_measurable x y z a b)
    (argActionStep_measurable R z e), smul_eq_mul]
  cases e with
  | inr k =>
    have hs (v : ℝ × ℝ) : crossJoinMarker x y z (argActionStep R z (.inr k) v) a b = 0 := by
      unfold crossJoinMarker
      apply ite_eq_right
      exact ancestorStep_split_cross_ne z.1 x y hv k _ ha hb hab
    simp [hs, t]
  | inl ij =>
    obtain ⟨k,l⟩ := ij
    by_cases hkl : k.val < l.val
    · have hh (v : ℝ × ℝ) :
          crossJoinMarker x y z (argActionStep R z (.inl (k,l)) v) a b =
            if (Sum.inl (k,l) : ActionIndex z.1) = t then 1 else 0 := by
        unfold crossJoinMarker
        change (if ancestorStep z.1 (.inr (.inl (k.val,l.val))) x a =
          ancestorStep z.1 (.inr (.inl (k.val,l.val))) y b then 1 else 0) = _
        have hequiv : (a = (z.1.2.2.2 k).1 ∧ b = (z.1.2.2.2 l).1) ∨
            (a = (z.1.2.2.2 l).1 ∧ b = (z.1.2.2.2 k).1) ↔
            (Sum.inl (k,l) : ActionIndex z.1) = t := by
          have hinj := hv.2.2.2
          simp only [hai, hbj, hinj.eq_iff, t, Sum.inl.injEq, Prod.mk.injEq]
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
            · exact ⟨h1.symm,h2.symm⟩
            · subst k
              subst l
              omega
          · intro h
            exact Or.inl ⟨h.1.symm,h.2.symm⟩
        have he := ancestorStep_coal_cross_eq_iff z.1 x y hv k l hkl ha hb
        simp only [hab, false_or] at he
        simp only [he.trans hequiv]
      rw [lintegral_congr hh, candidateRate_unrestricted_pair, ite_eq_left hkl]
      split_ifs <;> simp
    · have hne : (Sum.inl (k,l) : ActionIndex z.1) ≠ t := by
        intro h
        have h' : (k,l) = (i,j) := Sum.inl.inj h
        cases h'
        exact hkl hij
      rw [candidateRate_unrestricted_pair, ite_eq_right hkl, zero_div, ENNReal.ofReal_zero,
        zero_mul, ite_eq_right hne]

noncomputable def crossSeparateMarker (x y : GenomicProbe) (z w : AugmentedState) (a : ℕ) :
    ℝ≥0∞ := if ancestorStep z.1 w.2.2 x a = ancestorStep z.1 w.2.2 y a then 0 else 1

theorem crossSeparateMarker_measurable (x y : GenomicProbe) (z : AugmentedState) (a : ℕ) :
    Measurable fun w => crossSeparateMarker x y z w a := by
  have hs (q : GenomicProbe) :
      Measurable fun w : AugmentedState => ancestorStep z.1 w.2.2 q a :=
    (ancestorStep_measurable q).comp
      (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const))
  exact Measurable.ite (measurableSet_eq_fun (hs x) (hs y)) measurable_const measurable_const

theorem eventKernel_crossSeparateMarker (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1) {a : ℕ}
    (ha : ancestorCarried z.1 (x.val : ℝ) a) (hb : ancestorCarried z.1 (y.val : ℝ) a) :
    ∫⁻ w, crossSeparateMarker x y z w a ∂eventKernel false R z =
      ENNReal.ofReal (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / (totalRate false R z.1 : ℝ)) := by
  classical
  obtain ⟨i, hai, hix⟩ := ha
  obtain ⟨j, haj, hjy⟩ := hb
  have he : i = j := hv.2.2.2 (hai.trans haj.symm)
  subst j
  let lam : ℝ := totalRate false R z.1
  have hlam : 0 < lam := by
    exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  let l := hullLo (z.1.2.2.2 i).2
  let len := hullLength (z.1.2.2.2 i).2
  let t : ActionIndex z.1 := .inr i
  have hxy' : (x.val : ℝ) < (y.val : ℝ) := Rat.cast_lt.mpr hxy
  have hlx : l ≤ (x.val : ℝ) := hullLo_le_of_materialContains _ _ hix
  have hyy : (y.val : ℝ) < hullHi (z.1.2.2.2 i).2 := lt_hullHi_of_materialContains _ _ hjy
  have hlen : len = hullHi (z.1.2.2.2 i).2 - l := by
    unfold len hullLength
    exact max_eq_right (by linarith)
  have hlen' : 0 < len := by linarith
  let T : Set ℝ := {u | (x.val : ℝ) < l + len * u ∧ l + len * u ≤ (y.val : ℝ)}
  have hT : MeasurableSet T := by
    change MeasurableSet {u : ℝ | (x.val : ℝ) < l + len * u ∧ l + len * u ≤ (y.val : ℝ)}
    rw [affine_cut_set_eq _ _ _ _ hlen']
    exact measurableSet_Ioc
  let Q := ENNReal.ofReal (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / lam)
  suffices h : ∀ e : ActionIndex z.1,
      ∫⁻ w, crossSeparateMarker x y z w a
        ∂(ENNReal.ofReal ((candidateRate false R z.1 e : ℝ) / lam) •
          (unitUniform.prod unitUniform).map (argActionStep R z e)) =
        if e = t then Q else 0 by
    rw [eventKernel_ARG_action_mixture R z (by omega), lintegral_finsetSum_measure,
      Finset.sum_congr rfl (fun e _ => h e)]
    simp [Q, lam]
  intro e
  rw [lintegral_smul_measure, lintegral_map (crossSeparateMarker_measurable x y z a)
    (argActionStep_measurable R z e), smul_eq_mul]
  have ahx : ancestorCarried z.1 (x.val : ℝ) a := ⟨i, hai, hix⟩
  have ahy : ancestorCarried z.1 (y.val : ℝ) a := ⟨i, hai, hjy⟩
  cases e with
  | inl kl =>
    obtain ⟨k,m⟩ := kl
    by_cases hkm : k.val < m.val
    · have hh (v : ℝ × ℝ) : crossSeparateMarker x y z (argActionStep R z (.inl (k,m)) v) a
          = 0 := by
        unfold crossSeparateMarker
        exact ite_eq_left ((ancestorStep_coal_cross_eq_iff z.1 x y hv k m hkm ahx ahy).mpr
          (Or.inl rfl))
      simp [hh, t]
    · rw [candidateRate_unrestricted_pair, ite_eq_right hkm, zero_div, ENNReal.ofReal_zero,
        zero_mul]
      simp [t]
  | inr k =>
    by_cases hik : k = i
    · subst k
      have he' (v : ℝ × ℝ) : crossSeparateMarker x y z (argActionStep R z (.inr i) v) a =
          (Prod.snd ⁻¹' T).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) v := by
        unfold crossSeparateMarker
        change (if ancestorStep z.1 (.inr (.inr (i.val, l + len * v.2))) x a =
          ancestorStep z.1 (.inr (.inr (i.val, l + len * v.2))) y a then 0 else 1) = _
        have heq : ancestorStep z.1 (.inr (.inr (i.val, l + len * v.2))) x a =
            ancestorStep z.1 (.inr (.inr (i.val, l + len * v.2))) y a ↔ v.2 ∉ T := by
          rw [ancestorStep_split_cross_eq_iff z.1 x y hxy hv i _ ahx ahy]
          simp [hai, T]
        by_cases ht : v.2 ∈ T
        · rw [ite_eq_right (fun h => heq.mp h ht),
            Set.indicator_of_mem (show v ∈ Prod.snd ⁻¹' T from ht)]
          rfl
        · rw [ite_eq_left (heq.mpr ht),
            Set.indicator_of_notMem (show v ∉ Prod.snd ⁻¹' T from ht)]
      rw [lintegral_congr he', lintegral_indicator_one (hT.preimage measurable_snd)]
      have hsnd : (unitUniform.prod unitUniform).map Prod.snd = unitUniform := by
        simp
      have hmass : unitUniform T = ENNReal.ofReal (((y.val : ℝ) - (x.val : ℝ)) / len) := by
        have hreal := unitUniform_real_affine_cut l len (x.val : ℝ) (y.val : ℝ)
          hlen' hlx hxy'.le (by linarith)
        rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [← Measure.map_apply measurable_snd hT, hsnd, hmass,
        candidateRate_split_eq false R hR]
      simp only [t, ite_true, Q]
      rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) hlam.le)]
      congr 1
      field_simp [hlen'.ne', hlam.ne']
      unfold len
      ring
    · have hane : a ≠ (z.1.2.2.2 k).1 := fun h =>
        hik (hv.2.2.2 (h.symm.trans hai.symm))
      have he' (v : ℝ × ℝ) : crossSeparateMarker x y z (argActionStep R z (.inr k) v) a =
          0 := by
        unfold crossSeparateMarker
        exact ite_eq_left ((ancestorStep_split_cross_eq_iff z.1 x y hxy hv k _ ahx ahy).mpr
          ⟨rfl, Or.inl hane⟩)
      simp [he', t, hik]

end Rhone.Coalescent.IntervalProcess
