/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.WeakPathTilt
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! # Weakly selected path law dominated on the full sequence space -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory MeasurableSpace Set
open scoped ENNReal symmDiff

private theorem domination_of_cylinder_algebra {S : Type*} [MeasurableSpace S]
    (μ ν : Measure (ℕ → S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc : ∀ A ∈ measurableCylinders (fun _ : ℕ => S), μ A ≤ ν A) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real s ≤ ν.real s
  by_contra hn
  have hgap : 0 < μ.real s - ν.real s := sub_pos.mpr (lt_of_not_ge hn)
  have cover : ∃ D : Set (Set (ℕ → S)), D.Countable ∧ D ⊆ measurableCylinders (fun _ : ℕ => S) ∧ (μ+ν) (⋃₀ D)ᶜ=0 := by
    exact ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_measurableCylinders cover
    generateFrom_measurableCylinders.symm hs (ENNReal.ofReal_pos.mpr hgap)
  have ht' := MeasurableSet.of_mem_measurableCylinders ht
  have hdiff := (ENNReal.toReal_lt_toReal (measure_ne_top (μ+ν) _) ENNReal.ofReal_ne_top).mpr he
  rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_ofReal hgap.le] at hdiff
  have hμ := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) ht'.nullMeasurableSet hs.nullMeasurableSet)
  have hν := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ := ν) ht'.nullMeasurableSet hs.nullMeasurableSet)
  have htcomp : μ.real t ≤ ν.real t := ENNReal.toReal_mono (measure_ne_top _ _) (hc _ ht)
  change μ.real (t ∆ s) + ν.real (t ∆ s) < μ.real s - ν.real s at hdiff
  linarith [hμ.1,hν.2]

private theorem measure_le_on_prefix {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nonempty S] (μ ν : Measure (ℕ → S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : ∀ m (z : ℕ → S), μ {ω | ∀ i ≤ m, ω i = z i} ≤ ν {ω | ∀ i ≤ m, ω i = z i}) : μ ≤ ν := by
  classical
  apply domination_of_cylinder_algebra
  intro A hA
  obtain ⟨I,U,_,rfl⟩ := (mem_measurableCylinders A).mp hA
  let m := I.sup id
  let π (ω : ℕ → S) : Fin (m+1) → S := fun t => ω t
  have hπ : Measurable π := measurable_pi_iff.mpr (fun t => measurable_pi_apply t.val)
  have hatom (a : Fin (m+1) → S) : (μ.map π) {a} ≤ (ν.map π) {a} := by
    let z k := if h : k ≤ m then a ⟨k,by omega⟩ else Classical.choice (inferInstance : Nonempty S)
    have he : π ⁻¹' {a} = {ω | ∀ i ≤ m, ω i = z i} := by
      ext ω
      change (π ω = a) ↔ _
      constructor
      · intro h i hi
        simpa [π,z,hi] using congrFun h ⟨i,by omega⟩
      · intro h
        funext t
        have hi : (t:ℕ) ≤ m := by omega
        simpa [π,z,hi] using h t hi
    simp only [Measure.map_apply hπ (measurableSet_singleton _),he]
    exact hp m z
  let V : Set (Fin (m+1) → S) := {a | (fun t : I => a ⟨t.val,by
    have hh : t.val ≤ m := Finset.le_sup (f := id) t.property
    omega⟩) ∈ U}
  have hpre : cylinder I U = π ⁻¹' V := rfl
  rw [hpre,← Measure.map_apply hπ (MeasurableSet.of_discrete (s := V)),← Measure.map_apply hπ (MeasurableSet.of_discrete (s := V))]
  have hV : (↑V.toFinite.toFinset : Set (Fin (m+1) → S)) = V := Set.Finite.coe_toFinset _
  rw [← hV,← sum_measure_singleton,← sum_measure_singleton]
  exact Finset.sum_le_sum fun a _ => hatom a

private theorem pathLaw_le_of_log_bound {N : ℕ} (σ B : ℝ) (i : Fin (N+1))
    (bound : ∀ (m : ℕ) (z : ℕ → Fin (N+1)), z 0=i → wfWeakPathLog σ z m ≤ B) :
    (wfSelectedChain N (σ/N)).pathLaw i ≤ ENNReal.ofReal (Real.exp B) • (wfChain N).pathLaw i := by
  let ν := (wfChain N).pathLaw i
  let c := ENNReal.ofReal (Real.exp B)
  let : IsFiniteMeasure (c • ν) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply measure_le_on_prefix _ (c • ν)
  intro m z
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top (c • ν) _)).mp
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change ((wfSelectedChain N (σ/N)).pathLaw i).real _ ≤ Real.exp B * ((wfChain N).pathLaw i).real _
  rw [FinChain.pathLaw_real_cylinder_finitePathMass,FinChain.pathLaw_real_cylinder_finitePathMass]
  by_cases hi : i=z 0
  · simp only [hi,ite_true,one_mul]
    rw [wf_finitePathMass_tilt,mul_comm (Real.exp B)]
    apply mul_le_mul_of_nonneg_left _ ((wfChain N).finitePathMass_nonneg _ _ _)
    exact Real.exp_le_exp.mpr (bound m z hi.symm)
  · simp [hi]

theorem wfWeak_pathLaw_le_from_start {N : ℕ} (hN : 0 < N) (σ : ℝ) (i : Fin (N+1)) :
    (wfSelectedChain N (σ/N)).pathLaw i ≤
      ENNReal.ofReal (Real.exp (max σ 0-σ*wfGridShare i)) • (wfChain N).pathLaw i := by
  apply pathLaw_le_of_log_bound
  intro m z hz
  have hm := wfGridShare_mem hN (z m)
  have htop : σ * wfGridShare (z m) ≤ max σ 0 := by
    rcases le_total 0 σ with hs|hs
    · exact (mul_le_of_le_one_right hs hm.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hs hm.1).trans (le_max_right _ _)
  apply (wfWeakPathLog_upper hN σ z m).trans
  rw [hz,mul_sub]
  linarith

theorem wfWeak_full_pathLaw_le {N : ℕ} (hN : 0 < N) (σ : ℝ) (i : Fin (N+1)) :
    (wfSelectedChain N (σ/N)).pathLaw i ≤ ENNReal.ofReal (Real.exp |σ|) • (wfChain N).pathLaw i := by
  apply pathLaw_le_of_log_bound
  intro m z _
  have hm := wfGridShare_mem hN (z m)
  have hi := wfGridShare_mem hN (z 0)
  have hd : |wfGridShare (z m)-wfGridShare (z 0)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hm.1,hi.2],by linarith [hm.2,hi.1]⟩
  apply (wfWeakPathLog_upper hN σ z m).trans
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hd)

noncomputable def wfWeakMaxLog (N : ℕ) (σ : ℝ) (i : Fin (N+1)) :=
  max σ 0 - N * Real.log (wfSelectionNormalizer (σ/N) (wfGridShare i))

theorem wfWeakMaxLog_nonneg {N : ℕ} (hN : 0<N) (σ : ℝ) (i : Fin (N+1)) :
    0 ≤ wfWeakMaxLog N σ i := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hx := wfGridShare_mem hN i
  have hz := wfSelectionNormalizer_pos (σ/N) hx
  unfold wfWeakMaxLog
  apply sub_nonneg.mpr
  by_cases hs : 0 ≤ σ
  · rw [max_eq_left hs]
    have he : 1 ≤ Real.exp (σ/N) := Real.one_le_exp (div_nonneg hs hn.le)
    have hZ : wfSelectionNormalizer (σ/N) (wfGridShare i) ≤ Real.exp (σ/N) := by
      unfold wfSelectionNormalizer
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr he)]
    have hlog := Real.log_le_log hz hZ
    rw [Real.log_exp] at hlog
    exact (mul_le_mul_of_nonneg_left hlog hn.le).trans_eq (by field_simp)
  · rw [max_eq_right (le_of_not_ge hs)]
    have he : Real.exp (σ/N) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hn.le)
    have hZ : wfSelectionNormalizer (σ/N) (wfGridShare i) ≤ 1 := by
      unfold wfSelectionNormalizer
      nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr he)]
    exact mul_nonpos_of_nonneg_of_nonpos hn.le (Real.log_nonpos hz.le hZ)

theorem wfWeak_pathLaw_le_max {N : ℕ} (hN : 0<N) (σ : ℝ) (i : Fin (N+1)) :
    (wfSelectedChain N (σ/N)).pathLaw i ≤
      ENNReal.ofReal (Real.exp (wfWeakMaxLog N σ i)) • (wfChain N).pathLaw i := by
  apply pathLaw_le_of_log_bound
  intro m z hz
  subst i
  cases m with
  | zero => exact wfWeakMaxLog_nonneg hN σ (z 0)
  | succ m =>
    let y k := z (k+1)
    change wfSelectionLogRatio N (σ/N) (z 0) (z 1) + wfWeakPathLog σ y m ≤ _
    have ht := wfWeakPathLog_upper hN σ y m
    have hlast : σ*wfGridShare (y m) ≤ max σ 0 := by
      have hx := wfGridShare_mem hN (y m)
      rcases le_total 0 σ with h|h
      · exact (mul_le_of_le_one_right h hx.2).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (le_max_right _ _)
    have he : (σ/N)*(z 1:ℝ)=σ*wfGridShare (y 0) := by unfold wfGridShare; dsimp [y]; ring
    change (σ/N)*(z 1:ℝ)-N*Real.log (wfSelectionNormalizer (σ/N) (wfGridShare (z 0))) + _ ≤ _
    unfold wfWeakMaxLog
    rw [he]
    linarith only [ht,hlast]

theorem wfWeak_pathLaw_map_le {E : Type*} [MeasurableSpace E] (N : ℕ) (σ : ℝ) (i : Fin (N+1))
    (f : (ℕ → Fin (N+1)) → E) (hf : Measurable f) :
    ((wfSelectedChain N (σ/N)).pathLaw i).map f ≤ ENNReal.ofReal (Real.exp |σ|) • ((wfChain N).pathLaw i).map f := by
  rw [← Measure.map_smul _ hf.aemeasurable]
  apply Measure.map_mono _ hf
  cases N with
  | succ n => exact wfWeak_full_pathLaw_le (Nat.succ_pos n) σ i
  | zero =>
    have he : wfSelectedChain 0 0 = wfChain 0 := by
      have h (A B : FinChain (Fin 1)) (hP : A.P=B.P) : A=B := by
        cases A; cases B; congr
      apply h
      funext a b
      exact wfSelectedRow_zero _ _ _
    simp only [Nat.cast_zero,div_zero,he]
    intro A
    rw [Measure.smul_apply,smul_eq_mul]
    have hc : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp |σ|) := by
      simp
    exact le_mul_of_one_le_left' hc

end Rhone.MarkovChain
