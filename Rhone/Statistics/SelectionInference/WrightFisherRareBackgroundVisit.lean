/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherWeakSelectionTesting
public import Rhone.MarkovChain.ChainDynkin
public import Rhone.MarkovChain.FixationHarmonic

/-! # Sampling an allele after it has passed through low counts -/

@[expose] public section
namespace Rhone.Statistics
open MeasureTheory Filter Set Rhone.MarkovChain

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

def visitsSmallShare (f : S → ℝ) (ε : ℝ) (m : ℕ) : Set (ℕ → S) :=
  {ω | ∃ k≤m, f (ω k)≤ε}

omit [Fintype S] in
theorem measurableSet_visitsSmallShare (f : S → ℝ) (ε : ℝ) (m : ℕ) :
    MeasurableSet[Filtration.piLE (X:=fun _ : ℕ => S) m] (visitsSmallShare f ε m) := by
  have he : visitsSmallShare f ε m = ⋃ k : Fin (m+1), {ω | f (ω k)≤ε} := by
    ext ω
    simp only [visitsSmallShare,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,by omega⟩,h⟩,fun ⟨k,hk⟩ => ⟨k,by omega,hk⟩⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_le ((Measurable.of_discrete (f:=f)).comp
    ((DiscreteProcess.measurable_eval_piLE (S:=S) k).mono
      ((Filtration.piLE (X:=fun _ : ℕ => S)).mono (by omega : k.val≤m)) le_rfl)) measurable_const

theorem harmonic_smallVisit_terminal (C : FinChain S) (x : S) (f : S → ℝ)
    (harmonic : ∀ z, C.expect f z=f z) (ε : ℝ) (m : ℕ) :
    (∫ ω in visitsSmallShare f ε m, f (ω m) ∂C.pathLaw x) ≤
      (C.pathLaw x).real (visitsSmallShare f ε m)*ε := by
  let μ := C.pathLaw x
  let A := visitsSmallShare f ε
  have hm (k : ℕ) : MeasurableSet (A k) :=
    Filtration.piLE.le k _ (measurableSet_visitsSmallShare f ε k)
  have point (B : Set (ℕ → S)) (k : ℕ) (hB : MeasurableSet B) (h : ∀ ω∈B, f (ω k)≤ε) :
      (∫ ω in B, f (ω k) ∂μ) ≤ μ.real B*ε := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (C.integrable_eval f k x).integrableOn (integrable_const _).integrableOn
      hB h
  induction m with
  | zero =>
    exact point (A 0) 0 (hm 0) (by rintro ω ⟨j,hj,h⟩; rwa [Nat.le_zero.mp hj] at h)
  | succ m ih =>
    let B := A (m+1) \ A m
    have hB : MeasurableSet B := (hm _).diff (hm _)
    have hdis : Disjoint (A m) B := disjoint_sdiff_self_right
    have whole : A (m+1)=A m ∪ B := by
      apply le_antisymm
      · intro ω h
        by_cases ho : ω∈A m
        · exact Or.inl ho
        · exact Or.inr ⟨h,ho⟩
      · rintro ω (⟨k,hk,h⟩ | ⟨h,_⟩)
        · exact ⟨k,Nat.le_succ_of_le hk,h⟩
        · exact h
    have hnew := point B (m+1) hB (by
      rintro ω ⟨⟨k,hk,h⟩,hn⟩
      by_cases hkm : k≤m
      · exact (hn ⟨k,hkm,h⟩).elim
      · rwa [show k=m+1 by omega] at h)
    let H := (A m).indicator (fun _ => (1:ℝ))
    have hH : StronglyMeasurable[Filtration.piLE (X:=fun _ : ℕ => S) m] H :=
      stronglyMeasurable_const.indicator (measurableSet_visitsSmallShare f ε m)
    have hbound (ω : ℕ → S) : |H ω|≤1 := by by_cases h : ω∈A m <;> simp [H,h]
    have hstep := C.integral_mul_eval_succ x m f hH hbound
    have prod (g : (ℕ → S) → ℝ) :
        (fun ω => H ω*g ω) = (A m).indicator g := by
      funext ω
      by_cases h : ω∈A m <;> simp [H,h]
    simp only [harmonic,prod,integral_indicator (hm m)] at hstep
    change (∫ ω in A (m+1), f (ω (m+1)) ∂μ) ≤ μ.real (A (m+1))*ε
    rw [whole,setIntegral_union hdis hB (C.integrable_eval f _ x).integrableOn (C.integrable_eval f _ x).integrableOn,
      measureReal_union hdis hB,add_mul,hstep]
    exact add_le_add ih hnew

noncomputable def sampledAlleleShare {N : ℕ} (b : Bool) (i : Fin (N+1)) : ℝ :=
  if b then wfGridShare i else 1-wfGridShare i

theorem sampledAlleleShare_harmonic {N : ℕ} (b : Bool) :
    (wfChain N).expect (sampledAlleleShare b)=sampledAlleleShare b := by
  have h : (wfChain N).expect wfGridShare=wfGridShare := by
    funext i
    exact wf_isHarmonic_freq N i
  cases b with
  | true => exact h
  | false =>
    change (wfChain N).expect ((fun _ => 1)-wfGridShare)=(fun _ => 1)-wfGridShare
    rw [FinChain.expect_sub_fun,FinChain.expect_const,h]

theorem wfWeak_smallVisit_sampled_allele {N : ℕ} (hN : 0<N) (σ : ℝ) (i : Fin (N+1))
    (b : Bool) (ε : ℝ) (hε : 0≤ε) (m : ℕ) (read : (ℕ → Fin (N+1)) → ℝ)
    (hmeas : Measurable read) (hb : ∀ ω, read ω ∈ Icc 0 (sampledAlleleShare b (ω m))) :
    (∫ ω in visitsSmallShare (sampledAlleleShare b) ε m, read ω ∂(wfSelectedChain N (σ/N)).pathLaw i) ≤
      Real.exp (max σ 0-σ*wfGridShare i)*ε := by
  let A := visitsSmallShare (sampledAlleleShare (N:=N) b) ε m
  have hA : MeasurableSet A := Filtration.piLE.le m _ (measurableSet_visitsSmallShare _ _ _)
  have hunit (j : Fin (N+1)) : sampledAlleleShare b j∈Icc 0 1 := by
    have hj := wfGridShare_mem hN j
    cases b with
    | true => exact hj
    | false =>
      change 0≤1-wfGridShare j ∧ 1-wfGridShare j≤1
      exact ⟨sub_nonneg.mpr hj.2,sub_le_self _ hj.1⟩
  have hI (ω) : A.indicator read ω∈Icc 0 1 := by
    by_cases ha : ω∈A
    · rw [indicator_of_mem ha]; exact ⟨(hb ω).1,(hb ω).2.trans (hunit _).2⟩
    · simp [ha]
  have hpower := wfWeak_power_le_size_from_start hN σ i id measurable_id (A.indicator read)
    (hmeas.indicator hA) hI
  simp only [Measure.map_id,integral_indicator hA] at hpower
  apply hpower.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hint : Integrable read ((wfChain N).pathLaw i) := Integrable.of_bound hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]; exact (hb ω).2.trans (hunit _).2)
  have hmono := setIntegral_mono_on (s:=A) hint.integrableOn
    ((wfChain N).integrable_eval (sampledAlleleShare b) m i).integrableOn hA (fun ω _ => (hb ω).2)
  have hneutral := harmonic_smallVisit_terminal (wfChain N) i (sampledAlleleShare b)
    (fun z => congrFun (sampledAlleleShare_harmonic b) z) ε m
  exact hmono.trans (hneutral.trans (mul_le_of_le_one_left hε measureReal_le_one))

end Rhone.Statistics
