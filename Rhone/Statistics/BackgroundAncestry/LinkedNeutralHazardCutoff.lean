/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherRareBackgroundVisit
public import Rhone.Coalescent.LinkedSelection.NoSwitchSurvival

/-! # Uniform error of capping the complete-linkage pair hazard near extinction -/

@[expose] public section
namespace Rhone.Statistics
open MeasureTheory Set Finset Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
variable {N : ℕ}

def alleleCopies (b : Bool) (i : Fin (N+1)) : ℕ := if b then i.val else N-i.val

theorem alleleCopies_eq_scaled_share (hN : 0<N) (b : Bool) (i : Fin (N+1)) :
    (alleleCopies b i : ℝ) = N*sampledAlleleShare b i := by
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  cases b <;> simp [alleleCopies,sampledAlleleShare,wfGridShare,Nat.cast_sub i.is_le] <;> field_simp

noncomputable def countPairSurvival (b : Bool) (ω : ℕ → Fin (N+1)) (m : ℕ) : ℝ :=
  ∏ k ∈ range m, (1-(alleleCopies b (ω k):ℝ)⁻¹)

noncomputable def cappedPairSurvival (b : Bool) (ε : ℝ) (ω : ℕ → Fin (N+1)) (m : ℕ) : ℝ :=
  ∏ k ∈ range m, (1-(max (alleleCopies b (ω k):ℝ) (N*ε))⁻¹)

theorem classPairSurvival_eq_counts (x : ℕ → Fin N → Bool) (b : Bool) (m : ℕ) :
    classPairSurvival x b m=countPairSurvival b (fun k => twoTypeRosterCountIndex (x k)) m := by
  cases b <;> simp [classPairSurvival,countPairSurvival,alleleCopies,parentClassSize_true,parentClassSize_false,
    twoTypeRosterCountIndex]

private theorem products_unit {a : ℕ → ℝ} (ha : ∀ k, a k∈Set.Icc 0 1) (m : ℕ) :
    (∏ k ∈ range m, a k)∈Set.Icc 0 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    exact ⟨mul_nonneg ih.1 (ha _).1,(mul_le_of_le_one_right ih.1 (ha _).2).trans ih.2⟩

theorem countPairSurvival_mem (b : Bool) (ω : ℕ → Fin (N+1)) (m : ℕ) :
    countPairSurvival b ω m ∈ Set.Icc 0 1 := by
  apply products_unit
  intro k
  by_cases h : alleleCopies b (ω k)=0
  · simp [h]
  · have h1 : (1:ℝ) ≤ alleleCopies b (ω k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1),sub_le_self _ (by positivity)⟩

theorem cappedPairSurvival_mem (b : Bool) (ε : ℝ) (hε : 1≤N*ε) (ω : ℕ → Fin (N+1)) (m : ℕ) :
    cappedPairSurvival b ε ω m ∈ Set.Icc 0 1 := by
  apply products_unit
  intro k
  have h1 := hε.trans (le_max_right (alleleCopies b (ω k):ℝ) _)
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1),sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans h1))⟩

theorem countPairSurvival_eq_capped_of_no_visit (hN : 0<N) (b : Bool) (ε : ℝ)
    (ω : ℕ → Fin (N+1)) (m : ℕ) (hv : ω∉visitsSmallShare (sampledAlleleShare b) ε m) :
    countPairSurvival b ω m=cappedPairSurvival b ε ω m := by
  apply prod_congr rfl
  intro k hk
  have hi : ε<sampledAlleleShare b (ω k) := lt_of_not_ge (fun h => hv ⟨k,(mem_range.mp hk).le,h⟩)
  rw [max_eq_left (by rw [alleleCopies_eq_scaled_share hN]; exact mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg _))]

theorem wfWeak_countPair_hazard_cutoff (hN : 0<N) (σ : ℝ) (i : Fin (N+1)) (b : Bool)
    (ε : ℝ) (hε : 0≤ε) (hmesh : 1≤N*ε) (m : ℕ)
    (weight : (ℕ → Fin (N+1)) → ℝ) (hm : Measurable weight)
    (hw : ∀ ω, |weight ω|≤sampledAlleleShare b (ω m)) :
    (∫ ω, |weight ω * (countPairSurvival b ω m - cappedPairSurvival b ε ω m)|
        ∂(wfSelectedChain N (σ/N)).pathLaw i) ≤ Real.exp (max σ 0-σ*wfGridShare i)*ε := by
  let A := visitsSmallShare (sampledAlleleShare (N:=N) b) ε m
  let F (ω : ℕ → Fin (N+1)) := |weight ω * (countPairSurvival b ω m-cappedPairSurvival b ε ω m)|
  have hF : Measurable F := by
    unfold F countPairSurvival cappedPairSurvival
    have hcount (k : ℕ) : Measurable fun ω : ℕ → Fin (N+1) => (alleleCopies b (ω k):ℝ) :=
      (Measurable.of_discrete (f:=fun j : Fin (N+1) => (alleleCopies b j:ℝ))).comp (measurable_pi_apply k)
    fun_prop
  have hb (ω) : F ω ∈ Set.Icc 0 (sampledAlleleShare b (ω m)) := by
    refine ⟨abs_nonneg _,?_⟩
    have h1 := countPairSurvival_mem b ω m
    have h2 := cappedPairSurvival_mem b ε hmesh ω m
    have hd : |countPairSurvival b ω m-cappedPairSurvival b ε ω m|≤1 :=
      abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
    change |weight ω * _| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (hw ω)
  have hA : MeasurableSet A := Filtration.piLE.le m _ (measurableSet_visitsSmallShare _ _ _)
  have he : F = A.indicator F := by
    funext ω
    by_cases h : ω∈A
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h,F,countPairSurvival_eq_capped_of_no_visit hN b ε ω m h]
  have h := wfWeak_smallVisit_sampled_allele hN σ i b ε hε m F hF hb
  change (∫ ω, F ω ∂_)≤_
  conv_lhs => rw [he]
  rw [integral_indicator hA]
  exact h

end Rhone.Statistics
