/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ObservationChannel.IdentifiableQuotient
public import Rhone.Statistics.SelectionInference.TwoTimeTests
public import Rhone.Statistics.PairObservationChannel.Law
public import Rhone.Statistics.FoldedCounts.DurationSwap
public import Rhone.Statistics.SevenSiteSeparator.Separation
public import Rhone.Coalescent.Structured.IslandPairSurvivalRecovery
public import Rhone.Statistics.SelectionInference.VariableWrightFisherSelectedEndpointInformation

/-! # Channel registry, next-measurement oracle, and canonical fibre splits -/

@[expose] public section

open scoped BigOperators
namespace Rhone.Statistics.ObservationChannel.CanonicalSplits

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget

noncomputable def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  mass := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  total := by simp

theorem bernoulliLaw_eq_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliLaw p hp0 hp1 = bernoulliLaw q hq0 hq1 ↔ p = q := by
  constructor
  · intro h
    have htrue := congrArg (fun L : Law Bool => L.mass true) h
    simpa [bernoulliLaw] using htrue
  · rintro rfl
    rfl

noncomputable def unitLaw : Law Unit where
  mass := fun _ => 1
  nonneg := fun _ => by norm_num
  total := by simp

noncomputable def trivialChannel (M : Type*) : ObsChannel M Unit where
  law := fun _ => unitLaw

theorem pushforward_const {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (Q : Law Y) :
    pushforward P (fun _ => Q) = Q := by
  apply law_ext
  intro y
  change (∑ x, P.mass x * Q.mass y) = Q.mass y
  rw [← Finset.sum_mul, P.total, one_mul]

theorem refines_of_const_law {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ : ObsChannel M X) (Ψ : ObsChannel M Y) (Q : Law Y)
    (hconst : ∀ m, Ψ.law m = Q) : Refines Φ Ψ :=
  ⟨fun _ => Q, fun m => by rw [pushforward_const, hconst m]⟩

theorem refines_trivialChannel {M X : Type*} [Fintype X] (Φ : ObsChannel M X) :
    Refines Φ (trivialChannel M) :=
  refines_of_const_law Φ (trivialChannel M) unitLaw fun _ => rfl

theorem totalVariation_pos_of_ne {X : Type*} [Fintype X] {P Q : Law X} (hne : P ≠ Q) :
    0 < totalVariation P Q := by
  apply lt_of_le_of_ne (totalVariation_nonneg P Q)
  intro h0
  apply hne
  apply law_ext
  intro x
  have hsum : ∑ y, |P.mass y - Q.mass y| = 0 := by
    unfold totalVariation at h0
    linarith
  have hx :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg _).mp hsum x (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem exists_neyman_pearson_advantage {X : Type*} [Fintype X] (P Q : Law X) :
    ∃ φ : X → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      rejection Q φ - rejection P φ = totalVariation P Q := by
  classical
  let φ : X → ℝ := fun x => if P.mass x < Q.mass x then 1 else 0
  refine ⟨φ, ?_, ?_⟩
  · intro x
    dsimp only [φ]
    split_ifs <;> norm_num
  · have hsum_diff : ∑ x, (Q.mass x - P.mass x) = 0 := by
      rw [Finset.sum_sub_distrib, Q.total, P.total, sub_self]
    have hpt : ∀ x, 2 * ((Q.mass x - P.mass x) * φ x) =
        |P.mass x - Q.mass x| + (Q.mass x - P.mass x) := by
      intro x
      dsimp only [φ]
      by_cases h : P.mass x < Q.mass x
      · rw [ite_eq_left h, abs_of_neg (sub_neg.mpr h)]
        ring
      · rw [ite_eq_right h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
        ring
    have hrej : rejection Q φ - rejection P φ = ∑ x, (Q.mass x - P.mass x) * φ x := by
      unfold rejection
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have h2 : 2 * (rejection Q φ - rejection P φ) = ∑ x, |P.mass x - Q.mass x| := by
      rw [hrej, Finset.mul_sum]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, hsum_diff, add_zero]
    unfold totalVariation
    linarith

def StrictRefines {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) : Prop :=
  Refines Φ₁ Φ₂ ∧ ¬ Refines Φ₂ Φ₁

theorem no_garbling_splits_base_fiber {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₀ : ObsChannel M X) (Ψ : ObsChannel M Y) (h : Refines Φ₀ Ψ) (m₀ : M) :
    ¬ SplitsFiber Ψ (Fiber Φ₀ m₀) := by
  rintro ⟨m₁, hm₁, m₂, hm₂, hne⟩
  have heq : ObsEquiv Φ₀ m₁ m₂ := hm₁.trans hm₂.symm
  exact hne (refines_obsEquiv h heq)

theorem strictRefinement_of_splits_base_fiber {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₀ : ObsChannel M X} {Φ : ObsChannel M Y} {F : Set M}
    (href : Refines Φ Φ₀) (hconst : ∀ m₁ ∈ F, ∀ m₂ ∈ F, Φ₀.law m₁ = Φ₀.law m₂)
    (hsplit : SplitsFiber Φ F) : StrictRefines Φ Φ₀ := by
  refine ⟨href, ?_⟩
  intro hrev
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := hsplit
  exact hne (refines_obsEquiv hrev (hconst m₁ hm₁ m₂ hm₂))

theorem oracle_breaks_structural_cert {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₀ : ObsChannel M X} {Φ : ObsChannel M Y} {H₀ H₁ : Set M}
    (c : StructuralNonidentifiability Φ₀ H₀ H₁)
    (hsep : Φ.law c.m₀ ≠ Φ.law c.m₁) :
    0 < totalVariation (Φ.law c.m₀) (Φ.law c.m₁) ∧
    ∃ φ : Y → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      rejection (Φ.law c.m₁) φ - rejection (Φ.law c.m₀) φ =
        totalVariation (Φ.law c.m₀) (Φ.law c.m₁) :=
  ⟨totalVariation_pos_of_ne hsep, exists_neyman_pearson_advantage (Φ.law c.m₀) (Φ.law c.m₁)⟩

structure CandidateLibrary (M X₀ : Type*) [Fintype X₀] (ι : Type*) [Fintype ι]
    (Φ₀ : ObsChannel M X₀) where
  Alphabet : ι → Type
  [fintype : ∀ i, Fintype (Alphabet i)]
  channel : ∀ i, ObsChannel M (Alphabet i)
  refines : ∀ i, Refines (channel i) Φ₀
  cost : ι → ℝ
  cost_nonneg : ∀ i, 0 ≤ cost i

attribute [instance] CandidateLibrary.fintype

theorem nextMeasurementOracle_splits_fiber {M X₀ ι : Type*} [Fintype X₀] [Fintype ι]
    {Φ₀ : ObsChannel M X₀} (lib : CandidateLibrary M X₀ ι Φ₀)
    (F : Set M) (hconst : ∀ m₁ ∈ F, ∀ m₂ ∈ F, Φ₀.law m₁ = Φ₀.law m₂)
    (hex : ∃ i₀ : ι, SplitsFiber (lib.channel i₀) F) :
    ∃ iStar : ι,
      StrictRefines (lib.channel iStar) Φ₀ ∧
      SplitsFiber (lib.channel iStar) F ∧
      ∀ j : ι, SplitsFiber (lib.channel j) F → lib.cost iStar ≤ lib.cost j := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => SplitsFiber (lib.channel i) F
  obtain ⟨i₀, hi₀⟩ := hex
  have hne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨iStar, hiStarS, hmin⟩ := S.exists_min_image lib.cost hne
  have hsplit : SplitsFiber (lib.channel iStar) F := (Finset.mem_filter.mp hiStarS).2
  refine ⟨iStar,
    strictRefinement_of_splits_base_fiber (lib.refines iStar) hconst hsplit,
    hsplit,
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

theorem nextMeasurementOracle_splits_base_fiber {M X₀ ι : Type*} [Fintype X₀] [Fintype ι]
    {Φ₀ : ObsChannel M X₀} (lib : CandidateLibrary M X₀ ι Φ₀) (m₀ : M)
    (hex : ∃ i₀ : ι, SplitsFiber (lib.channel i₀) (Fiber Φ₀ m₀)) :
    ∃ iStar : ι,
      StrictRefines (lib.channel iStar) Φ₀ ∧
      SplitsFiber (lib.channel iStar) (Fiber Φ₀ m₀) ∧
      ∀ j : ι, SplitsFiber (lib.channel j) (Fiber Φ₀ m₀) → lib.cost iStar ≤ lib.cost j :=
  nextMeasurementOracle_splits_fiber lib (Fiber Φ₀ m₀)
    (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hex

def foldMap : Fin 3 → Fin 2 := fun k => if k = 1 then 1 else 0

noncomputable def symmetricUnfoldedLaw : Law (Fin 3) where
  mass := fun _ => 1 / 3
  nonneg := fun _ => by norm_num
  total := by
    rw [Fin.sum_univ_three]
    norm_num

noncomputable def skewedUnfoldedLaw : Law (Fin 3) where
  mass := fun k => if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 1 / 6
  nonneg := fun k => by fin_cases k <;> norm_num
  total := by
    rw [Fin.sum_univ_three]
    norm_num

noncomputable def unfoldedChannel : ObsChannel Bool (Fin 3) where
  law := fun b => if b then skewedUnfoldedLaw else symmetricUnfoldedLaw

noncomputable def foldedChannel : ObsChannel Bool (Fin 2) where
  law := fun b => detPushforward (unfoldedChannel.law b) foldMap

theorem unfolded_refines_folded : Refines unfoldedChannel foldedChannel :=
  ⟨detKernel foldMap, fun _ => rfl⟩

theorem folded_collapses_skew : ObsEquiv foldedChannel false true := by
  apply law_ext
  intro y
  change (∑ x : Fin 3, (unfoldedChannel.law false).mass x * (detKernel foldMap x).mass y) =
    ∑ x : Fin 3, (unfoldedChannel.law true).mass x * (detKernel foldMap x).mass y
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases y <;>
    norm_num [unfoldedChannel, symmetricUnfoldedLaw, skewedUnfoldedLaw, detKernel, foldMap]

theorem unfolded_ne_law : unfoldedChannel.law false ≠ unfoldedChannel.law true := by
  intro h
  have h0 := congrArg (fun L : Law (Fin 3) => L.mass 0) h
  norm_num [unfoldedChannel, symmetricUnfoldedLaw, skewedUnfoldedLaw] at h0

theorem split1_folded_to_unfolded :
    StrictRefines unfoldedChannel foldedChannel ∧
    ObsEquiv foldedChannel false true ∧
    SplitsFiber unfoldedChannel (Fiber foldedChannel false) ∧
    (FoldedCounts.source.durationLaw.map FoldedCounts.totalLength =
      FoldedCounts.comparator.durationLaw.map FoldedCounts.totalLength) ∧
    (∀ (K : ℕ) (hK : 2 ≤ K) (r : ℝ → ℝ)
      (_hr : MeasureTheory.LocallyIntegrable r MeasureTheory.volume)
      (_hn : ∀ t, 0 ≤ r t)
      (_ht : Filter.Tendsto (Identifiability.integratedClock r) Filter.atTop Filter.atTop)
      (k : ℝ) (_hk : 0 < k),
      ThreeTipSites.law (ThreeSiteSeparator.uniformBlockRoots K 7 (by omega)) 1
        (Identifiability.IslandThreeTimes.durationLaw 0 1 (1 / 100)) ≠
      ThreeTipSites.law (ThreeSiteSeparator.uniformBlockRoots K 7 (by omega)) k
        (Identifiability.PanThreeSample.durationLaw r)) := by
  have hsplit : SplitsFiber unfoldedChannel (Fiber foldedChannel false) :=
    ⟨false, rfl, true, folded_collapses_skew.symm, unfolded_ne_law⟩
  refine ⟨strictRefinement_of_splits_base_fiber unfolded_refines_folded
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit,
    folded_collapses_skew, hsplit,
    FoldedCounts.source_totalLength_law,
    fun K hK r hr hn ht k hk =>
      SevenSiteSeparator.seven_site_separation hK r hr hn ht hk⟩

abbrev PairParam := { ℓ : ℝ // 0 ≤ ℓ ∧ ℓ ≤ 1 }

noncomputable def pairReportChannel {K : ℕ} {H : Type*} [Fintype H]
    (E : PairObservationChannel.Channel K H) : ObsChannel PairParam (H × H) where
  law := fun ℓ => PairObservationChannel.reportedLaw E ℓ.1 ℓ.2

noncomputable def pairAgreementChannel {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) : ObsChannel PairParam Bool where
  law := fun ℓ =>
    detPushforward (PairObservationChannel.reportedLaw E ℓ.1 ℓ.2) (fun xy => decide (xy.1 = xy.2))

theorem pairAgreement_mass_true {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) (ℓ : PairParam) :
    ((pairAgreementChannel E).law ℓ).mass true = PairObservationChannel.agreement E ℓ.1 := by
  have hexp := PairObservationChannel.agreement_as_expectation E ℓ.1 ℓ.2
  rw [← hexp]
  change (∑ xy : H × H,
      (PairObservationChannel.reportedLaw E ℓ.1 ℓ.2).mass xy *
        (detKernel (fun xy : H × H => decide (xy.1 = xy.2)) xy).mass true) =
    ∑ xy : H × H, (PairObservationChannel.reportedLaw E ℓ.1 ℓ.2).mass xy *
      (if xy.1 = xy.2 then 1 else 0)
  refine Finset.sum_congr rfl fun xy _ => ?_
  by_cases h : xy.1 = xy.2 <;> simp [detKernel, h]

theorem pairReport_refines_agreement {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) :
    Refines (pairReportChannel E) (pairAgreementChannel E) :=
  ⟨detKernel (fun xy : H × H => decide (xy.1 = xy.2)), fun _ => rfl⟩

theorem split2_unstratified_to_noisy_strata
    {K₀ K : ℕ} {H₀ H : Type*} [Fintype H₀] [Fintype H] [DecidableEq H]
    (E₀ : PairObservationChannel.Channel K₀ H₀)
    (hE₀ : PairObservationChannel.retainedVariance E₀ = 0)
    (E : PairObservationChannel.Channel K H)
    (hE : PairObservationChannel.Informative E)
    (ℓ₁ ℓ₂ : PairParam) (hne : ℓ₁ ≠ ℓ₂) :
    ObsEquiv (pairReportChannel E₀) ℓ₁ ℓ₂ ∧
    StrictRefines (pairAgreementChannel E) (pairReportChannel E₀) ∧
    StrictRefines (pairReportChannel E) (pairReportChannel E₀) ∧
    SplitsFiber (pairAgreementChannel E) (Fiber (pairReportChannel E₀) ℓ₁) ∧
    (PairObservationChannel.agreement E ℓ₁.1 - PairObservationChannel.agreement E ℓ₂.1 =
      PairObservationChannel.retainedVariance E * (ℓ₁.1 - ℓ₂.1)) := by
  have hconst₀ : ∀ ℓ : PairParam,
      (pairReportChannel E₀).law ℓ = (pairReportChannel E₀).law ℓ₁ := by
    intro ℓ
    apply law_ext
    intro xy
    change PairObservationChannel.reportedMass E₀ ℓ.1 xy.1 xy.2 =
      PairObservationChannel.reportedMass E₀ ℓ₁.1 xy.1 xy.2
    rw [PairObservationChannel.erased_mass E₀ hE₀, PairObservationChannel.erased_mass E₀ hE₀]
  have heq₀ : ObsEquiv (pairReportChannel E₀) ℓ₁ ℓ₂ := (hconst₀ ℓ₂).symm
  have href_agr : Refines (pairAgreementChannel E) (pairReportChannel E₀) :=
    refines_of_const_law (pairAgreementChannel E) (pairReportChannel E₀)
      ((pairReportChannel E₀).law ℓ₁) hconst₀
  have href_rep : Refines (pairReportChannel E) (pairReportChannel E₀) :=
    refines_trans (pairReport_refines_agreement E) href_agr
  have hval_ne : ℓ₁.1 ≠ ℓ₂.1 := fun h => hne (Subtype.ext h)
  have hagr_ne : PairObservationChannel.agreement E ℓ₁.1 ≠
      PairObservationChannel.agreement E ℓ₂.1 :=
    fun h => hval_ne (PairObservationChannel.informative_agreement_injective E hE h)
  have hlaw_ne : (pairAgreementChannel E).law ℓ₁ ≠ (pairAgreementChannel E).law ℓ₂ := by
    intro h
    have ht := congrArg (fun L : Law Bool => L.mass true) h
    rw [pairAgreement_mass_true, pairAgreement_mass_true] at ht
    exact hagr_ne ht
  have hsplit_agr : SplitsFiber (pairAgreementChannel E) (Fiber (pairReportChannel E₀) ℓ₁) :=
    ⟨ℓ₁, rfl, ℓ₂, heq₀.symm, hlaw_ne⟩
  have hsplit_rep : SplitsFiber (pairReportChannel E) (Fiber (pairReportChannel E₀) ℓ₁) :=
    refines_splitsFiber (pairReport_refines_agreement E) hsplit_agr
  refine ⟨heq₀,
    strictRefinement_of_splits_base_fiber href_agr
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit_agr,
    strictRefinement_of_splits_base_fiber href_rep
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit_rep,
    hsplit_agr,
    PairObservationChannel.agreement_gap E ℓ₁.1 ℓ₂.1⟩

noncomputable def concreteNoisyStrata : PairObservationChannel.Channel 2 Bool where
  positive := by omega
  row := fun i b =>
    if i = 0 then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4)
  nonneg := fun i b => by fin_cases i <;> cases b <;> norm_num
  normalized := fun i => by fin_cases i <;> norm_num

theorem concreteNoisyStrata_informative :
    PairObservationChannel.Informative concreteNoisyStrata := by
  refine ⟨0, 1, true, ?_⟩
  norm_num [concreteNoisyStrata]

lemma binomProb_nonneg {n i : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n i p := by
  unfold Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

noncomputable def twoTimePointLaw (n1 n2 : ℕ) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Law (Fin (n1 + 1) × Fin (n2 + 1)) where
  mass := fun ij => Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 ij.1 x * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n2 ij.2 y
  nonneg := fun ij => mul_nonneg (binomProb_nonneg hx0 hx1) (binomProb_nonneg hy0 hy1)
  total := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (n1 + 1),
        (∑ j : Fin (n2 + 1),
          Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 i x * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n2 j y) =
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 i x := by
      intro i
      rw [← Finset.mul_sum, Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]
    simp_rw [hinner]
    exact Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb n1 x

noncomputable def twoTimeChannel21 : ObsChannel Bool (Fin 3 × Fin 2) where
  law := fun b =>
    if b then twoTimePointLaw 2 1 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    else twoTimePointLaw 2 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

noncomputable def singleTimeChannel2 : ObsChannel Bool (Fin 3) where
  law := fun b => detPushforward (twoTimeChannel21.law b) Prod.fst

theorem twoTime21_refines_singleTime2 : Refines twoTimeChannel21 singleTimeChannel2 :=
  ⟨detKernel Prod.fst, fun _ => rfl⟩

theorem singleTime2_collapses_neutral_selected : ObsEquiv singleTimeChannel2 false true := by
  apply law_ext
  intro i
  have hmarg : ∀ (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1),
      (detPushforward
        (twoTimePointLaw 2 1 (1 / 2) y (by norm_num) (by norm_num) hy0 hy1) Prod.fst).mass i =
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 i (1 / 2) := by
    intro y hy0 hy1
    change (∑ xy : Fin 3 × Fin 2,
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 xy.1 (1 / 2) * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 1 xy.2 y *
          (if i = xy.1 then 1 else 0)) = Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 i (1 / 2)
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 3,
        (∑ b : Fin 2, Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 a (1 / 2) * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 1 b y *
          (if i = a then 1 else 0)) =
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 a (1 / 2) * (if i = a then 1 else 0) := by
      intro a
      have hrw : ∀ b : Fin 2,
          Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 a (1 / 2) * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 1 b y *
            (if i = a then 1 else 0) =
          (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 2 a (1 / 2) * (if i = a then 1 else 0)) *
            Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb 1 b y := fun b => by ring
      simp_rw [hrw]
      rw [← Finset.mul_sum, Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]
    simp_rw [hinner]
    simp [mul_ite]
  change (detPushforward
      (twoTimePointLaw 2 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) Prod.fst).mass i =
    (detPushforward
      (twoTimePointLaw 2 1 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) Prod.fst).mass i
  rw [hmarg, hmarg]

open VariableWrightFisherSelectedEndpointInformation in
theorem split3_singleTime_to_twoTime :
    StrictRefines twoTimeChannel21 singleTimeChannel2 ∧
    ObsEquiv singleTimeChannel2 false true ∧
    SplitsFiber twoTimeChannel21 (Fiber singleTimeChannel2 false) ∧
    (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 2 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
        (fun _ => 1 / 2) (fun _ => 1 / 2)) 2 = 0) ∧
    (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 2 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
        (fun _ => 1 / 2) (fun _ => 3 / 4)) 2 < 0) ∧
    (∀ ε : ℝ, Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 3 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.mispolarizedSpectrum 3 1 ε
        (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrumWithNew 3 1 (fun _ : Unit => (1 : ℝ))
          (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ : Unit => (1 : ℝ)) (fun _ => 1 / 2))) 2 = 0) ∧
    (∀ ε : ℝ, 0 < ε → 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 2 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.mispolarizedSpectrum 2 1 ε
        (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrumWithNew 2 1 (fun _ : Unit => (1 : ℝ))
          (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ : Unit => (1 : ℝ)) (fun _ => 1 / 2))) 2) ∧
    (∀ (N0 N1 N2 : ℕ) (s : ℝ) (i : Fin (N0 + 1))
      (_h0 : 0 < N0) (_h1 : 0 < N1) (_h2 : 0 < N2)
      (_hi0 : 0 < i.val) (_hi1 : i.val < N0),
      (VariableWrightFisherEndpointInformation.twoGenerationEndpointInformation N0 N1 N2 s i <
        MarkovChain.Inhomogeneous.pathFisherInformation
          (VariableWrightFisherInformation.variableWrightFisherRow
            (VariableWrightFisherEndpointInformation.twoGenerationSizes N0 N1 N2)) s 0 2 i) ↔
      2 ≤ N1 ∧ (N2 ≠ N1 ∨ s ≠ 0)) := by
  have hmart : ∀ a : ℝ,
      ∑ k ∈ Finset.univ.filter (fun _ : Unit => (1 / 2 : ℝ) = a), (1 : ℝ) * (1 / 2 : ℝ) =
      (∑ k ∈ Finset.univ.filter (fun _ : Unit => (1 / 2 : ℝ) = a), (1 : ℝ)) * a := by
    intro a
    by_cases ha : (1 / 2 : ℝ) = a
    · subst ha; simp
    · simp only [ha, Finset.filter_false, Finset.sum_empty, zero_mul]
  have hneut : Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 2 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
        (fun _ => 1 / 2) (fun _ => 1 / 2)) 2 = 0 :=
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest_eq_zero_neutral le_rfl le_rfl le_rfl _ _ _ hmart
  have hsel : Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest 2 1
      (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
        (fun _ => 1 / 2) (fun _ => 3 / 4)) 2 < 0 :=
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest_sign_selected le_rfl le_rfl le_rfl _ _ _
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ h => by norm_num at h)
      (fun _ _ _ => by norm_num) ⟨(), by norm_num⟩
  have hne_law : twoTimeChannel21.law false ≠ twoTimeChannel21.law true := by
    intro h
    have h20 := congrArg (fun L : Law (Fin 3 × Fin 2) => L.mass (2, 0)) h
    have h11 := congrArg (fun L : Law (Fin 3 × Fin 2) => L.mass (1, 1)) h
    have hT0 : 2 * (twoTimeChannel21.law false).mass (2, 0) -
        (twoTimeChannel21.law false).mass (1, 1) = 0 := by
      have hm := Rhone.Statistics.SelectionInference.TwoTimeTests.minimal_twoTime_witness
        (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
          (fun _ => 1 / 2) (fun _ => 1 / 2))
      rw [hneut] at hm
      simpa [twoTimeChannel21, twoTimePointLaw, Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum] using hm.symm
    have hT1 : 2 * (twoTimeChannel21.law true).mass (2, 0) -
        (twoTimeChannel21.law true).mass (1, 1) < 0 := by
      have hm := Rhone.Statistics.SelectionInference.TwoTimeTests.minimal_twoTime_witness
        (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum 2 1 (fun _ : Unit => (1 : ℝ))
          (fun _ => 1 / 2) (fun _ => 3 / 4))
      rw [hm] at hsel
      simpa [twoTimeChannel21, twoTimePointLaw, Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum] using hsel
    linarith
  have hsplit : SplitsFiber twoTimeChannel21 (Fiber singleTimeChannel2 false) :=
    ⟨false, rfl, true, singleTime2_collapses_neutral_selected.symm, hne_law⟩
  refine ⟨strictRefinement_of_splits_base_fiber twoTime21_refines_singleTime2
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit,
    singleTime2_collapses_neutral_selected, hsplit, hneut, hsel,
    fun ε => Rhone.Statistics.SelectionInference.TwoTimeTests.twoTime_mispolarization_robust_interior
      le_rfl (by omega) le_rfl ε _ _ _ _ _ hmart,
    fun ε hε => (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTime_mispolarization_bias_top
      le_rfl le_rfl hε _ _ _ _ _ hmart (by norm_num)).2,
    fun N0 N1 N2 s i h0 h1 h2 hi0 hi1 =>
      twoGeneration_selectedEndpointInformation_lt_iff N0 N1 N2 s i h0 h1 h2 hi0 hi1⟩

noncomputable def pairSurvivalClassLaw (A : Coalescent.IslandPairSurvivalRecovery.Kernel2)
    (c : Fin 2)
    (hs2 : 0 ≤ Coalescent.IslandPairSurvivalRecovery.survival A 2 c)
    (hs21 : Coalescent.IslandPairSurvivalRecovery.survival A 2 c ≤
      Coalescent.IslandPairSurvivalRecovery.survival A 1 c)
    (hs1 : Coalescent.IslandPairSurvivalRecovery.survival A 1 c ≤ 1) : Law (Fin 3) where
  mass := fun k =>
    if k = 0 then 1 - Coalescent.IslandPairSurvivalRecovery.survival A 1 c
    else if k = 1 then
      Coalescent.IslandPairSurvivalRecovery.survival A 1 c -
      Coalescent.IslandPairSurvivalRecovery.survival A 2 c
    else Coalescent.IslandPairSurvivalRecovery.survival A 2 c
  nonneg := fun k => by fin_cases k <;> dsimp <;> linarith
  total := by
    rw [Fin.sum_univ_three]
    dsimp
    ring

lemma wfMatrix_survival_bounds (c : Fin 2) :
    0 ≤ Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.wfMatrix 2 c ∧
    Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.wfMatrix 2 c ≤
      Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.wfMatrix 1 c ∧
    Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.wfMatrix 1 c ≤ 1 := by
  fin_cases c <;>
    simp only [Coalescent.IslandPairSurvivalRecovery.survival_two,
      Coalescent.IslandPairSurvivalRecovery.survival_one] <;>
    norm_num [Coalescent.IslandTaggedPairSpectrum.wfMatrix]

lemma mixedMatrix_survival_bounds (c : Fin 2) :
    0 ≤ Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.mixedMatrix 2 c ∧
    Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.mixedMatrix 2 c ≤
      Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.mixedMatrix 1 c ∧
    Coalescent.IslandPairSurvivalRecovery.survival
        Coalescent.IslandTaggedPairSpectrum.mixedMatrix 1 c ≤ 1 := by
  fin_cases c <;>
    simp only [Coalescent.IslandPairSurvivalRecovery.survival_two,
      Coalescent.IslandPairSurvivalRecovery.survival_one] <;>
    norm_num [Coalescent.IslandTaggedPairSpectrum.mixedMatrix]

noncomputable def twoDatePairSurvivalChannel : ObsChannel Bool (Fin 3 × Fin 3) where
  law := fun b =>
    if b then
      prodLaw
        (pairSurvivalClassLaw Coalescent.IslandTaggedPairSpectrum.mixedMatrix 0
          (mixedMatrix_survival_bounds 0).1 (mixedMatrix_survival_bounds 0).2.1
          (mixedMatrix_survival_bounds 0).2.2)
        (pairSurvivalClassLaw Coalescent.IslandTaggedPairSpectrum.mixedMatrix 1
          (mixedMatrix_survival_bounds 1).1 (mixedMatrix_survival_bounds 1).2.1
          (mixedMatrix_survival_bounds 1).2.2)
    else
      prodLaw
        (pairSurvivalClassLaw Coalescent.IslandTaggedPairSpectrum.wfMatrix 0
          (wfMatrix_survival_bounds 0).1 (wfMatrix_survival_bounds 0).2.1
          (wfMatrix_survival_bounds 0).2.2)
        (pairSurvivalClassLaw Coalescent.IslandTaggedPairSpectrum.wfMatrix 1
          (wfMatrix_survival_bounds 1).1 (wfMatrix_survival_bounds 1).2.1
          (wfMatrix_survival_bounds 1).2.2)

theorem split4a_tagged_to_twoDate_pair_survival :
    StrictRefines twoDatePairSurvivalChannel (trivialChannel Bool) ∧
    SplitsFiber twoDatePairSurvivalChannel (Fiber (trivialChannel Bool) false) ∧
    (Coalescent.IslandPairSurvivalRecovery.recover
        (Coalescent.IslandPairSurvivalRecovery.survival
          Coalescent.IslandTaggedPairSpectrum.wfMatrix 1)
        (Coalescent.IslandPairSurvivalRecovery.survival
          Coalescent.IslandTaggedPairSpectrum.wfMatrix 2) =
      Coalescent.IslandTaggedPairSpectrum.wfMatrix ∧
     Coalescent.IslandPairSurvivalRecovery.recover
        (Coalescent.IslandPairSurvivalRecovery.survival
          Coalescent.IslandTaggedPairSpectrum.mixedMatrix 1)
        (Coalescent.IslandPairSurvivalRecovery.survival
          Coalescent.IslandTaggedPairSpectrum.mixedMatrix 2) =
      Coalescent.IslandTaggedPairSpectrum.mixedMatrix) ∧
    (∀ A B : Coalescent.IslandPairSurvivalRecovery.Kernel2,
      Coalescent.IslandPairSurvivalRecovery.survival A 1 0 ≠
        Coalescent.IslandPairSurvivalRecovery.survival A 1 1 →
      Coalescent.IslandPairSurvivalRecovery.survival A 1 =
        Coalescent.IslandPairSurvivalRecovery.survival B 1 →
      Coalescent.IslandPairSurvivalRecovery.survival A 2 =
        Coalescent.IslandPairSurvivalRecovery.survival B 2 → A = B) ∧
    (∃ A B : Coalescent.IslandPairSurvivalRecovery.Kernel2,
      A ≠ B ∧ (∀ i j, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
      (∀ i, Coalescent.IslandPairSurvivalRecovery.survival A 1 i = 1 / 2 ∧
        Coalescent.IslandPairSurvivalRecovery.survival B 1 i = 1 / 2) ∧
      ∀ n, Coalescent.IslandPairSurvivalRecovery.survival A n =
        Coalescent.IslandPairSurvivalRecovery.survival B n) := by
  have hne : twoDatePairSurvivalChannel.law false ≠ twoDatePairSurvivalChannel.law true := by
    intro h
    have h00 := congrArg (fun L : Law (Fin 3 × Fin 3) => L.mass (0, 0)) h
    simp only [twoDatePairSurvivalChannel, ↓reduceIte, Bool.false_eq_true, prodLaw,
      pairSurvivalClassLaw, Coalescent.IslandPairSurvivalRecovery.survival_one] at h00
    norm_num [Coalescent.IslandTaggedPairSpectrum.wfMatrix,
      Coalescent.IslandTaggedPairSpectrum.mixedMatrix] at h00
  have hsplit : SplitsFiber twoDatePairSurvivalChannel (Fiber (trivialChannel Bool) false) :=
    ⟨false, rfl, true, rfl, hne⟩
  refine ⟨strictRefinement_of_splits_base_fiber
      (refines_trivialChannel twoDatePairSurvivalChannel)
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit,
    hsplit,
    Coalescent.IslandPairSurvivalRecovery.physical_pair_recovery,
    fun A B => Coalescent.IslandPairSurvivalRecovery.unique_kernel A B,
    Coalescent.IslandPairSurvivalRecovery.identical_survival_distinct_kernels⟩

inductive FourLeafRegime where
  | exchangeable
  | symmetricIsland
  | strongSeedBank
  deriving DecidableEq

lemma island_V4_bounds {M : ℝ} (hM : 0 < M) :
    0 ≤ (Rhone.Statistics.SelectionInference.TwoTimeTests.islandBalanceCanonical hM).V4 ∧
    (Rhone.Statistics.SelectionInference.TwoTimeTests.islandBalanceCanonical hM).V4 ≤ 1 := by
  have hlt := (Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_one_deme hM
    (Rhone.Statistics.SelectionInference.TwoTimeTests.islandBalanceCanonical hM)).2
  refine ⟨?_, by linarith⟩
  have hQ : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; positivity
  have hdom : 2 * M ≤ Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; nlinarith
  have hdiv : 2 * M / (3 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  change 0 ≤ 1 / 3 - 2 * M / (3 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M)
  linarith

noncomputable def fourLeafTreeShapeChannel (M : ℝ) (hM : 0 < M) :
    ObsChannel FourLeafRegime Bool where
  law := fun r =>
    match r with
    | .exchangeable => bernoulliLaw (1 / 3) (by norm_num) (by norm_num)
    | .symmetricIsland =>
        bernoulliLaw (Rhone.Statistics.SelectionInference.TwoTimeTests.islandBalanceCanonical hM).V4
          (island_V4_bounds hM).1 (island_V4_bounds hM).2
    | .strongSeedBank =>
        bernoulliLaw Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical.x4
          (by norm_num [Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical])
          (by norm_num [Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical])

theorem split4b_coarse_to_fourLeaf_pbal (M : ℝ) (hM : 0 < M) :
    StrictRefines (fourLeafTreeShapeChannel M hM) (trivialChannel FourLeafRegime) ∧
    SplitsFiber (fourLeafTreeShapeChannel M hM)
      ({FourLeafRegime.exchangeable, FourLeafRegime.symmetricIsland} : Set FourLeafRegime) ∧
    SplitsFiber (fourLeafTreeShapeChannel M hM)
      ({FourLeafRegime.exchangeable, FourLeafRegime.strongSeedBank} : Set FourLeafRegime) ∧
    (∀ (p : Rhone.Statistics.SelectionInference.TwoTimeTests.TwoStepBinary → ℝ),
      (∀ (e : Rhone.Statistics.SelectionInference.TwoTimeTests.Pair4) (k : Fin 4) (hk : k ∉ e.1),
        p ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ =
        p ⟨(e, none), fun _ hk' => by cases hk'⟩) →
      0 < Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb p →
      Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb p / Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb p = 1 / 3) := by
  have hisl_ne : (fourLeafTreeShapeChannel M hM).law .exchangeable ≠
      (fourLeafTreeShapeChannel M hM).law .symmetricIsland := by
    intro h
    have hEq := congrArg (fun L : Law Bool => L.mass true) h
    simp only [fourLeafTreeShapeChannel, bernoulliLaw, ↓reduceIte] at hEq
    exact (Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_ne_one_third hM
      (Rhone.Statistics.SelectionInference.TwoTimeTests.islandBalanceCanonical hM)).1 hEq.symm
  have hseed_ne : (fourLeafTreeShapeChannel M hM).law .exchangeable ≠
      (fourLeafTreeShapeChannel M hM).law .strongSeedBank := by
    intro h
    have hEq := congrArg (fun L : Law Bool => L.mass true) h
    simp only [fourLeafTreeShapeChannel, bernoulliLaw, ↓reduceIte] at hEq
    exact (Rhone.Statistics.SelectionInference.TwoTimeTests.seed_bank_pbal_ne_one_third
      Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical).1 hEq.symm
  have hsplit_isl : SplitsFiber (fourLeafTreeShapeChannel M hM)
      ({FourLeafRegime.exchangeable, FourLeafRegime.symmetricIsland} : Set FourLeafRegime) :=
    ⟨.exchangeable, by simp, .symmetricIsland, by simp, hisl_ne⟩
  have hsplit_seed : SplitsFiber (fourLeafTreeShapeChannel M hM)
      ({FourLeafRegime.exchangeable, FourLeafRegime.strongSeedBank} : Set FourLeafRegime) :=
    ⟨.exchangeable, by simp, .strongSeedBank, by simp, hseed_ne⟩
  have hsplit_all : SplitsFiber (fourLeafTreeShapeChannel M hM)
      (Fiber (trivialChannel FourLeafRegime) .exchangeable) :=
    ⟨.exchangeable, rfl, .symmetricIsland, rfl, hisl_ne⟩
  refine ⟨strictRefinement_of_splits_base_fiber
      (refines_trivialChannel (fourLeafTreeShapeChannel M hM))
      (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hsplit_all,
    hsplit_isl, hsplit_seed,
    fun p h3 hpos => Rhone.Statistics.SelectionInference.TwoTimeTests.exchangeable_balanced_prob_eq_one_third p h3 hpos⟩

inductive CandidateModel where
  | neutralBase
  | skewedPolarized
  | stratifiedPair
  | selectedDrift
  | structuredFourLeaf
  deriving DecidableEq

noncomputable def libUnfoldedChannel : ObsChannel CandidateModel (Fin 3) where
  law := fun h =>
    match h with
    | .skewedPolarized => skewedUnfoldedLaw
    | _ => symmetricUnfoldedLaw

noncomputable def libNoisyStrataChannel : ObsChannel CandidateModel Bool where
  law := fun h =>
    match h with
    | .stratifiedPair =>
        (pairAgreementChannel concreteNoisyStrata).law ⟨1, by norm_num⟩
    | _ =>
        (pairAgreementChannel concreteNoisyStrata).law ⟨0, by norm_num⟩

noncomputable def libTwoTimeChannel : ObsChannel CandidateModel (Fin 3 × Fin 2) where
  law := fun h =>
    match h with
    | .selectedDrift => twoTimeChannel21.law true
    | _ => twoTimeChannel21.law false

noncomputable def libFourLeafChannel : ObsChannel CandidateModel Bool where
  law := fun h =>
    match h with
    | .structuredFourLeaf =>
        bernoulliLaw Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical.x4
          (by norm_num [Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical])
          (by norm_num [Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical])
    | _ => bernoulliLaw (1 / 3) (by norm_num) (by norm_num)

noncomputable def libFullAssayChannel : ObsChannel CandidateModel (Fin 5) where
  law := fun h =>
    match h with
    | .neutralBase => detKernel (fun _ : Unit => (0 : Fin 5)) ()
    | .skewedPolarized => detKernel (fun _ : Unit => (1 : Fin 5)) ()
    | .stratifiedPair => detKernel (fun _ : Unit => (2 : Fin 5)) ()
    | .selectedDrift => detKernel (fun _ : Unit => (3 : Fin 5)) ()
    | .structuredFourLeaf => detKernel (fun _ : Unit => (4 : Fin 5)) ()

noncomputable def candidateModelLibrary :
    CandidateLibrary CandidateModel Unit (Fin 5) (trivialChannel CandidateModel) where
  Alphabet := fun i =>
    match i with
    | ⟨0, _⟩ => Fin 3
    | ⟨1, _⟩ => Bool
    | ⟨2, _⟩ => Fin 3 × Fin 2
    | ⟨3, _⟩ => Bool
    | ⟨4, _⟩ => Fin 5
  fintype := fun i =>
    match i with
    | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
    | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)
    | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 3 × Fin 2))
    | ⟨3, _⟩ => inferInstanceAs (Fintype Bool)
    | ⟨4, _⟩ => inferInstanceAs (Fintype (Fin 5))
  channel := fun i =>
    match i with
    | ⟨0, _⟩ => libUnfoldedChannel
    | ⟨1, _⟩ => libNoisyStrataChannel
    | ⟨2, _⟩ => libTwoTimeChannel
    | ⟨3, _⟩ => libFourLeafChannel
    | ⟨4, _⟩ => libFullAssayChannel
  refines := fun i =>
    match i with
    | ⟨0, _⟩ => refines_trivialChannel libUnfoldedChannel
    | ⟨1, _⟩ => refines_trivialChannel libNoisyStrataChannel
    | ⟨2, _⟩ => refines_trivialChannel libTwoTimeChannel
    | ⟨3, _⟩ => refines_trivialChannel libFourLeafChannel
    | ⟨4, _⟩ => refines_trivialChannel libFullAssayChannel
  cost := fun i =>
    match i with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 4
    | ⟨3, _⟩ => 5
    | ⟨4, _⟩ => 12
  cost_nonneg := fun i => by fin_cases i <;> norm_num

private lemma libNoisyStrata_splits :
    libNoisyStrataChannel.law .neutralBase ≠ libNoisyStrataChannel.law .stratifiedPair := by
  intro h
  have ht := congrArg (fun L : Law Bool => L.mass true) h
  dsimp [libNoisyStrataChannel] at ht
  rw [pairAgreement_mass_true, pairAgreement_mass_true] at ht
  have hinj := PairObservationChannel.informative_agreement_injective
    concreteNoisyStrata concreteNoisyStrata_informative ht
  norm_num at hinj

private lemma libTwoTime_splits :
    libTwoTimeChannel.law .neutralBase ≠ libTwoTimeChannel.law .selectedDrift := by
  intro h
  have h0 := congrArg (fun L : Law (Fin 3 × Fin 2) => L.mass (2, 0)) h
  dsimp [libTwoTimeChannel, twoTimeChannel21, twoTimePointLaw, Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb] at h0
  norm_num at h0

private lemma libFourLeaf_splits :
    libFourLeafChannel.law .neutralBase ≠ libFourLeafChannel.law .structuredFourLeaf := by
  intro h
  have hEq := congrArg (fun L : Law Bool => L.mass true) h
  simp only [libFourLeafChannel, bernoulliLaw, ↓reduceIte] at hEq
  exact (Rhone.Statistics.SelectionInference.TwoTimeTests.seed_bank_pbal_ne_one_third
    Rhone.Statistics.SelectionInference.TwoTimeTests.seedBankBalanceCanonical).1 hEq.symm

private lemma pair_fiber_split_iff {X : Type*} [Fintype X] (Φ : ObsChannel CandidateModel X)
    (h : CandidateModel) :
    SplitsFiber Φ ({CandidateModel.neutralBase, h} : Set CandidateModel) ↔
      Φ.law .neutralBase ≠ Φ.law h := by
  constructor
  · rintro ⟨m₁, hm₁, m₂, hm₂, hne⟩
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hne
    · exact hne.symm
    · exact absurd rfl hne
  · intro hne
    exact ⟨.neutralBase, by simp, h, by simp, hne⟩

theorem candidateModelLibrary_four_canonical_splits :
    (∃ iStar : Fin 5, iStar = 0 ∧
      StrictRefines (candidateModelLibrary.channel iStar) (trivialChannel CandidateModel) ∧
      SplitsFiber (candidateModelLibrary.channel iStar)
        ({CandidateModel.neutralBase, CandidateModel.skewedPolarized} : Set CandidateModel) ∧
      candidateModelLibrary.cost iStar = 2 ∧
      ∀ j : Fin 5, SplitsFiber (candidateModelLibrary.channel j)
        ({CandidateModel.neutralBase, CandidateModel.skewedPolarized} : Set CandidateModel) →
        candidateModelLibrary.cost iStar ≤ candidateModelLibrary.cost j) ∧
    (∃ iStar : Fin 5, iStar = 1 ∧
      StrictRefines (candidateModelLibrary.channel iStar) (trivialChannel CandidateModel) ∧
      SplitsFiber (candidateModelLibrary.channel iStar)
        ({CandidateModel.neutralBase, CandidateModel.stratifiedPair} : Set CandidateModel) ∧
      candidateModelLibrary.cost iStar = 3 ∧
      ∀ j : Fin 5, SplitsFiber (candidateModelLibrary.channel j)
        ({CandidateModel.neutralBase, CandidateModel.stratifiedPair} : Set CandidateModel) →
        candidateModelLibrary.cost iStar ≤ candidateModelLibrary.cost j) ∧
    (∃ iStar : Fin 5, iStar = 2 ∧
      StrictRefines (candidateModelLibrary.channel iStar) (trivialChannel CandidateModel) ∧
      SplitsFiber (candidateModelLibrary.channel iStar)
        ({CandidateModel.neutralBase, CandidateModel.selectedDrift} : Set CandidateModel) ∧
      candidateModelLibrary.cost iStar = 4 ∧
      ∀ j : Fin 5, SplitsFiber (candidateModelLibrary.channel j)
        ({CandidateModel.neutralBase, CandidateModel.selectedDrift} : Set CandidateModel) →
        candidateModelLibrary.cost iStar ≤ candidateModelLibrary.cost j) ∧
    (∃ iStar : Fin 5, iStar = 3 ∧
      StrictRefines (candidateModelLibrary.channel iStar) (trivialChannel CandidateModel) ∧
      SplitsFiber (candidateModelLibrary.channel iStar)
        ({CandidateModel.neutralBase, CandidateModel.structuredFourLeaf} :
          Set CandidateModel) ∧
      candidateModelLibrary.cost iStar = 5 ∧
      ∀ j : Fin 5, SplitsFiber (candidateModelLibrary.channel j)
        ({CandidateModel.neutralBase, CandidateModel.structuredFourLeaf} :
          Set CandidateModel) →
        candidateModelLibrary.cost iStar ≤ candidateModelLibrary.cost j) := by
  have hconst : ∀ F : Set CandidateModel, ∀ m₁ ∈ F, ∀ m₂ ∈ F,
      (trivialChannel CandidateModel).law m₁ = (trivialChannel CandidateModel).law m₂ :=
    fun _ _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · let F : Set CandidateModel := {.neutralBase, .skewedPolarized}
    have h0 : SplitsFiber (candidateModelLibrary.channel 0) F :=
      (pair_fiber_split_iff _ _).mpr unfolded_ne_law
    obtain ⟨iStar, href, hsplit, hmin⟩ :=
      nextMeasurementOracle_splits_fiber candidateModelLibrary F (hconst F) ⟨0, h0⟩
    have hiStar : iStar = 0 := by
      have hle := hmin 0 h0
      fin_cases iStar
      · rfl
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
    exact ⟨iStar, hiStar, href, hsplit, by subst hiStar; rfl, hmin⟩
  · let F : Set CandidateModel := {.neutralBase, .stratifiedPair}
    have h1 : SplitsFiber (candidateModelLibrary.channel 1) F :=
      (pair_fiber_split_iff _ _).mpr libNoisyStrata_splits
    obtain ⟨iStar, href, hsplit, hmin⟩ :=
      nextMeasurementOracle_splits_fiber candidateModelLibrary F (hconst F) ⟨1, h1⟩
    have hiStar : iStar = 1 := by
      have hle := hmin 1 h1
      fin_cases iStar
      · exfalso
        have hne := (pair_fiber_split_iff _ _).mp hsplit
        exact hne rfl
      · rfl
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
    exact ⟨iStar, hiStar, href, hsplit, by subst hiStar; rfl, hmin⟩
  · let F : Set CandidateModel := {.neutralBase, .selectedDrift}
    have h2 : SplitsFiber (candidateModelLibrary.channel 2) F :=
      (pair_fiber_split_iff _ _).mpr libTwoTime_splits
    obtain ⟨iStar, href, hsplit, hmin⟩ :=
      nextMeasurementOracle_splits_fiber candidateModelLibrary F (hconst F) ⟨2, h2⟩
    have hiStar : iStar = 2 := by
      have hle := hmin 2 h2
      fin_cases iStar
      · exfalso
        exact ((pair_fiber_split_iff _ _).mp hsplit) rfl
      · exfalso
        exact ((pair_fiber_split_iff _ _).mp hsplit) rfl
      · rfl
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
    exact ⟨iStar, hiStar, href, hsplit, by subst hiStar; rfl, hmin⟩
  · let F : Set CandidateModel := {.neutralBase, .structuredFourLeaf}
    have h3 : SplitsFiber (candidateModelLibrary.channel 3) F :=
      (pair_fiber_split_iff _ _).mpr libFourLeaf_splits
    obtain ⟨iStar, href, hsplit, hmin⟩ :=
      nextMeasurementOracle_splits_fiber candidateModelLibrary F (hconst F) ⟨3, h3⟩
    have hiStar : iStar = 3 := by
      have hle := hmin 3 h3
      fin_cases iStar
      · exfalso
        exact ((pair_fiber_split_iff _ _).mp hsplit) rfl
      · exfalso
        exact ((pair_fiber_split_iff _ _).mp hsplit) rfl
      · exfalso
        exact ((pair_fiber_split_iff _ _).mp hsplit) rfl
      · rfl
      · exfalso; simp [candidateModelLibrary] at hle; norm_num at hle
    exact ⟨iStar, hiStar, href, hsplit, by subst hiStar; rfl, hmin⟩

end Rhone.Statistics.ObservationChannel.CanonicalSplits
