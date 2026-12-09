/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.ARGKingmanLabelledLumping
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.Statistics.ARG.SfsFundamental
public import Rhone.Statistics.SfsMarkedSpectrum

/-!
# Exact harmonic mean of the unfolded marked ARG spectrum at one locus

Source: hudson1983, pp. 188–189; fu1995, eq. (22). -/

@[expose] public section

namespace Rhone.Statistics.ARGKingmanMarkedSfs
open Coalescent Coalescent.TwoLocusGenealogy Coalescent.TypedAncestralChain
open Coalescent.ARGKingmanLabelledLumping MarkovChain Finset MeasureTheory
open scoped Matrix NNReal

noncomputable def legalRoots (n : ℕ) : Finset (State n) :=
  open Classical in univ.filter fun x => x.val ∈ ARGSfsFundamental.stopped n

theorem mem_legalRoots {n : ℕ} {x : State n} :
    x ∈ legalRoots n ↔ x.val ∈ ARGSfsFundamental.stopped n := by
  classical
  simp [legalRoots]

noncomputable def legalStopped (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (State n) where
  Q L M := if L ∈ legalRoots n then 0 else (legalChain n ρ hρ).Q L M
  off_diag_nonneg L M h := by
    split_ifs
    · rfl
    · exact (legalChain n ρ hρ).off_diag_nonneg _ _ h
  row_sum L := by
    by_cases h : L ∈ legalRoots n
    · simp [h]
    · simp only [ite_eq_right h]
      exact (legalChain n ρ hρ).row_sum L

theorem legalStopped_absorbs (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (legalStopped n ρ hρ).jumpChain.IsAbsorbingSet (legalRoots n) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  simp [legalStopped, RateChain.rate, hx]

theorem legalStopped_adj_coal {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L : State n} {p q : Lin n} (hp : p ∈ L.val) (hq : q ∈ L.val.erase p) :
    (legalStopped n ρ hρ).Adj L ⟨coalL L.val p q, legal_coal L.property hp hq⟩ := by
  have h := ARGSfsFundamental.stoppedChain_adj_coal ρ hρ hp hq
  refine ⟨fun e => h.1 (congrArg Subtype.val e), ?_⟩
  have he := h.2
  change 0 < (if L.val ∈ ARGSfsFundamental.stopped n then 0 else
    (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val (coalL L.val p q)) at he
  change 0 < (if L ∈ legalRoots n then 0 else
    (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val (coalL L.val p q))
  simpa only [mem_legalRoots] using he

theorem legalStopped_reaches (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (legalStopped n ρ hρ).jumpChain.Reaches (legalRoots n) := by
  apply RateChain.reaches_of_reflTransGen
  intro L
  induction hn : L.val.card using Nat.strong_induction_on generalizing L with
  | h m ih =>
      by_cases hb : L ∈ legalRoots n
      · exact ⟨L, hb, Relation.ReflTransGen.refl⟩
      · have hm : 1 < L.val.card :=
          lt_of_not_ge (fun h => hb (mem_legalRoots.mpr (ARGSfsFundamental.mem_stopped.mpr h)))
        obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hm
        have hqe : q ∈ L.val.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
        let K : State n := ⟨coalL L.val p q, legal_coal L.property hp hqe⟩
        have hk : K.val.card < L.val.card := PartitionCarryingChain.card_coalL_lt hp hqe
        obtain ⟨J, hJ, hpJ⟩ := ih _ (hn ▸ hk) K rfl
        exact ⟨J, hJ, (Relation.ReflTransGen.single (legalStopped_adj_coal ρ hρ hp hqe)).trans hpJ⟩

theorem legalStopped_rate_ne_zero {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L : State n} (hL : L ∉ legalRoots n) : (legalStopped n ρ hρ).rate L ≠ 0 := by
  have hm : 1 < L.val.card :=
    lt_of_not_ge (fun h => hL (mem_legalRoots.mpr (ARGSfsFundamental.mem_stopped.mpr h)))
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hm
  exact (RateChain.rate_pos_of_adj (legalStopped_adj_coal ρ hρ hp (mem_erase.mpr ⟨hpq.symm,hq⟩))).ne'

theorem raw_expectedCost_eq_legal {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (c : ARGSfsFundamental.States n → ℝ) :
    (fun L : State n => (ARGSfsFundamental.stoppedChain n ρ hρ).expectedCost
      (ARGSfsFundamental.stopped n) c L.val) =
      (legalStopped n ρ hρ).expectedCost (legalRoots n) (fun L => c L.val) := by
  let R := ARGSfsFundamental.stoppedChain n ρ hρ
  let A := ARGSfsFundamental.stopped n
  let u := R.expectedCost A c
  have hA := ARGSfsFundamental.stoppedChain_absorbs n ρ hρ
  have hR := ARGSfsFundamental.stoppedChain_reaches n ρ hρ
  apply RateChain.eq_expectedCost_of_generator (legalStopped_absorbs n ρ hρ)
    (legalStopped_reaches n ρ hρ) (fun _ hL => legalStopped_rate_ne_zero ρ hρ hL)
  · intro L hL
    exact RateChain.expectedCost_of_mem hA (mem_legalRoots.mp hL) c
  · intro L hL
    have hL' : L.val ∉ A := fun h => hL (mem_legalRoots.mpr h)
    have he := RateChain.expectedCost_generator hA hR c hL'
      (ARGSfsFundamental.stoppedChain_rate_pos ρ hρ hL').ne'
    have hs := sum_legal ρ hρ L u
    have h₁ : (∑ M : State n, (legalStopped n ρ hρ).Q L M * u M.val) =
        ∑ M : State n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M.val * u M.val := by
      simp [legalStopped, hL, legalChain]
    have h₂ : (∑ M : ARGSfsFundamental.States n, R.Q L.val M * u M) =
        ∑ M : ARGSfsFundamental.States n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M * u M := by
      have hx : L.val ∉ ARGSfsFundamental.stopped n := hL'
      simp only [R, ARGSfsFundamental.stoppedChain, ite_eq_right hx]
    exact h₁.trans (hs.trans (h₂.symm.trans he))

theorem reward_projectA {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (L : State n) :
    ARGSfsFundamental.binReward 0 i L.val = sfsBlockCount n i (projectA L) := by
  classical
  let π := projectA L
  let D := π.parts.filter (fun B => B.card = i)
  let E := (univ : Finset (ARGSfsFundamental.MarkerClade n)).filter (fun s =>
    s.1 = 0 ∧ s.2.val.card = i ∧
      s.2.val ∈ ARGSfsFundamental.localParts s.1 L.val)
  have hproper (B : Finset (Fin n)) (hB : B ∈ D) :
      B ∈ (univ.filter (fun B : Finset (Fin n) => B.Nonempty ∧ B ≠ univ)) := by
    have hsz : B.card = i := (mem_filter.mp hB).2
    refine mem_filter.mpr ⟨mem_univ _, card_pos.mp (by omega), ?_⟩
    intro h
    rw [h, card_univ, Fintype.card_fin] at hsz
    omega
  let e (B : Finset (Fin n)) (hB : B ∈ D) : ARGSfsFundamental.MarkerClade n :=
    (0, ⟨B, hproper B hB⟩)
  have hcard : D.card = E.card := by
    apply card_bij e
    · intro B hB
      have h := mem_filter.mp hB
      refine mem_filter.mpr ⟨mem_univ _,rfl,h.2,?_⟩
      change B ∈ ARGSfsFundamental.localParts 0 L.val
      simpa [ARGSfsFundamental.localParts, π, projectA] using h.1
    · intro a ha b hb hab
      exact congrArg (fun s : ARGSfsFundamental.MarkerClade n => s.2.val) hab
    · rintro ⟨l,B⟩ hs
      obtain ⟨-,hl,hbi,hmem⟩ := mem_filter.mp hs
      change l = (0 : Fin 2) at hl
      subst l
      have hB : B.val ∈ D := mem_filter.mpr
        ⟨by simpa [ARGSfsFundamental.localParts, π, projectA] using hmem,hbi⟩
      exact ⟨B.val,hB,rfl⟩
  rw [ARGSfsFundamental.binReward_eq_card]
  have hD : sfsBlockCount n i π = (D.card : ℝ) := by
    rw [sfsBlockCount, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro B _
    split_ifs <;> norm_num
  rw [hD, hcard]

theorem projectA_coalesced_of_legalRoot {n : ℕ} {L : State n} (hL : L ∈ legalRoots n) :
    projectA L ∈ coalescedPartitions (Fin n) := by
  rw [mem_coalescedPartitions]
  have hcard : (projectA L).parts.card ≤ L.val.card :=
    card_image_le.trans (card_le_card (carA_subset L.val))
  exact hcard.trans (ARGSfsFundamental.mem_stopped.mp (mem_legalRoots.mp hL))

private noncomputable def potential (n i : ℕ) (π : Parts n) : ℝ :=
  sfsWeightPotential (fun B : Finset (Fin n) => if B.card = i then 1 else 0) π

private theorem potential_bot {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    potential n i ⊥ = 2 / (i : ℝ) := by
  classical
  unfold potential
  rw [sfsWeightPotential_bot]
  have hterm (B : Finset (Fin n)) :
      (if B.card = i then (1 : ℝ) else 0) * sfsCladeCoeff n B.card =
        if B.card = i then sfsCladeCoeff n i else 0 := by
    split_ifs with h <;> simp [h]
  simp_rw [hterm]
  rw [← sum_filter, sum_const, nsmul_eq_mul, univ_filter_card_eq, card_powersetCard,
    card_univ, Fintype.card_fin, choose_mul_sfsCladeCoeff hi hin]

private theorem potential_closed {n i : ℕ} (π : Parts n) (hp : π ∈ coalescedPartitions (Fin n)) :
    potential n i π = 0 :=
  sfsWeightPotential_coalesced _ hp

private theorem sfsBlockCount_coalesced {n i : ℕ} (hin : i < n) (π : Parts n)
    (hp : π ∈ coalescedPartitions (Fin n)) : sfsBlockCount n i π = 0 := by
  have htop : π = ⊤ := finpartition_eq_top_of_card_parts_le_one π (mem_coalescedPartitions.mp hp)
  subst π
  unfold sfsBlockCount
  apply sum_eq_zero
  intro B hB
  have hU : B = (univ : Finset (Fin n)) :=
    mem_singleton.mp ((Finpartition.parts_top_subset _) hB)
  rw [hU, card_univ, Fintype.card_fin, ite_eq_right (ne_of_gt hin)]

theorem expectedCost_raw_bin_eq {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ARGSfsFundamental.stoppedChain n ρ hρ).expectedCost (ARGSfsFundamental.stopped n)
      (ARGSfsFundamental.binReward 0 i) (IntervalCounts.startState n) = 2 / (i : ℝ) := by
  classical
  let c := ARGSfsFundamental.binReward (n := n) 0 i
  let L₀ := sampleStart n
  have hL : (fun L : State n => potential n i (projectA L)) =
      (legalStopped n ρ hρ).expectedCost (legalRoots n) (fun L => c L.val) := by
    apply RateChain.eq_expectedCost_of_generator (legalStopped_absorbs n ρ hρ)
      (legalStopped_reaches n ρ hρ) (fun _ hL => legalStopped_rate_ne_zero ρ hρ hL)
    · intro L hL
      exact potential_closed _ (projectA_coalesced_of_legalRoot hL)
    · intro L hL
      have hrow : (∑ M : State n, (legalStopped n ρ hρ).Q L M * potential n i (projectA M)) =
          (∑ M : State n, (legalChain n ρ hρ).Q L M * potential n i (projectA M)) := by
        simp [legalStopped, hL]
      rw [hrow, generator_projectA]
      change (∑ σ, (partitionChain (Fin n)).Q (projectA L) σ * potential n i σ) = -c L.val
      rw [show c L.val = sfsBlockCount n i (projectA L) from reward_projectA hi hin L]
      by_cases hP : projectA L ∈ coalescedPartitions (Fin n)
      · rw [sfsBlockCount_coalesced hin _ hP, neg_zero]
        have hn : (projectA L) = ⊤ :=
          finpartition_eq_top_of_card_parts_le_one _ (mem_coalescedPartitions.mp hP)
        apply sum_eq_zero
        intro σ _
        by_cases hs : σ = projectA L
        · rw [hs, potential_closed _ hP, mul_zero]
        · have hmem : σ ∉ merges (⊤ : Parts n) := fun h =>
            hs ((top_le_iff.mp (le_of_mem_merges h)).trans hn.symm)
          have hσ : σ ≠ (⊤ : Parts n) := fun e => hs (e.trans hn.symm)
          rw [hn, partitionChain_Q, partitionQ, ite_eq_right hmem, ite_eq_right hσ,
            sub_zero, zero_mul]
      · exact sfsWeightPotential_generator _ (by have := mt mem_coalescedPartitions.mpr hP; omega)
  have hr := congrFun (raw_expectedCost_eq_legal ρ hρ c) L₀
  change (ARGSfsFundamental.stoppedChain n ρ hρ).expectedCost (ARGSfsFundamental.stopped n)
    c L₀.val = _
  rw [hr, ← congrFun hL L₀]
  change potential n i (projectA (sampleStart n)) = _
  rw [projectA_sampleStart, potential_bot hi hin]

theorem mean_first_locus {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) :
    (∫ z, ARGSfsFundamental.binCount 0 i z.2
      ∂ARGSfsFundamental.markedLaw ρ hρ θ (IntervalCounts.startState n)) = (θ 0 : ℝ) / i := by
  have hn : 2 ≤ n := by omega
  rw [ARGSfsFundamental.mean_startState_binCount hn]
  rw [← RateChain.expectedCost_eq_inverse_transientGenerator
    (ARGSfsFundamental.stoppedChain_absorbs n ρ hρ)
    (ARGSfsFundamental.stoppedChain_reaches n ρ hρ)
    (fun x hx => (ARGSfsFundamental.stoppedChain_rate_pos ρ hρ hx).ne')
    (ARGSfsFundamental.binReward 0 i)]
  change (θ 0 : ℝ) / 2 *
    ((ARGSfsFundamental.stoppedChain n ρ hρ).expectedCost (ARGSfsFundamental.stopped n)
      (ARGSfsFundamental.binReward 0 i) (IntervalCounts.startState n)) = _
  rw [expectedCost_raw_bin_eq hi hin ρ hρ]
  ring

theorem mean_first_locus_singletons {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) :
    (∫ z, ARGSfsFundamental.binCount 0 1 z.2
      ∂ARGSfsFundamental.markedLaw ρ hρ θ (IntervalCounts.startState n)) = (θ 0 : ℝ) := by
  rw [mean_first_locus (by decide) (by omega) ρ hρ θ, Nat.cast_one, div_one]

theorem same_first_locus_mean {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (ρ ρ' : ℝ) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (θ θ' : Fin 2 → ℝ≥0)
    (hθ : θ 0 = θ' 0) :
    (∫ z, ARGSfsFundamental.binCount 0 i z.2
      ∂ARGSfsFundamental.markedLaw ρ hρ θ (IntervalCounts.startState n)) =
    (∫ z, ARGSfsFundamental.binCount 0 i z.2
      ∂ARGSfsFundamental.markedLaw ρ' hρ' θ' (IntervalCounts.startState n)) := by
  rw [mean_first_locus hi hin ρ hρ θ, mean_first_locus hi hin ρ' hρ' θ', hθ]

theorem singleton_mean_eq_iff {n : ℕ} (hn : 2 ≤ n)
    (ρ ρ' : ℝ) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (θ θ' : Fin 2 → ℝ≥0) :
    (∫ z, ARGSfsFundamental.binCount 0 1 z.2
      ∂ARGSfsFundamental.markedLaw ρ hρ θ (IntervalCounts.startState n)) =
    (∫ z, ARGSfsFundamental.binCount 0 1 z.2
      ∂ARGSfsFundamental.markedLaw ρ' hρ' θ' (IntervalCounts.startState n)) ↔ θ 0 = θ' 0 := by
  rw [mean_first_locus_singletons hn ρ hρ θ, mean_first_locus_singletons hn ρ' hρ' θ']
  exact NNReal.coe_inj

end Rhone.Statistics.ARGKingmanMarkedSfs
