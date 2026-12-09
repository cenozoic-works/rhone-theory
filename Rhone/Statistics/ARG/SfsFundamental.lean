/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusArgJumpHold
public import Rhone.Coalescent.PartitionCarryingChain.Phi
public import Rhone.Coalescent.MarginalLumping.SecondLocusLumping
public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.RateReach
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit

/-!
# Fundamental-matrix means for the marked finite-sample two-locus ARG

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16; hudson1983, pp. 188–189. -/

@[expose] public section

namespace Rhone.Statistics.ARGSfsFundamental
open Coalescent Coalescent.TwoLocusGenealogy Coalescent.IntervalCounts
open Coalescent.TypedAncestralChain
open MarkovChain Finset MeasureTheory ProbabilityTheory
open Rhone.Probability
open scoped ENNReal NNReal

abbrev States (n : ℕ) := Finset (Lin n)

def stopped (n : ℕ) : Finset (States n) := univ.filter fun L => L.card ≤ 1

theorem mem_stopped {n : ℕ} {L : States n} : L ∈ stopped n ↔ L.card ≤ 1 := by simp [stopped]

noncomputable def stoppedChain (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (States n) where
  Q L M := if L ∈ stopped n then 0 else (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L M
  off_diag_nonneg := by
    intro L M h
    split_ifs
    · rfl
    · exact (argRateChain 0 0 ρ le_rfl le_rfl hρ).off_diag_nonneg _ _ h
  row_sum := by
    intro L
    by_cases h : L ∈ stopped n
    · simp [h]
    · simp only [ite_eq_right h]
      exact (argRateChain (n := n) 0 0 ρ le_rfl le_rfl hρ).row_sum L

theorem stoppedChain_transient_entry (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (x y : FinChain.Transient (stopped n)) :
    (stoppedChain n ρ hρ).transientGenerator (stopped n) x y =
      (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q x.val y.val := by
  exact ite_eq_right x.property

theorem stoppedChain_absorbs (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (stoppedChain n ρ hρ).jumpChain.IsAbsorbingSet (stopped n) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro L hL
  simp [RateChain.rate, stoppedChain, hL]

theorem stoppedChain_adj_coal {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L : States n} {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L.erase p) :
    (stoppedChain n ρ hρ).Adj L (coalL L p q) := by
  have hne : L ≠ coalL L p q := (coalL_ne hp hq).symm
  have hL : L ∉ stopped n := by
    rw [mem_stopped, not_le]
    exact one_lt_card_iff.mpr ⟨p, q, hp, mem_of_mem_erase hq, (ne_of_mem_erase hq).symm⟩
  refine ⟨hne, ?_⟩
  change 0 < if L ∈ stopped n then 0 else (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L (coalL L p q)
  rw [ite_eq_right hL, argRateChain_Q_of_ne le_rfl le_rfl hρ hne]
  rw [stepU]
  simp only [zero_mul, add_zero]
  have hcoal : (1 : ℝ) ≤ ∑ a ∈ L, ∑ b ∈ L.erase a,
      (if coalL L a b = coalL L p q then (1 : ℝ) else 0) := by
    have hnon (a b : Lin n) : 0 ≤ (if coalL L a b = coalL L p q then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hinner : (1 : ℝ) ≤ ∑ b ∈ L.erase p,
        (if coalL L p b = coalL L p q then (1 : ℝ) else 0) := by
      have h := single_le_sum (fun b _ => hnon p b) hq
      simpa using h
    exact hinner.trans (single_le_sum (fun a _ => sum_nonneg fun b _ => hnon a b) hp)
  have hrec : 0 ≤ ρ * ∑ a ∈ carC L, (if recL L a = coalL L p q then (1 : ℝ) else 0) :=
    mul_nonneg hρ (sum_nonneg fun a _ => by split_ifs <;> norm_num)
  linarith

theorem stoppedChain_reaches (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (stoppedChain n ρ hρ).jumpChain.Reaches (stopped n) := by
  apply RateChain.reaches_of_reflTransGen
  intro L
  induction hn : L.card using Nat.strong_induction_on generalizing L with
  | h m ih =>
      by_cases hb : L ∈ stopped n
      · exact ⟨L, hb, Relation.ReflTransGen.refl⟩
      · have hm : 1 < L.card := lt_of_not_ge (fun h => hb (mem_stopped.mpr h))
        obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hm
        have hqe : q ∈ L.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
        have hlt := Coalescent.PartitionCarryingChain.card_coalL_lt hp hqe
        obtain ⟨K, hK, hpK⟩ := ih _ (hn ▸ hlt) (coalL L p q) rfl
        exact ⟨K, hK, (Relation.ReflTransGen.single (stoppedChain_adj_coal ρ hρ hp hqe)).trans hpK⟩

theorem stoppedChain_rate_pos {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L : States n} (hL : L ∉ stopped n) :
    0 < (stoppedChain n ρ hρ).rate L := by
  have hm : 1 < L.card := lt_of_not_ge fun h => hL (mem_stopped.mpr h)
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hm
  exact RateChain.rate_pos_of_adj (stoppedChain_adj_coal ρ hρ hp (mem_erase.mpr ⟨hpq.symm, hq⟩))

abbrev ProperClade (n : ℕ) := (Finset.univ.filter
  (fun c : Finset (Fin n) => c.Nonempty ∧ c ≠ Finset.univ) : Finset (Finset (Fin n)))

abbrev MarkerClade (n : ℕ) := Fin 2 × ProperClade n

def localParts {n : ℕ} (l : Fin 2) (L : States n) : Finset (Finset (Fin n)) :=
  if l = 0 then Coalescent.TypedAncestralChain.partA L else Coalescent.MarginalLumping.partB L

def cladeReward {n : ℕ} (s : MarkerClade n) (L : States n) : ℝ :=
  if s.2.val ∈ localParts s.1 L then 1 else 0

theorem cladeReward_nonneg {n : ℕ} (s : MarkerClade n) (L : States n) :
    0 ≤ cladeReward s L := by
  unfold cladeReward
  split_ifs <;> norm_num

theorem cladeReward_zero_at_global_root {n : ℕ} (s : MarkerClade n) {L : States n}
    (hL : L ∈ stopped n) (hA : coverA L = univ) (hB : coverB L = univ) :
    cladeReward s L = 0 := by
  have hcard := mem_stopped.mp hL
  have hproper : s.2.val ≠ (univ : Finset (Fin n)) := (mem_filter.mp s.2.property).2.2
  have hsingle (p : Lin n) (hp : p ∈ L) : L = {p} := by
    ext t
    simp only [mem_singleton]
    exact ⟨fun ht => card_le_one.mp hcard t ht p hp, fun h => h.symm ▸ hp⟩
  unfold cladeReward
  apply ite_eq_right
  intro h
  unfold localParts at h
  split_ifs at h
  · obtain ⟨p, hp, he⟩ := Coalescent.TypedAncestralChain.mem_partA.mp h
    rw [hsingle p (mem_carA.mp hp).1] at hA
    exact hproper (he.symm.trans (by simpa only [coverA, singleton_biUnion] using hA))
  · obtain ⟨p, hp, he⟩ := Coalescent.MarginalLumping.mem_partB.mp h
    rw [hsingle p (mem_carB.mp hp).1] at hB
    exact hproper (he.symm.trans (by simpa only [coverB, singleton_biUnion] using hB))

def binWeight {n : ℕ} (l : Fin 2) (i : ℕ) (s : MarkerClade n) : ℝ :=
  if s.1 = l ∧ s.2.val.card = i then 1 else 0

theorem binWeight_nonneg {n : ℕ} (l : Fin 2) (i : ℕ) (s : MarkerClade n) :
    0 ≤ binWeight l i s := by
  unfold binWeight
  split_ifs <;> norm_num

def binReward {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) : ℝ :=
  ∑ s : MarkerClade n, binWeight l i s * cladeReward s L

theorem binReward_nonneg {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) :
    0 ≤ binReward l i L :=
  sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (cladeReward_nonneg s L)

theorem binReward_eq_card {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) :
    binReward l i L =
      ((univ.filter fun s : MarkerClade n =>
        s.1 = l ∧ s.2.val.card = i ∧ s.2.val ∈ localParts s.1 L).card : ℝ) := by
  classical
  rw [binReward, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  unfold binWeight cladeReward
  by_cases h : s.1 = l ∧ s.2.val.card = i <;>
    by_cases h' : s.2.val ∈ localParts s.1 L <;> simp [h, h']

abbrev Path (n : ℕ) := (ℕ → States n) × (ℕ → ℝ)

noncomputable def exposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (s : MarkerClade n) (p : Path n) : ℝ≥0∞ :=
  (stoppedChain n ρ hρ).costBefore (stopped n) (cladeReward s) p

theorem sum_binExposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (l : Fin 2) (i : ℕ) (p : Path n) :
    (∑ s : MarkerClade n, ENNReal.ofReal (binWeight l i s) * exposure ρ hρ s p) =
      (stoppedChain n ρ hρ).costBefore (stopped n) (binReward l i) p := by
  classical
  let R := stoppedChain n ρ hρ
  let A := stopped n
  let f (s : MarkerClade n) (k : ℕ) :=
    ENNReal.ofReal (binWeight l i s) *
      (if p.1 k ∈ A then 0 else ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k))
  calc
    _ = ∑' s : MarkerClade n, ∑' k : ℕ, f s k := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro s _
      exact (ENNReal.tsum_mul_left).symm
    _ = ∑' k : ℕ, ∑' s : MarkerClade n, f s k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ s, f s k) =
        if p.1 k ∈ A then 0 else ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k)
      by_cases ht : p.1 k ∈ A
      · simp [f, ht]
      · by_cases hh : 0 ≤ R.holdTime p k
        · simp only [f, ht, ite_false]
          simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg l i _)]
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, binReward]
          · exact fun s _ => mul_nonneg (binWeight_nonneg l i s)
              (mul_nonneg (cladeReward_nonneg s _) hh)
        · have hs (s : MarkerClade n) :
              ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (cladeReward_nonneg s _) (le_of_not_ge hh))
          have hb : ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (binReward_nonneg l i _) (le_of_not_ge hh))
          simp [f, ht, hs, hb]

noncomputable def markKernel (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    Kernel (Path n) (MarkerClade n → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerClade n) 1).comap
    (fun p s => (θ s.1 : ℝ) / 2 * (exposure ρ hρ s p).toReal)
    (measurable_pi_iff.mpr fun s =>
      ((stoppedChain n ρ hρ).measurable_costBefore (stopped n)
        (cladeReward s)).ennreal_toReal.const_mul _)

instance (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    IsMarkovKernel (markKernel n ρ hρ θ) := by
  unfold markKernel
  infer_instance

noncomputable def markedLaw {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0)
    (x : States n) : Measure (Path n × (MarkerClade n → ℕ)) :=
  (stoppedChain n ρ hρ).jumpHoldLaw x ⊗ₘ markKernel n ρ hρ θ

abbrev Site {n : ℕ} (counts : MarkerClade n → ℕ) := (s : MarkerClade n) × Fin (counts s)

def alleleAt {n : ℕ} {counts : MarkerClade n → ℕ} (site : Site counts) (j : Fin n) : Bool :=
  decide (j ∈ site.1.2.val)

noncomputable def binCount {n : ℕ} (l : Fin 2) (i : ℕ) (counts : MarkerClade n → ℕ) : ℝ :=
  ∑ s : MarkerClade n, binWeight l i s * (counts s : ℝ)

theorem binCount_eq_siteSum {n : ℕ} (l : Fin 2) (i : ℕ) (counts : MarkerClade n → ℕ) :
    binCount l i counts = ∑ site : Site counts,
      if site.1.1 = l ∧ (univ.filter fun j : Fin n => alleleAt site j = true).card = i
      then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold binCount
  apply sum_congr rfl
  intro s _
  have he (k : Fin (counts s)) :
      (univ.filter fun j : Fin n => alleleAt (⟨s,k⟩ : Site counts) j = true) = s.2.val := by
    ext j
    simp [alleleAt]
  simp_rw [he]
  by_cases h : s.1 = l ∧ s.2.val.card = i <;> simp [binWeight, h]

open scoped Matrix in
private theorem integrable_mean_binCount_eq_inverse {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) (x : FinChain.Transient (stopped n)) :
    Integrable (fun z => binCount l i z.2) (markedLaw ρ hρ θ x.val) ∧
      (∫ z, binCount l i z.2 ∂markedLaw ρ hρ θ x.val) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n) => binReward l i y.val) x) := by
  classical
  let R := stoppedChain n ρ hρ
  let A := stopped n
  let μ := R.jumpHoldLaw x
  let K := markKernel n ρ hρ θ
  let T := R.costBefore A (binReward l i)
  have hA := stoppedChain_absorbs n ρ hρ
  have hR := stoppedChain_reaches n ρ hρ
  have hpos (s : States n) (hs : s ∉ A) : R.rate s ≠ 0 :=
    (stoppedChain_rate_pos ρ hρ hs).ne'
  have hT : Measurable T := R.measurable_costBefore A (binReward l i)
  have hEt : (∫⁻ p, T p ∂μ) = ENNReal.ofReal (R.expectedCost A (binReward l i) x) :=
    RateChain.lintegral_costBefore hA hR (binReward_nonneg l i) x
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable (hEt.trans_ne ENNReal.ofReal_ne_top)
  have hfin : ∀ᵐ p ∂μ, ∀ s : MarkerClade n, exposure ρ hρ s p < ⊤ := by
    rw [ae_all_iff]
    intro s
    apply ae_lt_top (R.measurable_costBefore A (cladeReward s))
    rw [RateChain.lintegral_costBefore hA hR (cladeReward_nonneg s) x]
    exact ENNReal.ofReal_ne_top
  let rates (p : Path n) (s : MarkerClade n) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (exposure ρ hρ s p).toReal)
  have hk (p : Path n) : K p = Measure.pi (fun s => poissonMeasure (1 * rates p s)) := rfl
  have hmean : (fun p => ∫ counts, binCount l i counts ∂K p) =ᵐ[μ]
      (fun p => ((θ l : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold binCount
    rw [pi_poisson_integral_weighted_count]
    simp only [one_mul]
    have hr (s : MarkerClade n) : (rates p s : ℝ) =
        ((θ s.1 : ℝ) / 2) * (exposure ρ hρ s p).toReal := Real.coe_toNNReal _ (by positivity)
    simp_rw [hr]
    have hs (s : MarkerClade n) :
        binWeight l i s * ((θ s.1 : ℝ) / 2 * (exposure ρ hρ s p).toReal) =
          ((θ l : ℝ) / 2) * (binWeight l i s * (exposure ρ hρ s p).toReal) := by
      by_cases hh : s.1 = l ∧ s.2.val.card = i
      · simp [binWeight, hh]
      · simp [binWeight, hh]
    simp_rw [hs]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (sum_binExposure ρ hρ l i p)
    rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp s).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg l i _)] at h
    exact h
  have hobs : Measurable (fun z : Path n × (MarkerClade n → ℕ) => binCount l i z.2) :=
    (Measurable.of_discrete (f := binCount l i)).comp measurable_snd
  have hi : Integrable (fun z => binCount l i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (binWeight l i)
    · have hn (counts : MarkerClade n → ℕ) : 0 ≤ binCount l i counts :=
        sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn _)]
      exact (hiT.const_mul ((θ l : ℝ) / 2)).congr hmean.symm
  refine ⟨hi, ?_⟩
  change (∫ z, binCount l i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT (hEt.trans_ne ENNReal.ofReal_ne_top)), hEt,
    ENNReal.toReal_ofReal (R.expectedCost_nonneg A (binReward_nonneg l i) x)]
  congr 1
  exact congrFun (RateChain.expectedCost_eq_inverse_transientGenerator hA hR hpos (binReward l i)) x

theorem integrable_binCount {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) (x : FinChain.Transient (stopped n)) :
    Integrable (fun z => binCount l i z.2) (markedLaw ρ hρ θ x.val) :=
  (integrable_mean_binCount_eq_inverse ρ hρ θ l i x).1

open scoped Matrix in
theorem mean_binCount_eq_inverse {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) (x : FinChain.Transient (stopped n)) :
    (∫ z, binCount l i z.2 ∂markedLaw ρ hρ θ x.val) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n) => binReward l i y.val) x) :=
  (integrable_mean_binCount_eq_inverse ρ hρ θ l i x).2

theorem startState_transient {n : ℕ} (hn : 2 ≤ n) : startState n ∉ stopped n := by
  have hcard : (startState n).card = n := by
    unfold startState
    rw [card_image_of_injective _]
    · simp
    · intro i j h
      exact singleton_inj.mp (congrArg Prod.fst h)
  rw [mem_stopped, hcard]
  omega

open scoped Matrix in
theorem mean_startState_binCount {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    (∫ z, binCount l i z.2 ∂markedLaw ρ hρ θ (startState n)) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n) => binReward l i y.val)
            ⟨startState n, startState_transient hn⟩) :=
  mean_binCount_eq_inverse ρ hρ θ l i ⟨startState n, startState_transient hn⟩

end Rhone.Statistics.ARGSfsFundamental
