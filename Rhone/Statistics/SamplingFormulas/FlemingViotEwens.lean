/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensRankedPaintbox
public import Rhone.Coalescent.ExchangeablePartition.EwensDirectingLawDust
public import Rhone.Coalescent.TwoLocusProcess
public import Rhone.Coalescent.TwoLocusStationaryUniqueness
public import Rhone.Probability.InfiniteAlleles.Esf
public import Rhone.Statistics.TwoLocusEwens

/-!
# Ewens sampling formula for the neutral Fleming–Viot process with parent-independent mutation

For every mutation parameter `θ > 0`, this module establishes the Ewens sampling formula for the
neutral Fleming–Viot process with parent-independent mutation rate `θ / 2` per lineage under both
interpretations:

1. **Measure-valued Poisson–Dirichlet(`θ`) equilibrium**: There exists a unique probability law
   `ρ` on `RankedMass` supported on purely atomic probability measures (zero dust, `s.1 0 = 0`
   `ρ`-a.e.) whose `n`-sample allelic partition law equals `Rhone.Probability.esf θ p`
   (`n! / θ^(n) * ∏_j (θ / j)^{a_j} / a_j!`) and matches the marked Kingman coalescent dual
   `Rhone.Statistics.markedKingman_allelicPartition_real`.
2. **Finite-type `K`-allele Fleming–Viot diffusion limit (`K → ∞`)**: For every `K ≥ 1`, the
   neutral `K`-type Fleming–Viot diffusion with uniform parent-independent mutation (`π_i = 1 / K`)
   admits a stationary continuous-time path process `(ν_K, P_K)` with unique stationary law `ν_K`,
   exact finite-`K` equilibrium sample partition probabilities summing to `1`, and `K → ∞` limit
   equal to `Rhone.Probability.esf θ p`.

Source: berestycki2009, sec. 2.2.2, Thm 2.3, pp. 44–45; sec. 2.3.2, Thm 2.9, eq. (40), pp. 55–56;
sec. 3.3.1, pp. 90–92; ewens1972, eqs. (23), (29)–(30), pp. 95, 100–102; ethier_kurtz1986, ch. 4.
-/

@[expose] public section

namespace Rhone.Probability.FlemingViotEwens

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Coalescent.ExchangeablePartition
open Rhone.Diffusion Rhone.Probability Rhone.Probability.InfiniteAlleles Rhone.Statistics
open scoped NNReal ENNReal ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

section MeasureValuedEquilibrium

/-- The Chinese Restaurant Process labelled partition probability equals `ENNReal.ofReal` of the
labelled Ewens weight `esfPart n θ P.parts`. -/
theorem crpPartition_apply_eq_esfPart {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    crpPartition hθ n P = ENNReal.ofReal (esfPart n θ P.parts) := by
  rw [crpPartition_apply hθ n P, esfPart_parts n θ P]

/-- For every `θ > 0` and `p : Nat.Partition n`, summing `esfPart n θ P.parts` over all set
partitions of `Fin n` with block-size multiset `p.parts` recovers `esf θ p`. -/
theorem sum_finpartition_esfPart_eq_esf {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (p : Nat.Partition n) :
    (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        (fun P => P.parts.val.map Finset.card = p.parts), esfPart n θ P.parts) =
      esf θ p := by
  rw [← sum_esfPart_blockType hθ p]
  have h1 : (∑ ζ : Blocks n, if ζ.val.map Finset.card = p.parts then esfPart n θ ζ else 0) =
      ∑ ζ ∈ Finset.univ.filter (fun ζ : Blocks n => IsPartOf Finset.univ ζ),
        if ζ.val.map Finset.card = p.parts then esfPart n θ ζ else 0 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun ζ : Blocks n => IsPartOf Finset.univ ζ) Finset.univ)]
    intro ζ _ hζ
    have hnot : ¬ IsPartOf (Finset.univ : Finset (Fin n)) ζ := by simpa using hζ
    simp [esfPart_eq_zero hnot]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_nbij (fun P : Finpartition (Finset.univ : Finset (Fin n)) => P.parts)
    (fun P _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, isPartOf_parts P⟩)
    (fun P _ Q _ hPQ => Finpartition.ext hPQ)
    (fun ζ hζ => by
      obtain ⟨P, rfl⟩ := exists_finpartition_of_isPartOf (Finset.mem_filter.1 hζ).2
      exact ⟨P, Finset.mem_univ P, rfl⟩)
    (fun _ _ => rfl)

/-- For every `θ > 0` and integer partition `p : Nat.Partition n`, the unlabelled allelic
partition probability under `crpPartition hθ n` equals `ENNReal.ofReal (esf θ p)`. -/
theorem crpPartition_unlabelled_eq_esf {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (p : Nat.Partition n) :
    (crpPartition hθ n).toMeasure
      {P : Finpartition (Finset.univ : Finset (Fin n)) |
        P.parts.val.map Finset.card = p.parts} = ENNReal.ofReal (esf θ p) := by
  let S : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
    Finset.univ.filter (fun P => P.parts.val.map Finset.card = p.parts)
  have hS : {P : Finpartition (Finset.univ : Finset (Fin n)) |
      P.parts.val.map Finset.card = p.parts} = (S : Set _) := by
    ext P
    simp [S]
  rw [hS, PMF.toMeasure_apply_finset]
  have hterm : ∀ P ∈ S, crpPartition hθ n P = ENNReal.ofReal (esfPart n θ P.parts) :=
    fun P _ => crpPartition_apply_eq_esfPart hθ n P
  have hnn : ∀ P ∈ S, 0 ≤ esfPart n θ P.parts := fun P _ => by
    rw [esfPart_parts]
    have hpos : 0 < (ascPochhammer ℝ n).eval θ := by
      rw [← rising_eq_ascPochhammer_eval]
      exact Finset.prod_pos fun k _ => by positivity
    exact div_nonneg (mul_nonneg (pow_nonneg hθ.le _)
      (Finset.prod_nonneg fun B _ => Nat.cast_nonneg _)) hpos.le
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn,
    sum_finpartition_esfPart_eq_esf hθ p]

/-- Unique dust-free Poisson–Dirichlet(`θ`) equilibrium directing law on `RankedMass` whose
`n`-sample labelled and unlabelled allelic partition laws coincide with `esfPart` and `esf`. -/
theorem existsUnique_poissonDirichlet_ewens {θ : ℝ} (hθ : 0 < θ) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧
      (∀ᵐ s ∂ρ, s.1 0 = 0) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))),
        (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) {P} =
          ENNReal.ofReal (esfPart n θ P.parts)) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (p : Nat.Partition n),
        (rankedPaintboxMixture ρ).real
          {R | (finitePartitionOfSetoid (Setoid.comap e R)).parts.val.map Finset.card =
            p.parts} = esf θ p) := by
  obtain ⟨ρ, ⟨hρprob, hρsamp⟩, hρuniq⟩ := ewens_rankedPaintbox_existsUnique hθ
  refine ⟨ρ, ⟨hρprob, ewens_directingLaw_ae_dust_eq_zero hθ ρ hρsamp, ?_, ?_⟩, ?_⟩
  · intro n e P
    rw [hρsamp n e, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton P),
      crpPartition_apply_eq_esfPart hθ n P]
  · intro n e p
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun i : Fin n => (i : ℕ)) e Fin.val_injective e.injective
    have heq : (fun R : EInf => finitePartitionOfSetoid (Setoid.comap e R)) =
        finitePartitionRestriction n ∘ permAction σ.symm := by
      funext R
      unfold finitePartitionRestriction
      congr 1
      apply Setoid.ext
      intro i j
      change R.r (e i) (e j) ↔ R.r (σ i) (σ j)
      rw [hσ i, hσ j]
    have hm : Measurable (fun R : EInf => finitePartitionOfSetoid (Setoid.comap e R)) := by
      rw [heq]
      exact (measurable_finitePartitionRestriction n).comp (measurable_permAction σ.symm)
    have hset : MeasurableSet {P : Finpartition (Finset.univ : Finset (Fin n)) |
        P.parts.val.map Finset.card = p.parts} := MeasurableSet.of_discrete
    have hmap : (rankedPaintboxMixture ρ)
        {R | (finitePartitionOfSetoid (Setoid.comap e R)).parts.val.map Finset.card = p.parts} =
        ((rankedPaintboxMixture ρ).map
          (fun R => finitePartitionOfSetoid (Setoid.comap e R)))
          {P | P.parts.val.map Finset.card = p.parts} :=
      (Measure.map_apply hm hset).symm
    rw [measureReal_def, hmap, hρsamp n e, crpPartition_unlabelled_eq_esf hθ p,
      ENNReal.toReal_ofReal (esf_nonneg hθ p)]
  · intro ν ⟨hνprob, _, hνlab, _⟩
    refine hρuniq ν ⟨hνprob, fun n e => ?_⟩
    apply Measure.ext_of_singleton
    intro P
    rw [hνlab n e P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton P),
      crpPartition_apply_eq_esfPart hθ n P]

end MeasureValuedEquilibrium

section FiniteTypeApproximation

/-- Uniform parent-independent mutation measure on `Fin K`. -/
noncomputable def uniformMutationPi (K : ℕ) : Fin K → ℝ := fun _ => (1 : ℝ) / K

theorem uniformMutationPi_nonneg (K : ℕ) (i : Fin K) : 0 ≤ uniformMutationPi K i := by
  unfold uniformMutationPi
  positivity

theorem sum_uniformMutationPi {K : ℕ} (hK : 0 < K) :
    ∑ i : Fin K, uniformMutationPi K i = 1 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [uniformMutationPi, hKr]

/-- One-locus sample configuration recording allele counts of `σ : Fin n → Fin K` on
`gameteSimplex K 1`. -/
def fvSampleConfig {K n : ℕ} (σ : Fin n → Fin K) : Config K 1 where
  a := fun i => countIn σ i Finset.univ
  b := fun _ => 0
  c := fun _ _ => 0

theorem fvSampleConfig_nB {K n : ℕ} (σ : Fin n → Fin K) : (fvSampleConfig σ).nB = 0 := by
  simp [fvSampleConfig, Config.nB, Config.sumB, Config.t]

theorem eval_sampleMonomial_fvSampleConfig {K n : ℕ} (x : Fin K × Fin 1 → ℝ)
    (σ : Fin n → Fin K) :
    eval x (sampleMonomial (fvSampleConfig σ)) = ∏ a : Fin n, x (σ a, 0) := by
  have hB : eval x (partB (fvSampleConfig σ)) = 1 := by simp [partB, fvSampleConfig]
  have hC : eval x (partC (fvSampleConfig σ)) = 1 := by simp [partC, fvSampleConfig]
  have hA : eval x (partA (fvSampleConfig σ)) =
      ∏ i : Fin K, x (i, 0) ^ countIn σ i Finset.univ := by
    simp [partA, fvSampleConfig, margA]
  rw [sampleMonomial, map_mul, map_mul, hA, hB, hC, mul_one, mul_one]
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin K))) (g := σ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [countIn, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

/-- Existence of a stationary continuous-time path process and uniqueness of the stationary
probability law for the `K`-type neutral Fleming–Viot diffusion with uniform PIM. -/
theorem existsUnique_fvStationaryLaw {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (ν : Measure (gameteSimplex K 1)) (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      IsProcessStationary θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν P ∧
      IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν ∧
      ∀ ν', IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν' → ν' = ν := by
  obtain ⟨ν, P, hP⟩ := Coalescent.exists_isProcessStationary hθ.le zero_le_one le_rfl
    (uniformMutationPi_nonneg K) (fun _ : Fin 1 => zero_le_one)
    (sum_uniformMutationPi hK) (show ∑ _ : Fin 1, (1 : ℝ) = 1 by simp) ⟨0, hK⟩ 0
  refine ⟨ν, P, hP, hP.isStationaryLaw, fun ν' hν' => ?_⟩
  exact hν'.eq_of_zero hθ one_pos le_rfl (sum_uniformMutationPi hK) (by simp) hP.isStationaryLaw

/-- Equilibrium `n`-sample moment of the `K`-type neutral Fleming–Viot diffusion equals the
Kingman killed-partition moment dual `qOne θ (uniformMutationPi K)`. -/
theorem fvStationary_sampleMoment {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν)
    (σ : Fin n → Fin K) :
    (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
      qOne θ (uniformMutationPi K) (fun i => countIn σ i Finset.univ) := by
  have hmom : (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
      Coalescent.samplingMoment ν (fvSampleConfig σ) := by
    unfold Coalescent.samplingMoment
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (eval_sampleMonomial_fvSampleConfig x.1 σ).symm
  rw [hmom, hν.samplingMoment_eq_q hθ one_pos le_rfl (sum_uniformMutationPi hK) (by simp)]
  exact (q_isSolution hθ one_pos le_rfl).eq_qOne_of_nB hθ (fvSampleConfig σ) (fvSampleConfig_nB σ)

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-type Fleming–Viot law `ν` induces
labelled partition `P`. -/
noncomputable def fvLabelledPartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (labelsMatch P),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-type Fleming–Viot law `ν` induces
unlabelled integer partition `p : Nat.Partition n`. -/
noncomputable def fvPartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (p : Nat.Partition n) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K =>
      labelType ((Finset.univ : Finset (Fin n)).val.map σ) = p.parts),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

private theorem countIn_eq_multiset_count {K n : ℕ} (σ : Fin n → Fin K) (i : Fin K) :
    countIn σ i Finset.univ = ((Finset.univ : Finset (Fin n)).val.map σ).count i := by
  rw [countIn, Multiset.count_map]
  change (Multiset.filter (fun k => σ k = i) (Finset.univ : Finset (Fin n)).val).card =
    (Multiset.filter (fun k => i = σ k) (Finset.univ : Finset (Fin n)).val).card
  exact congrArg Multiset.card
    (Multiset.filter_congr (p := fun k => σ k = i) (q := fun k => i = σ k) fun _ _ => eq_comm)

private theorem qOne_fv_of_labelsMatch {K n : ℕ} (hK : 0 < K) (θ : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) {σ : Fin n → Fin K}
    (hmatch : labelsMatch P σ) :
    qOne θ (uniformMutationPi K) (fun i => countIn σ i Finset.univ) =
      ((K : ℝ) ^ P.parts.card)⁻¹ *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
  have hsum : (∑ i : Fin K, countIn σ i Finset.univ) = n := sum_countIn_univ σ
  have hpi : ∀ i : Fin K, θ * uniformMutationPi K i = θ / K := fun _ => by
    simp [uniformMutationPi, div_eq_mul_inv]
  rw [qOne, hsum]
  simp_rw [hpi]
  let M : Multiset (Fin K) := (Finset.univ : Finset (Fin n)).val.map σ
  have hT : labelType M = P.parts.val.map Finset.card := labelType_of_labelsMatch hmatch
  have hfilt : (∏ i : Fin K, rising (θ / K) (countIn σ i Finset.univ)) =
      ∏ i ∈ M.toFinset, rising (θ / K) (M.count i) := by
    rw [← Finset.prod_subset (Finset.subset_univ M.toFinset)]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [countIn_eq_multiset_count]
    · intro i _ hi
      have h0 : M.count i = 0 :=
        Multiset.count_eq_zero.2 (by simpa [Multiset.mem_toFinset] using hi)
      rw [countIn_eq_multiset_count, h0, rising_zero]
  have hprod_eq : (∏ i ∈ M.toFinset, rising (θ / K) (M.count i)) =
      ∏ B ∈ P.parts, rising (θ / K) B.card := by
    have hM := congrArg (fun s : Multiset ℕ => (s.map (fun m => rising (θ / K) m)).prod) hT
    simp only [labelType, Multiset.map_map] at hM
    exact hM
  have hsplit : (∏ B ∈ P.parts, rising (θ / K) B.card) =
      (θ / K) ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card := by
    have hstep : ∀ B ∈ P.parts,
        rising (θ / K) B.card = (θ / K) * risingTail (θ / K) B.card := fun B hB =>
      rising_eq_mul_risingTail (θ / K) (Finset.card_pos.2 (P.nonempty_of_mem_parts hB)).ne'
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hfilt, hprod_eq, hsplit, div_pow]
  have hKpow : (K : ℝ) ^ P.parts.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hK.ne')
  field_simp [hKpow]

/-- Exact finite-`K` equilibrium labelled partition probability for the `K`-type neutral
Fleming–Viot diffusion. -/
theorem fvLabelledPartitionProb_eq {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    fvLabelledPartitionProb ν P =
      ((K.descFactorial P.parts.card : ℕ) : ℝ) / (K : ℝ) ^ P.parts.card *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
  unfold fvLabelledPartitionProb
  have hterm : ∀ σ ∈ Finset.univ.filter (labelsMatch P),
      (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
        ((K : ℝ) ^ P.parts.card)⁻¹ *
          ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
    intro σ hσ
    rw [fvStationary_sampleMoment hK hθ hν σ,
      qOne_fv_of_labelsMatch hK θ P (Finset.mem_filter.1 hσ).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_filter_labelsMatch P, Fintype.card_fin]
  ring

private local instance instDecidableRelKer {K n : ℕ} (σ : Fin n → Fin K) :
    DecidableRel (Setoid.ker σ).r :=
  fun a b => inferInstanceAs (Decidable (σ a = σ b))

private def sampleFinpartition {K n : ℕ} (σ : Fin n → Fin K) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker σ)

private theorem labelsMatch_sampleFinpartition {K n : ℕ} (σ : Fin n → Fin K) :
    labelsMatch (sampleFinpartition σ) σ := fun _ _ =>
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem eq_sampleFinpartition_of_labelsMatch {K n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {σ : Fin n → Fin K}
    (h : labelsMatch P σ) : P = sampleFinpartition σ := by
  have hpart : ∀ a : Fin n, P.part a = (sampleFinpartition σ).part a := fun a => by
    ext b
    rw [h a b, labelsMatch_sampleFinpartition σ a b]
  apply Finpartition.ext
  ext B
  constructor <;> intro hB
  · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB ha, hpart a]
    exact (sampleFinpartition σ).part_mem.2 (Finset.mem_univ a)
  · obtain ⟨a, ha⟩ := (sampleFinpartition σ).nonempty_of_mem_parts hB
    rw [← (sampleFinpartition σ).part_eq_of_mem hB ha, ← hpart a]
    exact P.part_mem.2 (Finset.mem_univ a)

/-- Every unlabelled partition probability decomposes as the finite sum over labelled partitions
with matching block-size multiset. -/
theorem fvPartitionProb_eq_sum_labelled {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (p : Nat.Partition n) :
    fvPartitionProb ν p =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts),
        fvLabelledPartitionProb ν P := by
  unfold fvPartitionProb fvLabelledPartitionProb
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hσ
      refine ⟨sampleFinpartition σ, ?_, labelsMatch_sampleFinpartition σ⟩
      rw [← labelType_of_labelsMatch (labelsMatch_sampleFinpartition σ)]
      exact hσ
    · rintro ⟨P, hP, hm⟩
      rw [labelType_of_labelsMatch hm]
      exact hP
  · intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσP hσQ
    have h1 := eq_sampleFinpartition_of_labelsMatch (Finset.mem_filter.1 hσP).2
    have h2 := eq_sampleFinpartition_of_labelsMatch (Finset.mem_filter.1 hσQ).2
    exact hPQ (h1.trans h2.symm)

/-- For every `K ≥ 1` and `θ > 0`, the finite-`K` Fleming–Viot equilibrium partition probabilities
sum to `1` over all integer partitions of `n`. -/
theorem sum_fvPartitionProb_eq_one {K n : ℕ} (hK : 0 < K) {θ : ℝ}
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν) :
    (∑ p : Nat.Partition n, fvPartitionProb ν p) = 1 := by
  let _ : IsProbabilityMeasure ν := hν.1
  let partOf (σ : Fin n → Fin K) : Nat.Partition n :=
    { parts := (sampleFinpartition σ).parts.val.map Finset.card
      parts_pos := fun {m} hm => by
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hm
        exact Finset.card_pos.2 ((sampleFinpartition σ).nonempty_of_mem_parts hB)
      parts_sum := by
        change ∑ B ∈ (sampleFinpartition σ).parts, B.card = n
        rw [(sampleFinpartition σ).sum_card_parts, Finset.card_univ, Fintype.card_fin] }
  have hfib : ∀ p : Nat.Partition n,
      Finset.univ.filter (fun σ : Fin n → Fin K =>
        labelType ((Finset.univ : Finset (Fin n)).val.map σ) = p.parts) =
      Finset.univ.filter (fun σ : Fin n → Fin K => partOf σ = p) := by
    intro p
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff, partOf]
    rw [labelType_of_labelsMatch (labelsMatch_sampleFinpartition σ)]
  unfold fvPartitionProb
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Fin K)))
    (t := (Finset.univ : Finset (Nat.Partition n))) (g := partOf)
    (fun _ _ => Finset.mem_univ _)]
  have hint : ∀ σ : Fin n → Fin K,
      Integrable (fun x : gameteSimplex K 1 => ∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0))
        ν := by
    intro σ
    have hc : Continuous (fun x : gameteSimplex K 1 =>
        ∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) :=
      continuous_finsetProd _ fun a _ => (continuous_apply (σ a, 0)).comp continuous_subtype_val
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun σ _ => hint σ]
  have hsum_one : ∀ x : gameteSimplex K 1,
      (∑ σ : Fin n → Fin K, ∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) = 1 := by
    intro x
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin K) => (x : Fin K × Fin 1 → ℝ) (i, 0))]
    have h1 : (∑ i : Fin K, (x : Fin K × Fin 1 → ℝ) (i, 0)) = 1 := by
      have hx := x.2.2
      rw [Fintype.sum_prod_type] at hx
      simpa using hx
    simp [h1]
  simp_rw [hsum_one]
  simp

private theorem tendsto_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun K : ℕ => ((K.descFactorial r : ℕ) : ℝ) / (K : ℝ) ^ r) atTop (𝓝 1) := by
  have hprod : Tendsto (fun K : ℕ => ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (K : ℝ)))
      atTop (𝓝 (∏ _j ∈ Finset.range r, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    have hj : Tendsto (fun K : ℕ => (j : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)
    simpa using tendsto_const_nhds.sub hj
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1)] with K hK
  have hKr : r ≤ K := (le_max_left r 1).trans hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr ((le_max_right r 1).trans hK)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (K : ℝ) ^ r = ∏ _j ∈ Finset.range r, (K : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjK : j ≤ K := (Finset.mem_range.1 hj).le.trans hKr
  rw [Nat.cast_sub hjK, sub_div, div_self hKpos.ne']

private theorem tendsto_risingTail_div (θ : ℝ) (m : ℕ) :
    Tendsto (fun K : ℕ => risingTail (θ / (K : ℝ)) m) atTop
      (𝓝 ((Nat.factorial (m - 1) : ℕ) : ℝ)) := by
  rw [← risingTail_zero (F := ℝ) m]
  unfold risingTail
  exact tendsto_finsetProd _ fun r _ =>
    (tendsto_const_div_atTop_nhds_zero_nat θ).add tendsto_const_nhds

/-- Infinite-alleles limit (`K → ∞`) of the stationary `K`-type Fleming–Viot diffusion's labelled
`n`-sample partition law equals `esfPart n θ P.parts`. -/
theorem tendsto_fvLabelledPartitionProb_esfPart {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 (ν K hK))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Tendsto (fun K : ℕ =>
      if hK : 0 < K then fvLabelledPartitionProb (ν K hK) P else 0)
      atTop (𝓝 (esfPart n θ P.parts)) := by
  have hlim : Tendsto (fun K : ℕ =>
      ((K.descFactorial P.parts.card : ℕ) : ℝ) / (K : ℝ) ^ P.parts.card *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / (K : ℝ)) B.card) / rising θ n))
      atTop (𝓝 (1 * ((θ ^ P.parts.card *
        ∏ B ∈ P.parts, ((Nat.factorial (B.card - 1) : ℕ) : ℝ)) / rising θ n))) := by
    refine (tendsto_descFactorial_div_pow P.parts.card).mul ?_
    refine (tendsto_const_nhds.mul ?_).div_const (rising θ n)
    exact tendsto_finsetProd _ fun B _ => tendsto_risingTail_div θ B.card
  rw [one_mul, rising_eq_ascPochhammer_eval, ← esfPart_parts n θ P] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  rw [dite_eq_left hKpos, fvLabelledPartitionProb_eq hKpos hθ (hν K hKpos) P,
    rising_eq_ascPochhammer_eval]

/-- Infinite-alleles limit (`K → ∞`) of the stationary `K`-type Fleming–Viot diffusion's
unlabelled `n`-sample allelic partition law equals `esf θ p`. -/
theorem tendsto_fvPartitionProb_esf {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 (ν K hK))
    (p : Nat.Partition n) :
    Tendsto (fun K : ℕ =>
      if hK : 0 < K then fvPartitionProb (ν K hK) p else 0)
      atTop (𝓝 (esf θ p)) := by
  have hsum : Tendsto (fun K : ℕ =>
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts),
        (if hK : 0 < K then fvLabelledPartitionProb (ν K hK) P else 0))
      atTop (𝓝 (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts), esfPart n θ P.parts)) :=
    tendsto_finsetSum _ fun P _ => tendsto_fvLabelledPartitionProb_esfPart hθ ν hν P
  rw [sum_finpartition_esfPart_eq_esf hθ p] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  simp only [dite_eq_left hKpos]
  exact (fvPartitionProb_eq_sum_labelled (ν K hKpos) p).symm

end FiniteTypeApproximation

/-- **Main theorem (Ewens sampling formula for Fleming–Viot with mutation)**:
For every mutation rate `θ > 0`:
1. There exists a unique dust-free Poisson–Dirichlet(`θ`) equilibrium directing law `ρ` on
   `RankedMass` whose `n`-sample allelic partition law is `esf θ p` for every sample size `n` and
   every injection `e : Fin n ↪ ℕ`.
2. There exists a family of stationary continuous-time `K`-type neutral Fleming–Viot diffusion
   processes `(ν_K, P_K)` with unique stationary laws `ν_K` whose exact finite-`K` equilibrium
   partition probabilities sum to `1` and converge as `K → ∞` to `esf θ p`.
3. `esf θ p` satisfies the Ewens product formula `n! / θ^(n) * ∏_j (θ / j)^{a_j} / a_j!` and
   matches the checked marked Kingman coalescent dual `(markedKingmanLaw n θ).real`. -/
theorem flemingViot_ewens_sampling_formula {θ : ℝ≥0} (hθ : 0 < (θ : ℝ)) :
    (∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧
      (∀ᵐ s ∂ρ, s.1 0 = 0) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (p : Nat.Partition n),
        (rankedPaintboxMixture ρ).real
          {R | (finitePartitionOfSetoid (Setoid.comap e R)).parts.val.map Finset.card =
            p.parts} = esf (θ : ℝ) p) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))),
        (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) {P} =
          ENNReal.ofReal (esfPart n (θ : ℝ) P.parts))) ∧
    (∃ (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
       (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      (∀ (K : ℕ) (hK : 0 < K),
        IsProcessStationary (θ : ℝ) 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0
          (ν K hK) (P K hK) ∧
        (∀ ν', IsStationaryLaw (θ : ℝ) 1 0 (uniformMutationPi K) (fun _ => 1) ⟨0, hK⟩ 0 ν' →
          ν' = ν K hK)) ∧
      (∀ (n K : ℕ) (hK : 0 < K),
        (∑ p : Nat.Partition n, fvPartitionProb (ν K hK) p) = 1) ∧
      (∀ (n : ℕ) (p : Nat.Partition n),
        Tendsto (fun K : ℕ => if hK : 0 < K then fvPartitionProb (ν K hK) p else 0)
          atTop (𝓝 (esf (θ : ℝ) p)) ∧
        esf (θ : ℝ) p =
          (n.factorial : ℝ) / (ascPochhammer ℝ n).eval (θ : ℝ) *
            ∏ j ∈ Finset.Icc 1 n,
              ((θ : ℝ) / j) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ) ∧
        esf (θ : ℝ) p = (markedKingmanLaw n θ).real {x | allelicPartition n x = p})) := by
  constructor
  · obtain ⟨ρ, ⟨h1, h2, h3, h4⟩, huniq⟩ := existsUnique_poissonDirichlet_ewens hθ
    exact ⟨ρ, ⟨h1, h2, h4, h3⟩, fun ν ⟨hv1, hv2, hv4, hv3⟩ => huniq ν ⟨hv1, hv2, hv3, hv4⟩⟩
  · choose ν P hP using fun K hK => existsUnique_fvStationaryLaw hK hθ
    refine ⟨ν, P, fun K hK => ⟨(hP K hK).1, (hP K hK).2.2⟩,
      fun n K hK => sum_fvPartitionProb_eq_one hK (hP K hK).2.1, fun n p => ?_⟩
    exact ⟨tendsto_fvPartitionProb_esf hθ ν (fun K hK => (hP K hK).2.1) p,
      esf_eq_prod (θ : ℝ) p,
      (markedKingman_allelicPartition_real n θ hθ p).symm⟩

end Rhone.Probability.FlemingViotEwens
