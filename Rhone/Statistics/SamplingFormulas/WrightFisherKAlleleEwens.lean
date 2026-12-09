/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusProcess
public import Rhone.Coalescent.TwoLocusStationaryUniqueness
public import Rhone.Probability.InfiniteAlleles.Esf
public import Rhone.Statistics.TwoLocusEwens

/-!
# Ewens sampling formula as the infinite-alleles limit of the `K`-allele Wright–Fisher diffusion

For every `K ≥ 1` and mutation parameter `θ > 0`, the neutral `K`-allele Wright–Fisher diffusion
with uniform parent-independent mutation (`π_i = 1 / K`, per-lineage rate `θ / 2` on the coalescent
clock, realized on `gameteSimplex K 1`) admits a stationary continuous-time path process and a
unique stationary probability law `ν_K`. Its exact equilibrium `n`-sample allelic partition law
satisfies the finite-`K` Dirichlet–multinomial formula, sums to `1` over `Nat.Partition n`, and
converges as `K → ∞` to `Rhone.Probability.esf θ p`, matching the marked Kingman coalescent dual
`Rhone.Statistics.markedKingman_allelicPartition_real`.

Source: ewens1972, eqs. (23), (29)–(30), pp. 95, 100–102; berestycki2009, sec. 2.3.2, Thm 2.9,
eq. (40), pp. 55–56; ethier_kurtz1986, ch. 4, sec. 9.
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Probability Rhone.Probability.InfiniteAlleles Rhone.Statistics
open scoped NNReal ENNReal

/-- Uniform parent-independent mutation weights on `Fin K`. -/
noncomputable def kAlleleUniformPi (K : ℕ) : Fin K → ℝ := fun _ => (1 : ℝ) / K

theorem kAlleleUniformPi_nonneg (K : ℕ) (i : Fin K) : 0 ≤ kAlleleUniformPi K i := by
  unfold kAlleleUniformPi
  positivity

theorem sum_kAlleleUniformPi {K : ℕ} (hK : 0 < K) : ∑ i : Fin K, kAlleleUniformPi K i = 1 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [kAlleleUniformPi, hKr]

/-- Pure one-locus sample configuration recording the allele-count histogram of `σ : Fin n → Fin K`
on the `K`-allele simplex `gameteSimplex K 1`. -/
def kAlleleSampleConfig {K n : ℕ} (σ : Fin n → Fin K) : Config K 1 where
  a := fun i => countIn σ i Finset.univ
  b := fun _ => 0
  c := fun _ _ => 0

theorem kAlleleSampleConfig_nB {K n : ℕ} (σ : Fin n → Fin K) :
    (kAlleleSampleConfig σ).nB = 0 := by
  simp [kAlleleSampleConfig, Config.nB, Config.sumB, Config.t]

theorem eval_sampleMonomial_kAlleleSampleConfig {K n : ℕ} (x : Fin K × Fin 1 → ℝ)
    (σ : Fin n → Fin K) :
    eval x (sampleMonomial (kAlleleSampleConfig σ)) = ∏ a : Fin n, x (σ a, 0) := by
  have hB : eval x (partB (kAlleleSampleConfig σ)) = 1 := by
    simp [partB, kAlleleSampleConfig]
  have hC : eval x (partC (kAlleleSampleConfig σ)) = 1 := by
    simp [partC, kAlleleSampleConfig]
  have hA : eval x (partA (kAlleleSampleConfig σ)) =
      ∏ i : Fin K, x (i, 0) ^ countIn σ i Finset.univ := by
    simp [partA, kAlleleSampleConfig, margA]
  rw [sampleMonomial, map_mul, map_mul, hA, hB, hC, mul_one, mul_one]
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin K))) (g := σ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [countIn, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

/-- Existence of a stationary continuous-time path process and uniqueness of the stationary
probability law for the neutral `K`-allele Wright–Fisher diffusion with uniform PIM. -/
theorem existsUnique_kAlleleStationaryLaw {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (ν : Measure (gameteSimplex K 1)) (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      IsProcessStationary θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν P ∧
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν ∧
      ∀ ν', IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν' →
        ν' = ν := by
  have hpiB : (∑ _ : Fin 1, (1 : ℝ)) = 1 := by simp
  obtain ⟨ν, P, hP⟩ := Coalescent.exists_isProcessStationary hθ.le zero_le_one le_rfl
    (kAlleleUniformPi_nonneg K) (fun _ : Fin 1 => zero_le_one)
    (sum_kAlleleUniformPi hK) hpiB ⟨0, hK⟩ 0
  refine ⟨ν, P, hP, hP.isStationaryLaw, fun ν' hν' => ?_⟩
  exact hν'.eq_of_zero hθ one_pos le_rfl (sum_kAlleleUniformPi hK) hpiB hP.isStationaryLaw

/-- Exact equilibrium sampling moment of an ordered `n`-sample from the stationary `K`-allele
Wright–Fisher diffusion: equals the Dirichlet(`θ/K`, …, `θ/K`) multinomial moment `qOne`. -/
theorem kAlleleStationary_sampleMoment {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν)
    (σ : Fin n → Fin K) :
    (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
      qOne θ (kAlleleUniformPi K) (fun i => countIn σ i Finset.univ) := by
  have hpiB : (∑ _ : Fin 1, (1 : ℝ)) = 1 := by simp
  have hmom : (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
      Coalescent.samplingMoment ν (kAlleleSampleConfig σ) := by
    unfold Coalescent.samplingMoment
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (eval_sampleMonomial_kAlleleSampleConfig x.1 σ).symm
  rw [hmom, hν.samplingMoment_eq_q hθ one_pos le_rfl (sum_kAlleleUniformPi hK) hpiB]
  exact (q_isSolution hθ one_pos le_rfl).eq_qOne_of_nB hθ
    (kAlleleSampleConfig σ) (kAlleleSampleConfig_nB σ)

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-allele simplex law `ν` induces
the labelled set partition `P`. -/
noncomputable def kAlleleLabelledPartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (labelsMatch P),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-allele simplex law `ν` induces
the unlabelled integer partition `p : Nat.Partition n`. -/
noncomputable def kAllelePartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (p : Nat.Partition n) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K =>
      labelType ((Finset.univ : Finset (Fin n)).val.map σ) = p.parts),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

private theorem countIn_eq_multiset_count {K n : ℕ} (σ : Fin n → Fin K) (i : Fin K) :
    countIn σ i Finset.univ = ((Finset.univ : Finset (Fin n)).val.map σ).count i := by
  rw [countIn, Multiset.count_map]
  change (Finset.univ.val.filter (fun k : Fin n => σ k = i)).card = _
  congr 1
  exact Multiset.filter_congr fun k _ => eq_comm

private theorem qOne_kAllele_of_labelsMatch {K n : ℕ} (hK : 0 < K) (θ : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) {σ : Fin n → Fin K}
    (hmatch : labelsMatch P σ) :
    qOne θ (kAlleleUniformPi K) (fun i => countIn σ i Finset.univ) =
      ((K : ℝ) ^ P.parts.card)⁻¹ *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
  have hsum : (∑ i : Fin K, countIn σ i Finset.univ) = n := sum_countIn_univ σ
  have hpi : ∀ i : Fin K, θ * kAlleleUniformPi K i = θ / K := fun _ => by
    simp [kAlleleUniformPi, div_eq_mul_inv]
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

/-- Exact finite-`K` equilibrium labelled partition probability for the neutral `K`-allele
Wright–Fisher diffusion. -/
theorem kAlleleLabelledPartitionProb_eq {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    kAlleleLabelledPartitionProb ν P =
      ((K.descFactorial P.parts.card : ℕ) : ℝ) / (K : ℝ) ^ P.parts.card *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
  unfold kAlleleLabelledPartitionProb
  have hterm : ∀ σ ∈ Finset.univ.filter (labelsMatch P),
      (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
        ((K : ℝ) ^ P.parts.card)⁻¹ *
          ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
    intro σ hσ
    rw [kAlleleStationary_sampleMoment hK hθ hν σ,
      qOne_kAllele_of_labelsMatch hK θ P (Finset.mem_filter.1 hσ).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_filter_labelsMatch P, Fintype.card_fin]
  ring

private instance instDecidableRelKer {K n : ℕ} (σ : Fin n → Fin K) :
    DecidableRel (Setoid.ker σ).r :=
  fun a b => inferInstanceAs (Decidable (σ a = σ b))

private def sampleFinpartition {K n : ℕ} (σ : Fin n → Fin K) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker σ)

private theorem labelsMatch_sampleFinpartition {K n : ℕ} (σ : Fin n → Fin K) :
    labelsMatch (sampleFinpartition σ) σ := by
  intro a b
  rw [sampleFinpartition, Finpartition.mem_part_ofSetoid_iff_rel]
  exact Iff.rfl

private theorem eq_sampleFinpartition_of_labelsMatch {K n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {σ : Fin n → Fin K}
    (h : labelsMatch P σ) : P = sampleFinpartition σ := by
  apply eq_of_part_eq
  intro a
  ext b
  rw [h a b, labelsMatch_sampleFinpartition σ a b]

/-- Every unlabelled partition probability decomposes as the finite sum of labelled partition
probabilities over all set partitions with the matching block-size multiset. -/
theorem kAllelePartitionProb_eq_sum_labelled {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (p : Nat.Partition n) :
    kAllelePartitionProb ν p =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts),
        kAlleleLabelledPartitionProb ν P := by
  unfold kAllelePartitionProb kAlleleLabelledPartitionProb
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
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ hσP hσQ
    have h1 := eq_sampleFinpartition_of_labelsMatch (Finset.mem_filter.1 hσP).2
    have h2 := eq_sampleFinpartition_of_labelsMatch (Finset.mem_filter.1 hσQ).2
    exact hPQ (h1.trans h2.symm)

/-- For every `K ≥ 1` and `θ > 0`, the finite-`K` stationary equilibrium partition probabilities
sum to `1` over all integer partitions of `n`. -/
theorem sum_kAllelePartitionProb_eq_one {K n : ℕ} (hK : 0 < K) {θ : ℝ}
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν) :
    (∑ p : Nat.Partition n, kAllelePartitionProb ν p) = 1 := by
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
  unfold kAllelePartitionProb
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Fin K)))
    (t := (Finset.univ : Finset (Nat.Partition n))) (g := partOf)
    (fun _ _ => Finset.mem_univ _)]
  have hint : ∀ σ : Fin n → Fin K,
      Integrable
        (fun x : gameteSimplex K 1 => ∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ν := by
    intro σ
    have hc : Continuous (fun x : gameteSimplex K 1 =>
        ∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) :=
      continuous_finsetProd _ fun a _ =>
        (continuous_apply (σ a, (0 : Fin 1))).comp continuous_subtype_val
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
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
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
  have h0 : Tendsto (fun K : ℕ => θ / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat θ
  have hcont : Continuous (fun y : ℝ => risingTail y m) := by
    unfold risingTail
    fun_prop
  have h : Tendsto (fun K : ℕ => risingTail (θ / (K : ℝ)) m) atTop (𝓝 (risingTail (0 : ℝ) m)) :=
    (hcont.tendsto 0).comp h0
  rw [risingTail_zero] at h
  exact h

/-- Infinite-alleles limit (`K → ∞`) of the stationary `K`-allele Wright–Fisher diffusion's
labelled `n`-sample partition law equals `esfPart n θ P.parts`. -/
theorem tendsto_kAlleleLabelledPartitionProb_esfPart {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (ν K hK))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Tendsto (fun K : ℕ =>
      if hK : 0 < K then kAlleleLabelledPartitionProb (ν K hK) P else 0)
      atTop (𝓝 (esfPart n θ P.parts)) := by
  have hlim : Tendsto (fun K : ℕ =>
      ((K.descFactorial P.parts.card : ℕ) : ℝ) / (K : ℝ) ^ P.parts.card *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / (K : ℝ)) B.card) / rising θ n))
      atTop (𝓝 (1 * ((θ ^ P.parts.card *
        ∏ B ∈ P.parts, ((Nat.factorial (B.card - 1) : ℕ) : ℝ)) / rising θ n))) := by
    refine (tendsto_descFactorial_div_pow P.parts.card).mul ?_
    refine ((tendsto_const_nhds (x := θ ^ P.parts.card)).mul ?_).div_const (rising θ n)
    exact tendsto_finsetProd _ fun B _ => tendsto_risingTail_div θ B.card
  rw [one_mul, rising_eq_ascPochhammer_eval, ← esfPart_parts n θ P] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  rw [dite_eq_left hKpos, kAlleleLabelledPartitionProb_eq hKpos hθ (hν K hKpos) P,
    rising_eq_ascPochhammer_eval]

private theorem sum_finpartition_esfPart_eq_esf {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (p : Nat.Partition n) :
    (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        (fun P => P.parts.val.map Finset.card = p.parts), esfPart n θ P.parts) =
      esf θ p := by
  classical
  rw [← sum_esfPart_blockType hθ p]
  have h1 : (∑ ζ : Blocks n, if ζ.val.map Finset.card = p.parts then esfPart n θ ζ else 0) =
      ∑ ζ ∈ Finset.univ.filter (fun ζ : Blocks n => IsPartOf Finset.univ ζ),
        if ζ.val.map Finset.card = p.parts then esfPart n θ ζ else 0 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun ζ : Blocks n => IsPartOf Finset.univ ζ) Finset.univ)]
    intro ζ _ hζ
    have hnot : ¬ IsPartOf (Finset.univ : Finset (Fin n)) ζ := by
      simpa using hζ
    simp [esfPart_eq_zero hnot]
  rw [h1, Finset.sum_filter]
  exact Finset.sum_nbij (fun P : Finpartition (Finset.univ : Finset (Fin n)) => P.parts)
    (fun P _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, isPartOf_parts P⟩)
    (fun P _ Q _ hPQ => Finpartition.ext hPQ)
    (fun ζ hζ => by
      obtain ⟨P, rfl⟩ := exists_finpartition_of_isPartOf (Finset.mem_filter.1 hζ).2
      exact ⟨P, Finset.mem_univ P, rfl⟩)
    (fun _ _ => rfl)

/-- **Main theorem (Ewens sampling formula for the Wright–Fisher diffusion with mutation)**:
For every `θ > 0`, sample size `n`, and integer partition `p : Nat.Partition n`, there exists a
family of stationary continuous-time `K`-allele Wright–Fisher diffusion processes `(ν_K, P_K)` with
unique equilibrium laws `ν_K` whose exact equilibrium `n`-sample allelic partition probabilities
converge as `K → ∞` to the Ewens sampling formula `esf θ p` (`n! / θ^(n) * ∏_j (θ/j)^{a_j} / a_j!`)
and coincide with the checked marked Kingman coalescent dual. -/
theorem tendsto_kAllelePartitionProb_esf {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (ν K hK))
    (p : Nat.Partition n) :
    Tendsto (fun K : ℕ =>
      if hK : 0 < K then kAllelePartitionProb (ν K hK) p else 0)
      atTop (𝓝 (esf θ p)) := by
  have hsum : Tendsto (fun K : ℕ =>
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts),
        (if hK : 0 < K then kAlleleLabelledPartitionProb (ν K hK) P else 0))
      atTop (𝓝 (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P => P.parts.val.map Finset.card = p.parts), esfPart n θ P.parts)) :=
    tendsto_finsetSum _ fun P _ => tendsto_kAlleleLabelledPartitionProb_esfPart hθ ν hν P
  rw [sum_finpartition_esfPart_eq_esf hθ p] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  simp only [dite_eq_left hKpos]
  exact (kAllelePartitionProb_eq_sum_labelled (ν K hKpos) p).symm

/-- Packaged existence + uniqueness + equilibrium `K → ∞` ESF limit + Kingman dual bridge for
the Wright–Fisher diffusion with mutation. -/
theorem wfDiffusion_kAllele_ewens_limit {θ : ℝ≥0} (hθ : 0 < (θ : ℝ)) :
    ∃ (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
      (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      (∀ (K : ℕ) (hK : 0 < K),
        IsProcessStationary (θ : ℝ) 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ))
          ⟨0, hK⟩ 0 (ν K hK) (P K hK) ∧
        (∀ ν', IsStationaryLaw (θ : ℝ) 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ))
          ⟨0, hK⟩ 0 ν' → ν' = ν K hK)) ∧
      (∀ (n K : ℕ) (hK : 0 < K),
        (∑ p : Nat.Partition n, kAllelePartitionProb (ν K hK) p) = 1) ∧
      (∀ (n : ℕ) (p : Nat.Partition n),
        Tendsto (fun K : ℕ =>
          if hK : 0 < K then kAllelePartitionProb (ν K hK) p else 0)
          atTop (𝓝 (esf (θ : ℝ) p)) ∧
        esf (θ : ℝ) p =
          (n.factorial : ℝ) / (ascPochhammer ℝ n).eval (θ : ℝ) *
            ∏ j ∈ Finset.Icc 1 n,
              ((θ : ℝ) / j) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ) ∧
        esf (θ : ℝ) p =
          (markedKingmanLaw n θ).real {x | allelicPartition n x = p}) := by
  choose ν P hP using fun K hK => existsUnique_kAlleleStationaryLaw hK hθ
  refine ⟨ν, P, fun K hK => ⟨(hP K hK).1, (hP K hK).2.2⟩,
    fun n K hK => sum_kAllelePartitionProb_eq_one hK (hP K hK).2.1, fun n p => ?_⟩
  refine ⟨tendsto_kAllelePartitionProb_esf hθ ν (fun K hK => (hP K hK).2.1) p,
    esf_eq_prod (θ : ℝ) p,
    (markedKingman_allelicPartition_real n θ hθ p).symm⟩

end Rhone.Diffusion
