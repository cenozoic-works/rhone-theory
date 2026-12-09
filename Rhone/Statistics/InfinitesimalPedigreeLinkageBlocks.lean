/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.InfinitesimalPedigreePerfectLinkage
/-! # Independent linkage blocks in the additive pedigree model -/
@[expose] public section
open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology
open scoped ENNReal

namespace Rhone.Statistics

variable {n : ℕ} {ι : Type*} [Fintype ι]

noncomputable def blockCoinLaw (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure (blockCoinLaw n) := by
  unfold blockCoinLaw
  infer_instance

noncomputable def linkageBlockCovariance (P : Pedigree n) (v : ℝ) (w : ι → ℝ)
    (a b : Fin n) (c : ι → Fin n → Bool) : ℝ :=
  ∑ k, w k * (v * (if geneFounder P (c k) a = geneFounder P (c k) b then 1 else 0))

private theorem founderMatch_memLp (P : Pedigree n) (a b : Fin n) :
    MemLp (fun c : Fin n → Bool =>
      if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0) 2 (blockCoinLaw n) := by
  apply memLp_of_bounded (a := 0) (b := 1)
  · exact Filter.Eventually.of_forall (fun c => by split_ifs <;> norm_num [Set.mem_Icc])
  · exact (measurable_of_countable _).aestronglyMeasurable

private theorem founderMatch_variance (P : Pedigree n) (a b : Fin n) :
    Var[fun c : Fin n → Bool =>
      if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0; blockCoinLaw n] =
      identityByDescent P a b * (1 - identityByDescent P a b) := by
  rw [variance_eq_sub (founderMatch_memLp P a b)]
  have hs (c : Fin n → Bool) :
      (if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0)^2 =
      if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  change (∫ c, (if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0)^2
       ∂(blockCoinLaw n)) -
    (∫ c, (if geneFounder P c a = geneFounder P c b then (1 : ℝ) else 0)
       ∂(blockCoinLaw n))^2 = _
  simp_rw [hs, blockCoinLaw, gene_identity_coin_average]
  ring

private theorem coinStatistic_memLp (f : (Fin n → Bool) → ℝ) :
    MemLp f 2 (blockCoinLaw n) := by
  classical
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ c, ‖f c‖)
  exact Filter.Eventually.of_forall (fun c =>
    Finset.single_le_sum (fun d _ => norm_nonneg (f d)) (Finset.mem_univ c))

private theorem blockAverage_memLp (w : ι → ℝ) (f : (Fin n → Bool) → ℝ) :
    MemLp (fun c : ι → Fin n → Bool => ∑ k, w k * f (c k))
      2 (Measure.pi fun _ : ι => blockCoinLaw n) :=
  memLp_finsetSum Finset.univ fun k _ =>
    ((coinStatistic_memLp f).const_mul (w k)).comp_measurePreserving (measurePreserving_eval _ k)

private theorem blockAverage_mean (w : ι → ℝ) (hw : ∑ k, w k = 1) (f : (Fin n → Bool) → ℝ) :
    (∫ c : ι → Fin n → Bool, ∑ k, w k * f (c k)
      ∂(Measure.pi fun _ : ι => blockCoinLaw n)) = ∫ c, f c ∂(blockCoinLaw n) := by
  have hi (k : ι) : Integrable (fun c : ι → Fin n → Bool => w k * f (c k))
      (Measure.pi fun _ : ι => blockCoinLaw n) :=
    (((coinStatistic_memLp f).const_mul (w k)).comp_measurePreserving
      (measurePreserving_eval _ k)).integrable (by norm_num)
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => blockCoinLaw n)
    (f := f) (measurable_of_countable f).aestronglyMeasurable]
  rw [← Finset.sum_mul, hw, one_mul]

private theorem blockAverage_variance (w : ι → ℝ) (f : (Fin n → Bool) → ℝ) :
    Var[fun c : ι → Fin n → Bool => ∑ k, w k * f (c k); Measure.pi fun _ : ι => blockCoinLaw n] =
      variance f (blockCoinLaw n) * ∑ k, (w k)^2 := by
  have h := variance_sum_pi (μ := fun _ : ι => blockCoinLaw n)
    (X := fun k c => w k * f c) (fun k => (coinStatistic_memLp f).const_mul (w k))
  have hfun : (∑ k, fun c : ι → Fin n → Bool => w k * f (c k)) =
      fun c => ∑ k, w k * f (c k) := by
    funext c
    simp
  rw [hfun] at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [variance_const_mul, mul_comm]

theorem linkageBlockCovariance_mean (P : Pedigree n) (v : ℝ) (w : ι → ℝ) (a b : Fin n)
    (hw : ∑ k, w k = 1) :
    (∫ c, linkageBlockCovariance P v w a b c ∂(Measure.pi fun _ : ι => blockCoinLaw n)) =
      v * identityByDescent P a b := by
  unfold linkageBlockCovariance
  rw [blockAverage_mean w hw (fun c =>
    v * (if geneFounder P c a = geneFounder P c b then 1 else 0))]
  rw [integral_const_mul]
  congr 1
  exact gene_identity_coin_average P a b

theorem linkageBlockCovariance_variance (P : Pedigree n) (v : ℝ) (w : ι → ℝ) (a b : Fin n) :
    Var[linkageBlockCovariance P v w a b; Measure.pi fun _ : ι => blockCoinLaw n] =
      v^2 * (identityByDescent P a b * (1 - identityByDescent P a b)) * ∑ k, (w k)^2 := by
  unfold linkageBlockCovariance
  rw [blockAverage_variance w (fun c =>
    v * (if geneFounder P c a = geneFounder P c b then 1 else 0)),
    variance_const_mul, founderMatch_variance]

theorem linkageBlockCovariance_variance_le (P : Pedigree n) (v : ℝ) (w : ι → ℝ) (a b : Fin n)
    {δ : ℝ} (hw : ∑ k, w k = 1) (hw₀ : ∀ k, 0 ≤ w k) (hwδ : ∀ k, w k ≤ δ) :
    Var[linkageBlockCovariance P v w a b; Measure.pi fun _ : ι => blockCoinLaw n] ≤
      v^2 * (identityByDescent P a b * (1 - identityByDescent P a b)) * δ := by
  rw [linkageBlockCovariance_variance]
  have hsum : (∑ k, (w k)^2) ≤ δ := by
    calc
      _ ≤ ∑ k, w k * δ := by
        apply Finset.sum_le_sum
        intro k _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hwδ k) (hw₀ k)
      _ = δ := by rw [← Finset.sum_mul, hw, one_mul]
  exact mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (sq_nonneg _) (mul_nonneg (identityByDescent_nonneg P a b)
      (sub_nonneg.mpr (identityByDescent_le_one P a b))))

end Rhone.Statistics

namespace Rhone.Statistics

variable {n : ℕ} {ι : Type*} [Fintype ι]

noncomputable def blockFounderWeight (P : Pedigree n) (c : Fin n → Bool) (t : Fin n → ℝ)
    (a : Fin n) : ℝ :=
  ∑ i, if geneFounder P c i = a then t i else 0

theorem blockFounderWeight_projection (P : Pedigree n) (c : Fin n → Bool) (t z : Fin n → ℝ) :
    (∑ i, t i * linkedFounderCopy P c z i) = ∑ a, blockFounderWeight P c t a * z a := by
  classical
  simp only [blockFounderWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [linkedFounderCopy]

theorem blockFounderWeight_sum_sq (P : Pedigree n) (c : Fin n → Bool) (t : Fin n → ℝ) :
    (∑ a, (blockFounderWeight P c t a)^2) =
      ∑ i, ∑ j, if geneFounder P c i = geneFounder P c j then t i * t j else 0 := by
  classical
  simp only [blockFounderWeight, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite, eq_comm, mul_comm]

noncomputable def linkageBlockTrait (P : Pedigree n) (w : ι → ℝ)
    (z : ι → Fin n → ℝ) (c : ι → Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ k, Real.sqrt (w k) * linkedFounderCopy P (c k) (z k) i

theorem measurable_linkageBlockTrait (P : Pedigree n) (w : ι → ℝ) :
    Measurable (fun ω : (ι → Fin n → ℝ) × (ι → Fin n → Bool) =>
      linkageBlockTrait P w ω.1 ω.2) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_sum
  intro k _
  let e := fun ω : (ι → Fin n → ℝ) × (ι → Fin n → Bool) => (ω.1 k, ω.2 k)
  have he : Measurable e := by fun_prop
  exact ((measurable_pi_apply i).comp ((measurable_linkedFounderCopy P).comp he)).const_mul _

private theorem gaussian_product_coordinate_memLp (v : NNReal) (a : Fin n) :
    MemLp (fun z : Fin n → ℝ => z a) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ a)

private theorem gaussian_product_coordinate_covariance (v : NNReal) (a b : Fin n) :
    cov[fun z : Fin n → ℝ => z a, fun z => z b; Measure.pi fun _ : Fin n => gaussianReal 0 v] =
      if a = b then (v : ℝ) else 0 := by
  let Q := Measure.pi fun _ : Fin n => gaussianReal 0 v
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, covariance_self (gaussian_product_coordinate_memLp v a).aemeasurable]
    have hL : HasLaw (fun z : Fin n → ℝ => z a) (gaussianReal 0 v) Q :=
      ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩
    rw [hL.variance_eq, variance_id_gaussianReal]
  · rw [ite_eq_right h]
    have hi : iIndepFun (fun a : Fin n => fun z : Fin n → ℝ => z a) Q :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    exact (hi.indepFun h).covariance_eq_zero
      (gaussian_product_coordinate_memLp v a) (gaussian_product_coordinate_memLp v b)

theorem linkage_block_conditional_covariance (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (c : ι → Fin n → Bool) (a b : Fin n) :
    cov[fun z => linkageBlockTrait P w z c a, fun z => linkageBlockTrait P w z c b;
      Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v] =
      linkageBlockCovariance P v w a b c := by
  classical
  let Q := Measure.pi fun _ : Fin n => gaussianReal 0 v
  let G := Measure.pi fun _ : ι => Q
  let Y (i : Fin n) (k : ι) (z : ι → Fin n → ℝ) := z k (geneFounder P (c k) i)
  have hY (i : Fin n) (k : ι) : MemLp (Y i k) 2 G :=
    (gaussian_product_coordinate_memLp v _).comp_measurePreserving (measurePreserving_eval _ k)
  change cov[fun z => ∑ k, Real.sqrt (w k) * Y a k z,
    fun z => ∑ k, Real.sqrt (w k) * Y b k z; G] = _
  rw [covariance_fun_sum_fun_sum (fun k => (hY a k).const_mul _) (fun k => (hY b k).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov (k l : ι) : cov[Y a k, Y b l; G] =
      if k = l then (if geneFounder P (c k) a = geneFounder P (c k) b then (v : ℝ) else 0)
      else 0 := by
    by_cases h : k = l
    · subst l
      rw [ite_eq_left rfl]
      calc
        _ = cov[fun z : Fin n → ℝ => z (geneFounder P (c k) a),
                fun z : Fin n → ℝ => z (geneFounder P (c k) b); Q] := by
          have hm := covariance_map_fun
            (Z := fun z : ι → Fin n → ℝ => z k) (μ := G)
            (measurable_pi_apply (geneFounder P (c k) a)).aestronglyMeasurable
            (measurable_pi_apply (geneFounder P (c k) b)).aestronglyMeasurable
            (measurable_pi_apply k).aemeasurable
          rw [show G.map (fun z => z k) = Q from
            (measurePreserving_eval (fun _ : ι => Q) k).map_eq] at hm
          exact hm.symm
        _ = _ := gaussian_product_coordinate_covariance v _ _
    · rw [ite_eq_right h]
      have hi : iIndepFun (fun k : ι => fun z : ι → Fin n → ℝ => z k) G :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      have hcomp := (hi.indepFun h).comp
        (measurable_pi_apply (geneFounder P (c k) a))
        (measurable_pi_apply (geneFounder P (c l) b))
      exact hcomp.covariance_eq_zero (hY a k) (hY b l)
  simp_rw [hcov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold linkageBlockCovariance
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw₀ k)]
  split_ifs <;> ring

noncomputable def linkageBlockProbeVariance (P : Pedigree n) (v : ℝ) (w : ι → ℝ)
    (t : Fin n → ℝ) (c : ι → Fin n → Bool) : ℝ :=
  ∑ k, w k * (v * ∑ a, (blockFounderWeight P (c k) t a)^2)

theorem linkage_block_conditional_projection (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (c : ι → Fin n → Bool) (t : Fin n → ℝ) :
    HasLaw (fun z : ι → Fin n → ℝ => ∑ i, t i * linkageBlockTrait P w z c i)
      (gaussianReal 0 (linkageBlockProbeVariance P (v : ℝ) w t c).toNNReal)
      (Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v) := by
  let Q := Measure.pi fun _ : Fin n => gaussianReal 0 v
  let G := Measure.pi fun _ : ι => Q
  let B (k : ι) (a : Fin n) := Real.sqrt (w k) * blockFounderWeight P (c k) t a
  let X (k : ι) (z : Fin n → ℝ) := ∑ a, B k a * z a
  have hX (k : ι) : Measurable (X k) := by
    unfold X
    fun_prop
  have hproj (z : ι → Fin n → ℝ) :
      (∑ i, t i * linkageBlockTrait P w z c i) = ∑ k, X k (z k) := by
    simp only [linkageBlockTrait, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have ht : (∑ i, t i * (Real.sqrt (w k) * linkedFounderCopy P (c k) (z k) i)) =
        Real.sqrt (w k) * ∑ i, t i * linkedFounderCopy P (c k) (z k) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ht, blockFounderWeight_projection]
    simp only [X, B, Finset.mul_sum, mul_assoc]
  have hL (k : ι) : HasLaw (X k)
      (gaussianReal 0 (∑ a, (B k a)^2 * (v : ℝ)).toNNReal) Q :=
    gaussian_product_projection_law (fun _ => v) (B k)
  have hLg (k : ι) : HasGaussianLaw (X k) Q := (hL k).hasGaussianLaw
  have hc (k : ι) : HasLaw (fun z : ι → Fin n → ℝ => z k) Q G :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hg : HasGaussianLaw (fun z : ι → Fin n → ℝ => ∑ k, X k (z k)) G := by
    apply iIndepFun.hasGaussianLaw_fun_sum
    · exact fun k => ((hL k).fun_comp (hc k)).hasGaussianLaw
    · exact iIndepFun_pi (μ := fun _ : ι => Q) (fun k => (hX k).aemeasurable)
  have hm : (∫ z : ι → Fin n → ℝ, ∑ k, X k (z k) ∂G) = 0 := by
    rw [integral_finsetSum _ (fun k _ =>
      (((hL k).fun_comp (hc k)).hasGaussianLaw.memLp_two).integrable (by norm_num))]
    have hmean (k : ι) : (∫ z : ι → Fin n → ℝ, X k (z k) ∂G) = 0 := by
      rw [((hL k).fun_comp (hc k)).integral_eq]
      exact integral_id_gaussianReal
    simp_rw [hmean]
    simp
  have hv : Var[fun z : ι → Fin n → ℝ => ∑ k, X k (z k); G] =
      linkageBlockProbeVariance P (v : ℝ) w t c := by
    have heq : (fun z : ι → Fin n → ℝ => ∑ k, X k (z k)) =
        ∑ k, fun z => X k (z k) := by
      funext z
      simp
    rw [heq, variance_sum_pi (μ := fun _ : ι => Q) (fun k => (hLg k).memLp_two)]
    apply Finset.sum_congr rfl
    intro k _
    have hvsum : 0 ≤ ∑ a, (B k a)^2 * (v : ℝ) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) v.coe_nonneg
    rw [(hL k).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hvsum]
    change (∑ a, (B k a)^2 * (v : ℝ)) =
      w k * (v * ∑ a, (blockFounderWeight P (c k) t a)^2)
    simp only [B, mul_pow, Real.sq_sqrt (hw₀ k), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hproj]
  exact ⟨hg.aemeasurable, by rw [hg.map_eq_gaussianReal, hm, hv]⟩

end Rhone.Statistics

namespace Rhone.Statistics

variable {n : ℕ} {ι : Type*} [Fintype ι]

noncomputable def oneBlockProbeVariance (P : Pedigree n) (v : ℝ) (t : Fin n → ℝ)
    (c : Fin n → Bool) : ℝ :=
  v * ∑ a, (blockFounderWeight P c t a)^2

theorem linkageBlockProbeVariance_nonneg (P : Pedigree n) (v : ℝ) (hv : 0 ≤ v) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (t : Fin n → ℝ) (c : ι → Fin n → Bool) :
    0 ≤ linkageBlockProbeVariance P v w t c :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw₀ k) (mul_nonneg hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem linkageBlockProbeVariance_memLp (P : Pedigree n) (v : ℝ) (w : ι → ℝ)
    (t : Fin n → ℝ) :
    MemLp (linkageBlockProbeVariance P v w t) 2 (Measure.pi fun _ : ι => blockCoinLaw n) :=
  blockAverage_memLp w (oneBlockProbeVariance P v t)

theorem linkageBlockProbeVariance_mean (P : Pedigree n) (v : ℝ) (w : ι → ℝ) (hw : ∑ k, w k = 1)
    (t : Fin n → ℝ) :
    (∫ c, linkageBlockProbeVariance P v w t c ∂(Measure.pi fun _ : ι => blockCoinLaw n)) =
      ∑ i, ∑ j, (t i * t j) * (v * identityByDescent P i j) := by
  change (∫ c : ι → Fin n → Bool, ∑ k, w k * oneBlockProbeVariance P v t (c k)
    ∂(Measure.pi fun _ : ι => blockCoinLaw n)) = _
  rw [blockAverage_mean w hw (oneBlockProbeVariance P v t)]
  have h (c : Fin n → Bool) : oneBlockProbeVariance P v t c =
      ∑ i, ∑ j, (t i * t j * v) *
        (if geneFounder P c i = geneFounder P c j then (1 : ℝ) else 0) := by
    simp only [oneBlockProbeVariance, blockFounderWeight_sum_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    ((founderMatch_memLp P i j).const_mul _).integrable (by norm_num)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    ((founderMatch_memLp P i j).const_mul _).integrable (by norm_num))]
  apply Finset.sum_congr rfl
  intro j _
  have hi : (∫ c, (if geneFounder P c i = geneFounder P c j then (1 : ℝ) else 0)
      ∂(blockCoinLaw n)) = identityByDescent P i j := gene_identity_coin_average P i j
  rw [integral_const_mul, hi]
  ring

theorem linkageBlockProbeVariance_variance_le (P : Pedigree n) (v : ℝ) (w : ι → ℝ) (t : Fin n → ℝ)
    {δ : ℝ} (hw : ∑ k, w k = 1) (hw₀ : ∀ k, 0 ≤ w k) (hwδ : ∀ k, w k ≤ δ) :
    Var[linkageBlockProbeVariance P v w t; Measure.pi fun _ : ι => blockCoinLaw n] ≤
      variance (oneBlockProbeVariance P v t) (blockCoinLaw n) * δ := by
  change Var[fun c : ι → Fin n → Bool => ∑ k, w k * oneBlockProbeVariance P v t (c k);
    Measure.pi fun _ : ι => blockCoinLaw n] ≤ _
  rw [blockAverage_variance w (oneBlockProbeVariance P v t)]
  apply mul_le_mul_of_nonneg_left _ (variance_nonneg _ _)
  calc
    _ ≤ ∑ k, w k * δ := by
      apply Finset.sum_le_sum
      intro k _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hwδ k) (hw₀ k)
    _ = δ := by rw [← Finset.sum_mul, hw, one_mul]

theorem linkage_block_probe_charFun (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (t : Fin n → ℝ) :
    charFun (((Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : ι => blockCoinLaw n)).map
        (fun ω => ∑ i, t i * linkageBlockTrait P w ω.1 ω.2 i)) 1 =
      ∫ c, (Real.exp (-(linkageBlockProbeVariance P v w t c) / 2) : ℂ)
        ∂(Measure.pi fun _ : ι => blockCoinLaw n) := by
  let G := Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v
  let C := Measure.pi fun _ : ι => blockCoinLaw n
  let f := fun ω : (ι → Fin n → ℝ) × (ι → Fin n → Bool) =>
    ∑ i, t i * linkageBlockTrait P w ω.1 ω.2 i
  let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have hf : Measurable f := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp (measurable_linkageBlockTrait P w)).const_mul _
  have he : Measurable e := by fun_prop
  have hi : Integrable (fun ω => e (f ω)) (G.prod C) := by
    apply (integrable_const (1 : ℝ)).mono' (he.comp hf).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by simp [e, Complex.norm_exp_ofReal_mul_I])
  change charFun ((G.prod C).map f) 1 = _
  rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_one, one_mul]
  change (∫ ω, e (f ω) ∂(G.prod C)) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with c
  have hc : Measurable (fun z : ι → Fin n → ℝ => f (z, c)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  calc
    _ = charFun (G.map (fun z => f (z, c))) 1 := by
      rw [charFun_apply_real, integral_map hc.aemeasurable (by fun_prop)]
      simp [e]
    _ = _ := by
      have h := (linkage_block_conditional_projection P v w hw₀ c t).map_eq
      change G.map (fun z => f (z, c)) = _ at h
      rw [h, charFun_gaussianReal, Complex.ofReal_exp]
      have hn := Real.coe_toNNReal _ (linkageBlockProbeVariance_nonneg P v v.coe_nonneg w hw₀ t c)
      push_cast
      simp [hn, neg_div]

end Rhone.Statistics
