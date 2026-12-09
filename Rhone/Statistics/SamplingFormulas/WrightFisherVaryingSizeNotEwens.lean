/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.WrightFisherKAlleleEwens
public import Rhone.Diffusion.TwoLocus.PathLawKernel
public import Rhone.Statistics.SamplingFormulas.VariableSizeThreeAllelicEpoch

/-!
# Refutation of universal Ewens sampling probabilities for the varying-size diffusion

For every `K ≥ 1`, recent pair-coalescence speed `κ > 0`, and calendar mutation parameter `θ > 0`,
we construct a continuous-time `K`-allele Wright–Fisher diffusion path law `P_K` on
`gameteSimplex K 1` starting from the ancestral constant-size equilibrium (`κ_anc = 1`, mutation
rate `θ / 2` per lineage) and evolving for duration `τ ≥ 0` at pair-coalescence speed `κ` with
calendar mutation rate `θ / 2` per lineage (realized by rescaling time by `κ / 2` in the
`twoLocus_fixedStart_pathLaw_kernel_exists` diffusion with parameter `θ / κ`).

From the polynomial martingale problem on `f₂ = ∑ x_i²` and `f₃ = ∑ x_i³`, we derive the exact
finite-`K` pair and triple homozygosities `m₂^{(K)}(τ)` and `m₃^{(K)}(τ)` via closed triangular
linear ODE integration, and take the infinite-alleles limit `K → ∞`:
- Witness 1 (`κ = 2`, `θ = 1`, `τ = 2 ln 2`): `p₂ = 85/128` (`> 1/2 = ESF(1)`),
  `p₃ = 781313/1474560`, `θ`-free ESF-relation defect `-14777/104693760 ≠ 0`.
- Witness 2 (`κ = 1/2`, `θ = 2`, `τ = 2 ln 2`): `p₂ = 49/240` (`< 1/3 = ESF(2)`, opposite sign),
  `p₃ = 67/960`, `θ`-free ESF-relation defect `+31/55488 ≠ 0`.
Both witnesses match `Rhone.Statistics.VariableSizePairAllelicIdentity` and
`Rhone.Statistics.VariableSizeThreeAllelicIdentity`, and rule out both fixed-`θ` ESF and any
`θ`-free Ewens parameter `θ' ≥ 0`.

Source: spence_kamm_song2016, Thm 2.1, Lemmas 2.6–2.7; griffiths_tavare1994, sec. 2;
ewens1972, eqs. (29)–(30).
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Finset Set Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent
open Rhone.Statistics.VariableSizePairAllelicIdentity
open Rhone.Statistics.VariableSizeThreeAllelicIdentity
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Pair homozygosity polynomial `∑_i x_{i,0}²` on `gameteSimplex K 1`. -/
noncomputable def homozygosity2 (K : ℕ) : MvPolynomial (Fin K × Fin 1) ℝ :=
  ∑ i : Fin K, X (i, (0 : Fin 1)) ^ 2

/-- Triple homozygosity polynomial `∑_i x_{i,0}³` on `gameteSimplex K 1`. -/
noncomputable def homozygosity3 (K : ℕ) : MvPolynomial (Fin K × Fin 1) ℝ :=
  ∑ i : Fin K, X (i, (0 : Fin 1)) ^ 3

/-- Two-epoch `K`-allele Wright–Fisher diffusion path law on `gameteSimplex K 1` starting from
initial law `ν₀` and evolving at pair-coalescence speed `κ > 0` with constant calendar-time
per-lineage mutation rate `θ / 2`. -/
structure IsTwoEpochKAlleleLaw {K : ℕ} (hK : 0 < K) (κ θ : ℝ)
    (ν₀ : Measure (gameteSimplex K 1)) (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  initial : P.map (fun w => w 0) = ν₀.map Subtype.val
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex K 1
  martingale : ∀ f : MvPolynomial (Fin K × Fin 1) ℝ, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → Fin K × Fin 1 → ℝ) →ᵇ ℝ,
      ∫ w, (eval (w t) f - eval (w s) f -
          ∫ u in (s : ℝ)..t, (κ / 2) * eval (w u.toNNReal)
            (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
              (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 f)) *
        h (fun j => w (r j)) ∂P = 0

/-- Expected pair homozygosity at forward time `τ` along path law `P`. -/
noncomputable def twoEpochPairAgreement {K : ℕ} (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ))
    (τ : ℝ≥0) : ℝ :=
  ∫ w, eval (w τ) (homozygosity2 K) ∂P

/-- Expected triple homozygosity at forward time `τ` along path law `P`. -/
noncomputable def twoEpochTripleAgreement {K : ℕ} (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ))
    (τ : ℝ≥0) : ℝ :=
  ∫ w, eval (w τ) (homozygosity3 K) ∂P

section Existence

private noncomputable def scalePath {K : ℕ} (a : ℝ≥0) (w : C(ℝ≥0, Fin K × Fin 1 → ℝ)) :
    C(ℝ≥0, Fin K × Fin 1 → ℝ) :=
  w.comp ⟨fun t : ℝ≥0 => a * t, continuous_const.mul continuous_id⟩

/-- Existence of a two-epoch `K`-allele Wright–Fisher diffusion path law starting from the unique
ancestral equilibrium (`κ_anc = 1`, mutation `θ / 2`) and evolving at speed `κ > 0` with calendar
mutation `θ / 2`. -/
theorem exists_twoEpochKAlleleLaw {K : ℕ} (hK : 0 < K) {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ (ν₀ : Measure (gameteSimplex K 1)) (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν₀ ∧
      IsTwoEpochKAlleleLaw hK κ θ ν₀ P := by
  have hpiB : (∑ _ : Fin 1, (1 : ℝ)) = 1 := by simp
  obtain ⟨ν₀, _, _, hν₀, _⟩ := existsUnique_kAlleleStationaryLaw hK hθ
  let _ : IsProbabilityMeasure ν₀ := hν₀.1
  obtain ⟨κK, hκK⟩ := twoLocus_fixedStart_pathLaw_kernel_exists (KA := K) (KB := 1)
    (thetaA := θ / κ) (thetaB := 1) (rho := 0) (div_nonneg hθ.le hκ.le) zero_le_one le_rfl
    (kAlleleUniformPi_nonneg K) (fun _ : Fin 1 => zero_le_one)
    (sum_kAlleleUniformPi hK) hpiB ⟨0, hK⟩ 0
  let _ : IsMarkovKernel κK := ⟨fun x => (hκK x).1⟩
  let a : ℝ≥0 := ⟨κ / 2, by positivity⟩
  let Q : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ) := κK ∘ₘ ν₀
  let P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ) := Q.map (scalePath a)
  have hsc : Continuous (scalePath (K := K) a) :=
    ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 => a * t, continuous_const.mul continuous_id⟩
  have hPprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hsc.measurable.aemeasurable).mpr inferInstance
  have hClosed : IsClosed {w : C(ℝ≥0, Fin K × Fin 1 → ℝ) | ∀ t, w t ∈ gameteSimplex K 1} := by
    have he : {w : C(ℝ≥0, Fin K × Fin 1 → ℝ) | ∀ t, w t ∈ gameteSimplex K 1} =
        ⋂ t : ℝ≥0, (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) => w t) ⁻¹' gameteSimplex K 1 := by
      ext w; simp
    rw [he]
    exact isClosed_iInter fun t =>
      isCompact_gameteSimplex.isClosed.preimage (continuous_eval_const t)
  have hQmem : ∀ᵐ w ∂Q, ∀ t, w t ∈ gameteSimplex K 1 :=
    Measure.ae_comp_of_ae_ae hClosed.measurableSet
      (Filter.Eventually.of_forall fun x => (hκK x).2.2.1)
  have hPmem : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex K 1 := by
    apply (ae_map_iff hsc.measurable.aemeasurable hClosed.measurableSet).2
    filter_upwards [hQmem] with w hw t
    exact hw (a * t)
  have hPinit : P.map (fun w => w 0) = ν₀.map Subtype.val := by
    have hev0 : Measurable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) => w 0) :=
      (continuous_eval_const 0).measurable
    have hcomp : (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) => w 0) ∘ scalePath a =
        fun w => w 0 := by
      funext w
      change w (a * 0) = w 0
      simp
    rw [Measure.map_map hev0 hsc.measurable, hcomp]
    ext s hs
    rw [Measure.map_comp ν₀ κK hev0, Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply measurable_subtype_coe hs]
    have hfn : (fun x : gameteSimplex K 1 => (κK.map (fun w => w 0)) x s) =
        (Subtype.val ⁻¹' s).indicator (fun _ => 1) := by
      funext x
      let _ : IsProbabilityMeasure (κK x) := (hκK x).1
      rw [Kernel.map_apply' _ hev0 _ hs, ← Measure.map_apply hev0 hs]
      have hm : (κK x).map (fun w => w 0) = Measure.dirac (x : Fin K × Fin 1 → ℝ) := by
        rw [Measure.map_congr (hκK x).2.1, Measure.map_const, measure_univ, one_smul]
      rw [hm, Measure.dirac_apply' _ hs]
      by_cases hx : (x : Fin K × Fin 1 → ℝ) ∈ s <;> simp [hx]
    rw [hfn, lintegral_indicator_const (measurable_subtype_coe hs), one_mul]
  refine ⟨ν₀, P, hν₀, ⟨hPprob, hPinit, hPmem, ?_⟩⟩
  intro f s t hst k r hr h
  let g := twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
    (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 f
  let D (w : C(ℝ≥0, Fin K × Fin 1 → ℝ)) : ℝ :=
    (eval (w t) f - eval (w s) f - ∫ u in (s : ℝ)..t, (κ / 2) * eval (w u.toNNReal) g) *
      h (fun j => w (r j))
  have hDc : Continuous D := by
    have hj : Continuous fun z : C(ℝ≥0, Fin K × Fin 1 → ℝ) × ℝ =>
        (κ / 2) * eval (z.1 z.2.toNNReal) g :=
      continuous_const.mul ((MvPolynomial.continuous_eval g).comp
        (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
    exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
      ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  change (∫ w, D w ∂Q.map (scalePath a)) = 0
  rw [integral_map hsc.measurable.aemeasurable hDc.aestronglyMeasurable]
  let D' (w : C(ℝ≥0, Fin K × Fin 1 → ℝ)) : ℝ :=
    (eval (w (a * t)) f - eval (w (a * s)) f -
      ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ), eval (w u.toNNReal) g) *
      h (fun j => w (a * r j))
  have hDD' : ∀ w, D (scalePath a w) = D' w := by
    intro w
    dsimp only [D, D']
    have hscale : ∀ t' : ℝ≥0, scalePath a w t' = w (a * t') := fun _ => rfl
    simp_rw [hscale]
    congr 1
    congr 1
    have harg : ∀ u : ℝ, eval (w (a * u.toNNReal)) g = eval (w ((κ / 2 * u).toNNReal)) g := by
      intro u
      have haeq : a = (κ / 2).toNNReal :=
        NNReal.eq (by change κ / 2 = ↑(κ / 2).toNNReal; rw [Real.coe_toNNReal _ (by positivity)])
      rw [haeq, ← Real.toNNReal_mul (by positivity)]
    simp_rw [harg]
    have hkne : (κ / 2 : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun v => eval (w v.toNNReal) g) hkne]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hkne, one_mul, NNReal.coe_mul, NNReal.coe_mul]
    rfl
  simp_rw [hDD']
  obtain ⟨Bf, hBf⟩ := Coalescent.exists_bound_eval_gameteSimplex f
  obtain ⟨Bg, hBg⟩ := Coalescent.exists_bound_eval_gameteSimplex g
  have hD'c : Continuous D' := by
    have hj : Continuous fun z : C(ℝ≥0, Fin K × Fin 1 → ℝ) × ℝ => eval (z.1 z.2.toNNReal) g :=
      (MvPolynomial.continuous_eval g).comp
        (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const (a * t))).sub
      ((MvPolynomial.continuous_eval f).comp (continuous_eval_const (a * s)))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (a * r j)))
  have hD'int : Integrable D' Q := by
    apply Integrable.of_bound hD'c.aestronglyMeasurable
      ((Bf + Bf + Bg * |((a * t : ℝ≥0) : ℝ) - ((a * s : ℝ≥0) : ℝ)|) * ‖h‖)
    filter_upwards [hQmem] with w hw
    have hJw : ‖∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ), eval (w u.toNNReal) g‖ ≤
        Bg * |((a * t : ℝ≥0) : ℝ) - ((a * s : ℝ≥0) : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
        rw [Real.norm_eq_abs]; exact hBg _ (hw _)
    have hwD : ‖eval (w (a * t)) f - eval (w (a * s)) f -
        ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ), eval (w u.toNNReal) g‖ ≤
        Bf + Bf + Bg * |((a * t : ℝ≥0) : ℝ) - ((a * s : ℝ≥0) : ℝ)| :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (by rw [Real.norm_eq_abs]; exact hBf _ (hw _))
          (by rw [Real.norm_eq_abs]; exact hBf _ (hw _)))) hJw)
    dsimp only [D']
    rw [norm_mul]
    exact mul_le_mul hwD (h.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans hwD)
  have hComp : (∫ w, D' w ∂Q) = ∫ x, ∫ w, D' w ∂κK x ∂ν₀ := by
    dsimp only [Q] at hD'int ⊢
    rw [Measure.comp_eq_comp_const_apply] at hD'int ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hD'int
  rw [hComp]
  have hzero : ∀ x : gameteSimplex K 1, (∫ w, D' w ∂κK x) = 0 := fun x =>
    (hκK x).2.2.2 f (a * s) (a * t) (mul_le_mul_of_nonneg_left hst zero_le)
      k (fun j => a * r j) (fun j => mul_le_mul_of_nonneg_left (hr j) zero_le) h
  simp [hzero]

end Existence

section GeneratorAndODE

private def singleAlleleConfig {K : ℕ} (i : Fin K) (m : ℕ) : Config K 1 where
  a := Function.update (fun _ => 0) i m
  b := fun _ => 0
  c := fun _ _ => 0

private theorem singleAlleleConfig_nB {K : ℕ} (i : Fin K) (m : ℕ) :
    (singleAlleleConfig i m).nB = 0 := by
  simp [singleAlleleConfig, Config.nB, Config.sumB, Config.t]

private theorem singleAlleleConfig_n {K : ℕ} (i : Fin K) (m : ℕ) :
    (singleAlleleConfig i m).n = m := by
  simp [singleAlleleConfig, Config.n, Config.sumA, Config.sumB, Config.t, sum_update]

private theorem eval_sampleMonomial_singleAllele {K : ℕ} (x : Fin K × Fin 1 → ℝ)
    (i : Fin K) (m : ℕ) :
    eval x (sampleMonomial (singleAlleleConfig i m)) = x (i, (0 : Fin 1)) ^ m := by
  have hB : eval x (partB (singleAlleleConfig i m)) = 1 := by simp [partB, singleAlleleConfig]
  have hC : eval x (partC (singleAlleleConfig i m)) = 1 := by simp [partC, singleAlleleConfig]
  have hA : eval x (partA (singleAlleleConfig i m)) = x (i, (0 : Fin 1)) ^ m := by
    simp only [partA, singleAlleleConfig, map_prod, map_pow, margA, eval_X, Fin.sum_univ_one]
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [Function.update_of_ne hk]
    · simp
  rw [sampleMonomial, map_mul, map_mul, hA, hB, hC, mul_one, mul_one]

private theorem dropA_singleAllele {K : ℕ} (i : Fin K) (m : ℕ) :
    (singleAlleleConfig i m).dropA i = singleAlleleConfig i (m - 1) := by
  refine Config.ext ?_ rfl rfl
  funext k
  by_cases hk : k = i
  · subst hk; simp [singleAlleleConfig, Config.dropA, decf]
  · simp [singleAlleleConfig, Config.dropA, decf, Function.update_of_ne hk]

private theorem eval_twoEpochGen_homozygosity2 {K : ℕ} (hK : 0 < K) {κ θ : ℝ} (hκ : κ ≠ 0)
    {x : Fin K × Fin 1 → ℝ} (hx : x ∈ gameteSimplex K 1) :
    (κ / 2) * eval x (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
        (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity2 K)) =
      (κ + θ / K) - (κ + θ) * eval x (homozygosity2 K) := by
  have hpiB : (∑ _ : Fin 1, (1 : ℝ)) = 1 := by simp
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_x : (∑ i : Fin K, x (i, (0 : Fin 1))) = 1 := by
    have h := hx.2
    rw [Fintype.sum_prod_type] at h
    simpa using h
  have hterm : ∀ i : Fin K,
      eval x (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
          (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (X (i, (0 : Fin 1)) ^ 2)) =
        (2 + 2 * (θ / κ) / K) * x (i, (0 : Fin 1)) -
          (2 + 2 * (θ / κ)) * x (i, (0 : Fin 1)) ^ 2 := by
    intro i
    have hmon : sampleMonomial (singleAlleleConfig i 2) = X (i, (0 : Fin 1)) ^ 2 := by
      simp only [sampleMonomial, partA, partB, partC, singleAlleleConfig, margA, Fin.sum_univ_one]
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hk; simp [Function.update_of_ne hk]
      · simp
    rw [← hmon, eval_twoLocusGenerator_sampleMonomial _ _ _ (sum_kAlleleUniformPi hK) hpiB
      _ _ hx.2, zero_mul, add_zero, diag_of_nB_eq_zero _ (singleAlleleConfig_nB i 2),
      rhs_of_nB_eq_zero _ _ (singleAlleleConfig_nB i 2), singleAlleleConfig_n,
      eval_sampleMonomial_singleAllele]
    have hs1 : ∑ k : Fin K,
        (((singleAlleleConfig i 2).a k * ((singleAlleleConfig i 2).a k - 1) : ℕ) : ℝ) *
          eval x (sampleMonomial ((singleAlleleConfig i 2).dropA k)) =
        2 * x (i, (0 : Fin 1)) := by
      rw [Finset.sum_eq_single i]
      · rw [dropA_singleAllele, eval_sampleMonomial_singleAllele]
        simp only [singleAlleleConfig, Function.update_self]
        norm_num
      · intro k _ hk; simp [singleAlleleConfig, Function.update_of_ne hk]
      · simp
    have hs2 : ∑ k : Fin K, kAlleleUniformPi K k *
        ((((singleAlleleConfig i 2).a k : ℕ) : ℝ) *
          eval x (sampleMonomial ((singleAlleleConfig i 2).dropA k))) =
        (1 / (K : ℝ)) * (2 * x (i, (0 : Fin 1))) := by
      rw [Finset.sum_eq_single i]
      · rw [dropA_singleAllele, eval_sampleMonomial_singleAllele]
        simp only [singleAlleleConfig, Function.update_self, kAlleleUniformPi]
        norm_num
      · intro k _ hk; simp [singleAlleleConfig, Function.update_of_ne hk]
      · simp
    rw [hs1, hs2]
    norm_num
    ring
  have hlin : twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
      (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity2 K) =
      ∑ i : Fin K, twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
        (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (X (i, (0 : Fin 1)) ^ 2) := by
    simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
    exact map_sum (simplexDiffusionOpLin _) _ _
  rw [hlin, map_sum, Finset.sum_congr rfl fun i _ => hterm i, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hsum_x, mul_one]
  have hH2 : eval x (homozygosity2 K) = ∑ i : Fin K, x (i, (0 : Fin 1)) ^ 2 := by
    simp [homozygosity2]
  rw [hH2]
  field_simp [hκ, hKr]

private theorem eval_twoEpochGen_homozygosity3 {K : ℕ} (hK : 0 < K) {κ θ : ℝ} (hκ : κ ≠ 0)
    {x : Fin K × Fin 1 → ℝ} (hx : x ∈ gameteSimplex K 1) :
    (κ / 2) * eval x (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
        (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity3 K)) =
      (3 * κ + 3 * θ / (2 * K)) * eval x (homozygosity2 K) -
        (3 * κ + 3 * θ / 2) * eval x (homozygosity3 K) := by
  have hpiB : (∑ _ : Fin 1, (1 : ℝ)) = 1 := by simp
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hterm : ∀ i : Fin K,
      eval x (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
          (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (X (i, (0 : Fin 1)) ^ 3)) =
        (6 + 3 * (θ / κ) / K) * x (i, (0 : Fin 1)) ^ 2 -
          (6 + 3 * (θ / κ)) * x (i, (0 : Fin 1)) ^ 3 := by
    intro i
    have hmon : sampleMonomial (singleAlleleConfig i 3) = X (i, (0 : Fin 1)) ^ 3 := by
      simp only [sampleMonomial, partA, partB, partC, singleAlleleConfig, margA, Fin.sum_univ_one]
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hk; simp [Function.update_of_ne hk]
      · simp
    rw [← hmon, eval_twoLocusGenerator_sampleMonomial _ _ _ (sum_kAlleleUniformPi hK) hpiB
      _ _ hx.2, zero_mul, add_zero, diag_of_nB_eq_zero _ (singleAlleleConfig_nB i 3),
      rhs_of_nB_eq_zero _ _ (singleAlleleConfig_nB i 3), singleAlleleConfig_n,
      eval_sampleMonomial_singleAllele]
    have hs1 : ∑ k : Fin K,
        (((singleAlleleConfig i 3).a k * ((singleAlleleConfig i 3).a k - 1) : ℕ) : ℝ) *
          eval x (sampleMonomial ((singleAlleleConfig i 3).dropA k)) =
        6 * x (i, (0 : Fin 1)) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [dropA_singleAllele, eval_sampleMonomial_singleAllele]
        simp only [singleAlleleConfig, Function.update_self]
        norm_num
      · intro k _ hk; simp [singleAlleleConfig, Function.update_of_ne hk]
      · simp
    have hs2 : ∑ k : Fin K, kAlleleUniformPi K k *
        ((((singleAlleleConfig i 3).a k : ℕ) : ℝ) *
          eval x (sampleMonomial ((singleAlleleConfig i 3).dropA k))) =
        (1 / (K : ℝ)) * (3 * x (i, (0 : Fin 1)) ^ 2) := by
      rw [Finset.sum_eq_single i]
      · rw [dropA_singleAllele, eval_sampleMonomial_singleAllele]
        simp only [singleAlleleConfig, Function.update_self, kAlleleUniformPi]
        norm_num
      · intro k _ hk; simp [singleAlleleConfig, Function.update_of_ne hk]
      · simp
    rw [hs1, hs2]
    norm_num
    ring
  have hlin : twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
      (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity3 K) =
      ∑ i : Fin K, twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
        (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (X (i, (0 : Fin 1)) ^ 3) := by
    simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
    exact map_sum (simplexDiffusionOpLin _) _ _
  rw [hlin, map_sum, Finset.sum_congr rfl fun i _ => hterm i, sum_sub_distrib,
    ← mul_sum, ← mul_sum]
  have hH2 : eval x (homozygosity2 K) = ∑ i : Fin K, x (i, (0 : Fin 1)) ^ 2 := by
    simp [homozygosity2]
  have hH3 : eval x (homozygosity3 K) = ∑ i : Fin K, x (i, (0 : Fin 1)) ^ 3 := by
    simp [homozygosity3]
  rw [hH2, hH3]
  field_simp [hκ, hKr]
  ring

/-- Ancestral stationary pair and triple homozygosities at `κ_anc = 1`. -/
theorem ancestral_homozygosity_eq {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν₀ : Measure (gameteSimplex K 1)}
    (hν₀ : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν₀) :
    (∫ x, eval (x : Fin K × Fin 1 → ℝ) (homozygosity2 K) ∂ν₀) =
        (1 + θ / K) / (1 + θ) ∧
      (∫ x, eval (x : Fin K × Fin 1 → ℝ) (homozygosity3 K) ∂ν₀) =
        (1 + θ / K) * (2 + θ / K) / ((1 + θ) * (2 + θ)) := by
  let _ : IsProbabilityMeasure ν₀ := hν₀.1
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have h1 : (∫ x, eval (x : Fin K × Fin 1 → ℝ) (homozygosity2 K) ∂ν₀) =
      (1 + θ / K) / (1 + θ) := by
    have hi : ∀ i : Fin K,
        (∫ x, (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 2 ∂ν₀) =
          (1 / (K : ℝ)) * ((1 + θ / K) / (1 + θ)) := by
      intro i
      have hm := kAlleleStationary_sampleMoment hK hθ hν₀ (fun _ : Fin 2 => i)
      have hprod : ∀ x : gameteSimplex K 1,
          (∏ _ : Fin 2, (x : Fin K × Fin 1 → ℝ) (i, 0)) = (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 2 :=
        fun x => by simp [sq]
      simp_rw [hprod] at hm
      rw [hm]
      have hq : qOne θ (kAlleleUniformPi K)
            (fun j => EsfPair.countIn (fun _ : Fin 2 => i) j Finset.univ) =
          rising (θ / K) 2 / rising θ 2 := by
        rw [qOne, EsfPair.sum_countIn_univ]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp [kAlleleUniformPi, EsfPair.countIn, div_eq_mul_inv]
        · intro j _ hji
          have hc : EsfPair.countIn (fun _ : Fin 2 => i) j Finset.univ = 0 := by
            simp [EsfPair.countIn, Ne.symm hji]
          rw [hc, rising_zero]
        · simp
      rw [hq]
      simp only [rising, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
        add_zero, Nat.cast_one]
      have hθne : θ ≠ 0 := hθ.ne'
      have h1θ : 1 + θ ≠ 0 := by positivity
      field_simp [hKr, hθne, h1θ]
      ring
    have he : (fun x : gameteSimplex K 1 => eval (x : Fin K × Fin 1 → ℝ) (homozygosity2 K)) =
        fun x : gameteSimplex K 1 => ∑ i : Fin K, (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 2 := by
      funext x; simp [homozygosity2]
    rw [he, integral_finsetSum]
    · simp_rw [hi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_one_div_cancel hKr, one_mul]
    · intro i _
      have hc : Continuous (fun x : gameteSimplex K 1 => (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 2) :=
        ((continuous_apply (i, (0 : Fin 1))).comp continuous_subtype_val).pow 2
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : (∫ x, eval (x : Fin K × Fin 1 → ℝ) (homozygosity3 K) ∂ν₀) =
      (1 + θ / K) * (2 + θ / K) / ((1 + θ) * (2 + θ)) := by
    have hi : ∀ i : Fin K,
        (∫ x, (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 3 ∂ν₀) =
          (1 / (K : ℝ)) * ((1 + θ / K) * (2 + θ / K) / ((1 + θ) * (2 + θ))) := by
      intro i
      have hm := kAlleleStationary_sampleMoment hK hθ hν₀ (fun _ : Fin 3 => i)
      have hprod : ∀ x : gameteSimplex K 1,
          (∏ _ : Fin 3, (x : Fin K × Fin 1 → ℝ) (i, 0)) = (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 3 :=
        fun x => by simp [pow_succ]
      simp_rw [hprod] at hm
      rw [hm]
      have hq : qOne θ (kAlleleUniformPi K)
            (fun j => EsfPair.countIn (fun _ : Fin 3 => i) j Finset.univ) =
          rising (θ / K) 3 / rising θ 3 := by
        rw [qOne, EsfPair.sum_countIn_univ]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp [kAlleleUniformPi, EsfPair.countIn, div_eq_mul_inv]
        · intro j _ hji
          have hc : EsfPair.countIn (fun _ : Fin 3 => i) j Finset.univ = 0 := by
            simp [EsfPair.countIn, Ne.symm hji]
          rw [hc, rising_zero]
        · simp
      rw [hq]
      simp only [rising, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
        add_zero, Nat.cast_one, Nat.cast_ofNat]
      have hθne : θ ≠ 0 := hθ.ne'
      have h1θ : 1 + θ ≠ 0 := by positivity
      have h2θ : 2 + θ ≠ 0 := by positivity
      field_simp [hKr, hθne, h1θ, h2θ]
      ring
    have he : (fun x : gameteSimplex K 1 => eval (x : Fin K × Fin 1 → ℝ) (homozygosity3 K)) =
        fun x : gameteSimplex K 1 => ∑ i : Fin K, (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 3 := by
      funext x; simp [homozygosity3]
    rw [he, integral_finsetSum]
    · simp_rw [hi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_one_div_cancel hKr, one_mul]
    · intro i _
      have hc : Continuous (fun x : gameteSimplex K 1 => (x : Fin K × Fin 1 → ℝ) (i, 0) ^ 3) :=
        ((continuous_apply (i, (0 : Fin 1))).comp continuous_subtype_val).pow 3
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨h1, h2⟩

private theorem eq_of_hasDerivAt_zero_Ioi {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt φ 0 u) (h0 : φ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    φ t = 0 := by
  have hint : interior (Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hle : φ t ≤ φ 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun u hu => (hderiv u (hint ▸ hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hderiv u (hint ▸ hu)).deriv])
      Set.self_mem_Ici ht ht
  have hge : -φ t ≤ -φ 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.neg
      (fun u hu => (hderiv u (hint ▸ hu)).neg.differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have h := (hderiv u (hint ▸ hu)).neg
        rw [neg_zero] at h
        rw [h.deriv])
      Set.self_mem_Ici ht ht
  linarith

private theorem continuous_eval_path_integral {K : ℕ}
    {P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex K 1) (f : MvPolynomial (Fin K × Fin 1) ℝ) :
    Continuous (fun t : ℝ => ∫ w, eval (w t.toNNReal) f ∂P) := by
  obtain ⟨B, hB⟩ := Coalescent.exists_bound_eval_gameteSimplex f
  refine continuous_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · intro t
    exact ((MvPolynomial.continuous_eval f).comp
      (continuous_eval_const t.toNNReal)).aestronglyMeasurable
  · intro t
    filter_upwards [hmem] with w hw
    rw [Real.norm_eq_abs]
    exact hB _ (hw _)
  · filter_upwards with w
    exact (MvPolynomial.continuous_eval f).comp
      (w.continuous.comp continuous_real_toNNReal)

private theorem twoEpoch_integral_eq {K : ℕ} (hK : 0 < K) {κ θ : ℝ}
    {ν₀ : Measure (gameteSimplex K 1)} {P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)}
    (hP : IsTwoEpochKAlleleLaw hK κ θ ν₀ P) (f : MvPolynomial (Fin K × Fin 1) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, eval (w t.toNNReal) f ∂P) - (∫ w, eval (w 0) f ∂P) =
      ∫ u in (0 : ℝ)..t,
        ∫ w, (κ / 2) * eval (w u.toNNReal)
          (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
            (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 f) ∂P := by
  let _ : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let g := twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
    (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 f
  obtain ⟨Bf, hBf⟩ := Coalescent.exists_bound_eval_gameteSimplex f
  obtain ⟨Bg, hBg⟩ := Coalescent.exists_bound_eval_gameteSimplex g
  have hm := hP.martingale f 0 t.toNNReal zero_le 0 Fin.elim0 (fun j => j.elim0)
    (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
    Real.coe_toNNReal t ht] at hm
  have hif : ∀ s : ℝ≥0, Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) => eval (w s) f) P := by
    intro s
    refine Integrable.mono' (integrable_const Bf)
      ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s)).aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs]; exact hBf _ (hw s)
  have hjoint : Continuous fun p : C(ℝ≥0, Fin K × Fin 1 → ℝ) × ℝ =>
      (κ / 2) * eval (p.1 p.2.toNNReal) g :=
    continuous_const.mul ((MvPolynomial.continuous_eval g).comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hci : Continuous fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
      ∫ u in (0 : ℝ)..t, (κ / 2) * eval (w u.toNNReal) g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
  have hii : Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
      ∫ u in (0 : ℝ)..t, (κ / 2) * eval (w u.toNNReal) g) P := by
    refine Integrable.mono' (integrable_const ((|κ / 2| * Bg) * |t - 0|))
      hci.aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hBg _ (hw _)) (abs_nonneg _)
  have hif_sub : Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
      eval (w t.toNNReal) f - eval (w 0) f) P :=
    (hif t.toNNReal).sub (hif 0)
  rw [integral_sub hif_sub hii, integral_sub (hif t.toNNReal) (hif 0)] at hm
  have hsub : (∫ w, eval (w t.toNNReal) f ∂P) - (∫ w, eval (w 0) f ∂P) =
      ∫ w, (∫ u in (0 : ℝ)..t, (κ / 2) * eval (w u.toNNReal) g) ∂P := sub_eq_zero.mp hm
  rw [hsub]
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  have hprod : Integrable (Function.uncurry fun (w : C(ℝ≥0, Fin K × Fin 1 → ℝ)) (u : ℝ) =>
      (κ / 2) * eval (w u.toNNReal) g) (P.prod μ) := by
    refine Integrable.mono' (integrable_const (|κ / 2| * Bg)) hjoint.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(P.prod μ), ∀ s, p.1 s ∈ gameteSimplex K 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae hP.mem
    filter_upwards [hae] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hBg _ (hp _)) (abs_nonneg _)
  have hswap := integral_integral_swap hprod
  simp_rw [intervalIntegral.integral_of_le ht]
  exact hswap

/-- Exact finite-`K` pair and triple homozygosities at forward time `τ ≥ 0` for the two-epoch
`K`-allele Wright–Fisher diffusion starting from ancestral equilibrium (`κ_anc = 1`). -/
theorem twoEpoch_agreements_eq {K : ℕ} (hK : 0 < K) {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    {ν₀ : Measure (gameteSimplex K 1)}
    (hν₀ : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν₀)
    {P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)} (hP : IsTwoEpochKAlleleLaw hK κ θ ν₀ P)
    (τ : ℝ≥0) :
    let α := κ + θ
    let β := 3 * κ + 3 * θ / 2
    let m2_0 := (1 + θ / K) / (1 + θ)
    let m3_0 := (1 + θ / K) * (2 + θ / K) / ((1 + θ) * (2 + θ))
    let A2 := (κ + θ / K) / α
    let B2 := m2_0 - A2
    let A3 := (3 * κ + 3 * θ / (2 * K)) * A2 / β
    let B3 := (3 * κ + 3 * θ / (2 * K)) * B2 / (β - α)
    let C3 := m3_0 - A3 - B3
    twoEpochPairAgreement P τ = A2 + B2 * Real.exp (-(α * (τ : ℝ))) ∧
      twoEpochTripleAgreement P τ =
        A3 + B3 * Real.exp (-(α * (τ : ℝ))) + C3 * Real.exp (-(β * (τ : ℝ))) := by
  intro α β m2_0 m3_0 A2 B2 A3 B3 C3
  let _ : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let m₂ (t : ℝ) : ℝ := ∫ w, eval (w t.toNNReal) (homozygosity2 K) ∂P
  let m₃ (t : ℝ) : ℝ := ∫ w, eval (w t.toNNReal) (homozygosity3 K) ∂P
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβα : 0 < β - α := by dsimp [α, β]; linarith
  have hm2c : Continuous m₂ := continuous_eval_path_integral hP.mem (homozygosity2 K)
  have hm3c : Continuous m₃ := continuous_eval_path_integral hP.mem (homozygosity3 K)
  have hm2_0 : m₂ 0 = m2_0 := by
    have h0 := (ancestral_homozygosity_eq hK hθ hν₀).1
    dsimp [m₂]
    rw [Real.toNNReal_zero, ← integral_map (continuous_eval_const 0).aemeasurable
      (MvPolynomial.continuous_eval _).aestronglyMeasurable, hP.initial,
      integral_map measurable_subtype_coe.aemeasurable
        (MvPolynomial.continuous_eval _).aestronglyMeasurable]
    exact h0
  have hm3_0 : m₃ 0 = m3_0 := by
    have h0 := (ancestral_homozygosity_eq hK hθ hν₀).2
    dsimp [m₃]
    rw [Real.toNNReal_zero, ← integral_map (continuous_eval_const 0).aemeasurable
      (MvPolynomial.continuous_eval _).aestronglyMeasurable, hP.initial,
      integral_map measurable_subtype_coe.aemeasurable
        (MvPolynomial.continuous_eval _).aestronglyMeasurable]
    exact h0
  -- Pair ODE
  let g₂ (t : ℝ) : ℝ := A2 + B2 * Real.exp (-(α * t))
  have hm2_int : ∀ t ≥ 0, m₂ t = m2_0 + ∫ u in (0 : ℝ)..t, ((κ + θ / K) - α * m₂ u) := by
    intro t ht
    have he := twoEpoch_integral_eq hK hP (homozygosity2 K) ht
    have hinner : ∀ u : ℝ,
        (∫ w, (κ / 2) * eval (w u.toNNReal)
            (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
              (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity2 K)) ∂P) =
          (κ + θ / K) - α * m₂ u := by
      intro u
      have hcongr : (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
          (κ / 2) * eval (w u.toNNReal)
            (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
              (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity2 K))) =ᵐ[P]
          fun w => (κ + θ / K) - α * eval (w u.toNNReal) (homozygosity2 K) := by
        filter_upwards [hP.mem] with w hw
        exact eval_twoEpochGen_homozygosity2 hK hκ.ne' (hw _)
      obtain ⟨B, hB⟩ := Coalescent.exists_bound_eval_gameteSimplex (homozygosity2 K)
      have hint2 : Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
          eval (w u.toNNReal) (homozygosity2 K)) P := by
        refine Integrable.mono' (integrable_const B)
          ((MvPolynomial.continuous_eval _).comp (continuous_eval_const _)).aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw; rw [Real.norm_eq_abs]; exact hB _ (hw _)
      rw [integral_congr_ae hcongr, integral_sub (integrable_const _) (hint2.const_mul α),
        integral_const, integral_const_mul]
      simp [m₂]
    simp_rw [hinner] at he
    have hm2_0' : (∫ w, eval (w 0) (homozygosity2 K) ∂P) = m2_0 := by
      simpa [m₂, Real.toNNReal_zero] using hm2_0
    rw [hm2_0'] at he
    change m₂ t - m2_0 = _ at he
    linarith
  have hm2_eq : ∀ t ≥ 0, m₂ t = g₂ t := by
    let φ₂ (t : ℝ) : ℝ := Real.exp (α * t) * (m₂ t - g₂ t)
    have hφ2c : ContinuousOn φ₂ (Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hm2c.sub (by dsimp [g₂]; fun_prop))).continuousOn
    have hφ2d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt φ₂ 0 u := by
      intro u hu
      have hF : Continuous (fun v : ℝ => (κ + θ / K) - α * m₂ v) := by fun_prop
      have hIntD : HasDerivAt (fun t : ℝ => m2_0 + ∫ v in (0 : ℝ)..t, ((κ + θ / K) - α * m₂ v))
          ((κ + θ / K) - α * m₂ u) u :=
        (intervalIntegral.integral_hasStrictDerivAt_right (hF.intervalIntegrable 0 u)
          (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).hasDerivAt.const_add m2_0
      have hm2d : HasDerivAt m₂ ((κ + θ / K) - α * m₂ u) u := by
        refine hIntD.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact hm2_int v (le_of_lt hv)
      have hg2d : HasDerivAt g₂ (-(α * B2 * Real.exp (-(α * u)))) u := by
        have h1 : HasDerivAt (fun t : ℝ => -(α * t)) (-α) u := by
          simpa [neg_mul] using (hasDerivAt_id' u).const_mul (-α)
        have h2 := (((Real.hasDerivAt_exp (-(α * u))).comp u h1).const_mul B2).const_add A2
        change HasDerivAt g₂ (B2 * (Real.exp (-(α * u)) * -α)) u at h2
        rwa [show B2 * (Real.exp (-(α * u)) * -α) = -(α * B2 * Real.exp (-(α * u))) by ring] at h2
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (α * t)) (α * Real.exp (α * u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => α * t) α u := by
          simpa using (hasDerivAt_id u).const_mul α
        have h2 := (Real.hasDerivAt_exp (α * u)).comp u h1
        change HasDerivAt (fun t : ℝ => Real.exp (α * t)) (Real.exp (α * u) * α) u at h2
        rwa [mul_comm] at h2
      have hmul := hexp.mul (hm2d.sub hg2d)
      change HasDerivAt φ₂
        (α * Real.exp (α * u) * (m₂ u - g₂ u) +
          Real.exp (α * u) * (((κ + θ / K) - α * m₂ u) - -(α * B2 * Real.exp (-(α * u))))) u
        at hmul
      have hA2 : α * A2 = κ + θ / K := mul_div_cancel₀ _ hα.ne'
      have hder : α * Real.exp (α * u) * (m₂ u - g₂ u) +
          Real.exp (α * u) * (((κ + θ / K) - α * m₂ u) - -(α * B2 * Real.exp (-(α * u)))) = 0 := by
        dsimp only [g₂]
        linear_combination -Real.exp (α * u) * hA2
      rwa [hder] at hmul
    have hφ20 : φ₂ 0 = 0 := by simp [φ₂, g₂, hm2_0, B2]
    intro t ht
    have hzero := eq_of_hasDerivAt_zero_Ioi hφ2c hφ2d hφ20 ht
    have hexpne : Real.exp (α * t) ≠ 0 := (Real.exp_pos _).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hexpne)
  -- Triple ODE
  let g₃ (t : ℝ) : ℝ := A3 + B3 * Real.exp (-(α * t)) + C3 * Real.exp (-(β * t))
  have hm3_int : ∀ t ≥ 0,
      m₃ t = m3_0 + ∫ u in (0 : ℝ)..t, ((3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u) := by
    intro t ht
    have he := twoEpoch_integral_eq hK hP (homozygosity3 K) ht
    have hinner : ∀ u : ℝ,
        (∫ w, (κ / 2) * eval (w u.toNNReal)
            (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
              (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity3 K)) ∂P) =
          (3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u := by
      intro u
      have hcongr : (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
          (κ / 2) * eval (w u.toNNReal)
            (twoLocusGenerator (θ / κ) 1 0 (kAlleleUniformPi K)
              (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (homozygosity3 K))) =ᵐ[P]
          fun w => (3 * κ + 3 * θ / (2 * K)) * eval (w u.toNNReal) (homozygosity2 K) -
            β * eval (w u.toNNReal) (homozygosity3 K) := by
        filter_upwards [hP.mem] with w hw
        exact eval_twoEpochGen_homozygosity3 hK hκ.ne' (hw _)
      obtain ⟨B₂, hB₂⟩ := Coalescent.exists_bound_eval_gameteSimplex (homozygosity2 K)
      obtain ⟨B₃, hB₃⟩ := Coalescent.exists_bound_eval_gameteSimplex (homozygosity3 K)
      have hint2 : Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
          eval (w u.toNNReal) (homozygosity2 K)) P := by
        refine Integrable.mono' (integrable_const B₂)
          ((MvPolynomial.continuous_eval _).comp (continuous_eval_const _)).aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw; rw [Real.norm_eq_abs]; exact hB₂ _ (hw _)
      have hint3 : Integrable (fun w : C(ℝ≥0, Fin K × Fin 1 → ℝ) =>
          eval (w u.toNNReal) (homozygosity3 K)) P := by
        refine Integrable.mono' (integrable_const B₃)
          ((MvPolynomial.continuous_eval _).comp (continuous_eval_const _)).aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw; rw [Real.norm_eq_abs]; exact hB₃ _ (hw _)
      rw [integral_congr_ae hcongr, integral_sub (hint2.const_mul _) (hint3.const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hinner] at he
    have hm3_0' : (∫ w, eval (w 0) (homozygosity3 K) ∂P) = m3_0 := by
      simpa [m₃, Real.toNNReal_zero] using hm3_0
    rw [hm3_0'] at he
    change m₃ t - m3_0 = _ at he
    linarith
  have hm3_eq : ∀ t ≥ 0, m₃ t = g₃ t := by
    let φ₃ (t : ℝ) : ℝ := Real.exp (β * t) * (m₃ t - g₃ t)
    have hφ3c : ContinuousOn φ₃ (Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hm3c.sub (by dsimp [g₃]; fun_prop))).continuousOn
    have hφ3d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt φ₃ 0 u := by
      intro u hu
      have hF : Continuous (fun v : ℝ => (3 * κ + 3 * θ / (2 * K)) * m₂ v - β * m₃ v) := by
        fun_prop
      have hIntD : HasDerivAt (fun t : ℝ => m3_0 +
          ∫ v in (0 : ℝ)..t, ((3 * κ + 3 * θ / (2 * K)) * m₂ v - β * m₃ v))
          ((3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u) u :=
        (intervalIntegral.integral_hasStrictDerivAt_right (hF.intervalIntegrable 0 u)
          (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).hasDerivAt.const_add m3_0
      have hm3d : HasDerivAt m₃ ((3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u) u := by
        refine hIntD.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact hm3_int v (le_of_lt hv)
      have hg3d : HasDerivAt g₃
          (-(α * B3 * Real.exp (-(α * u))) - β * C3 * Real.exp (-(β * u))) u := by
        have h1 : HasDerivAt (fun t : ℝ => -(α * t)) (-α) u := by
          simpa [neg_mul] using (hasDerivAt_id' u).const_mul (-α)
        have h2 : HasDerivAt (fun t : ℝ => -(β * t)) (-β) u := by
          simpa [neg_mul] using (hasDerivAt_id' u).const_mul (-β)
        have hd1 := (((Real.hasDerivAt_exp (-(α * u))).comp u h1).const_mul B3).const_add A3
        have hd2 := ((Real.hasDerivAt_exp (-(β * u))).comp u h2).const_mul C3
        have h3 := hd1.add hd2
        change HasDerivAt g₃
          (B3 * (Real.exp (-(α * u)) * -α) + C3 * (Real.exp (-(β * u)) * -β)) u at h3
        rwa [show B3 * (Real.exp (-(α * u)) * -α) + C3 * (Real.exp (-(β * u)) * -β) =
            -(α * B3 * Real.exp (-(α * u))) - β * C3 * Real.exp (-(β * u)) by ring] at h3
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (β * t)) (β * Real.exp (β * u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => β * t) β u := by
          simpa using (hasDerivAt_id u).const_mul β
        have h2 := (Real.hasDerivAt_exp (β * u)).comp u h1
        change HasDerivAt (fun t : ℝ => Real.exp (β * t)) (Real.exp (β * u) * β) u at h2
        rwa [mul_comm] at h2
      have hmul := hexp.mul (hm3d.sub hg3d)
      change HasDerivAt φ₃
        (β * Real.exp (β * u) * (m₃ u - g₃ u) +
          Real.exp (β * u) * (((3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u) -
            (-(α * B3 * Real.exp (-(α * u))) - β * C3 * Real.exp (-(β * u))))) u at hmul
      have hm2u : m₂ u = g₂ u := hm2_eq u (le_of_lt hu)
      have hA3 : β * A3 = (3 * κ + 3 * θ / (2 * K)) * A2 := mul_div_cancel₀ _ hβ.ne'
      have hB3 : (β - α) * B3 = (3 * κ + 3 * θ / (2 * K)) * B2 := mul_div_cancel₀ _ hβα.ne'
      have hder : β * Real.exp (β * u) * (m₃ u - g₃ u) +
          Real.exp (β * u) * (((3 * κ + 3 * θ / (2 * K)) * m₂ u - β * m₃ u) -
            (-(α * B3 * Real.exp (-(α * u))) - β * C3 * Real.exp (-(β * u)))) = 0 := by
        rw [hm2u]
        dsimp only [g₂, g₃]
        linear_combination
          -Real.exp (β * u) * hA3 - Real.exp (β * u) * Real.exp (-(α * u)) * hB3
      rwa [hder] at hmul
    have hφ30 : φ₃ 0 = 0 := by simp [φ₃, g₃, hm3_0, C3]
    intro t ht
    have hzero := eq_of_hasDerivAt_zero_Ioi hφ3c hφ3d hφ30 ht
    have hexpne : Real.exp (β * t) ≠ 0 := (Real.exp_pos _).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hexpne)
  have h2 := hm2_eq (τ : ℝ) τ.property
  have h3 := hm3_eq (τ : ℝ) τ.property
  simpa [m₂, m₃, g₂, g₃, twoEpochPairAgreement, twoEpochTripleAgreement] using And.intro h2 h3

/-- Infinite-alleles (`K → ∞`) pair and triple agreement formulas for a two-epoch Wright–Fisher
diffusion starting from ancestral equilibrium (`κ_anc = 1`) and evolving for duration `τ` at
pair-coalescence speed `κ > 0` with calendar mutation rate `θ / 2`. -/
noncomputable def twoEpochPairLimit (κ θ τ : ℝ) : ℝ :=
  κ / (κ + θ) + (1 / (1 + θ) - κ / (κ + θ)) * Real.exp (-((κ + θ) * τ))

noncomputable def twoEpochTripleLimit (κ θ τ : ℝ) : ℝ :=
  let α := κ + θ
  let β := 3 * κ + 3 * θ / 2
  let A2 := κ / α
  let B2 := 1 / (1 + θ) - A2
  let A3 := 3 * κ * A2 / β
  let B3 := 3 * κ * B2 / (β - α)
  let C3 := 2 / ((1 + θ) * (2 + θ)) - A3 - B3
  A3 + B3 * Real.exp (-(α * τ)) + C3 * Real.exp (-(β * τ))

theorem tendsto_twoEpoch_agreements {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (τ : ℝ≥0)
    (ν₀ : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ))
    (hν₀ : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (ν₀ K hK))
    (hP : ∀ (K : ℕ) (hK : 0 < K), IsTwoEpochKAlleleLaw hK κ θ (ν₀ K hK) (P K hK)) :
    Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochPairAgreement (P K hK) τ else 0)
        atTop (𝓝 (twoEpochPairLimit κ θ (τ : ℝ))) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochTripleAgreement (P K hK) τ else 0)
        atTop (𝓝 (twoEpochTripleLimit κ θ (τ : ℝ))) := by
  have hθK : Tendsto (fun K : ℕ => θ / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat θ
  have hθ2K : Tendsto (fun K : ℕ => 3 * θ / (2 * (K : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (3 * θ / 2)
    refine h.congr fun K => by ring
  let α := κ + θ
  let β := 3 * κ + 3 * θ / 2
  have hA2 : Tendsto (fun K : ℕ => (κ + θ / (K : ℝ)) / α) atTop (𝓝 (κ / α)) := by
    simpa using ((tendsto_const_nhds (x := κ)).add hθK).div_const α
  have hm20 : Tendsto (fun K : ℕ => (1 + θ / (K : ℝ)) / (1 + θ)) atTop (𝓝 (1 / (1 + θ))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hθK).div_const (1 + θ)
  have hB2 : Tendsto (fun K : ℕ => (1 + θ / (K : ℝ)) / (1 + θ) - (κ + θ / (K : ℝ)) / α)
      atTop (𝓝 (1 / (1 + θ) - κ / α)) := hm20.sub hA2
  have h2 : Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochPairAgreement (P K hK) τ else 0)
      atTop (𝓝 (twoEpochPairLimit κ θ (τ : ℝ))) := by
    have hlim := hA2.add (hB2.mul (tendsto_const_nhds (x := Real.exp (-(α * (τ : ℝ))))))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : 0 < K := hK
    rw [dite_eq_left hKpos, (twoEpoch_agreements_eq hKpos hκ hθ (hν₀ K hKpos) (hP K hKpos) τ).1]
  have hm30 : Tendsto (fun K : ℕ =>
      (1 + θ / (K : ℝ)) * (2 + θ / (K : ℝ)) / ((1 + θ) * (2 + θ)))
      atTop (𝓝 (2 / ((1 + θ) * (2 + θ)))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hθK).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add hθK)
    simpa using h.div_const ((1 + θ) * (2 + θ))
  have hc3 : Tendsto (fun K : ℕ => 3 * κ + 3 * θ / (2 * (K : ℝ))) atTop (𝓝 (3 * κ)) := by
    simpa using (tendsto_const_nhds (x := 3 * κ)).add hθ2K
  have hA3 : Tendsto (fun K : ℕ =>
      (3 * κ + 3 * θ / (2 * (K : ℝ))) * ((κ + θ / (K : ℝ)) / α) / β)
      atTop (𝓝 (3 * κ * (κ / α) / β)) := (hc3.mul hA2).div_const β
  have hB3 : Tendsto (fun K : ℕ =>
      (3 * κ + 3 * θ / (2 * (K : ℝ))) *
        ((1 + θ / (K : ℝ)) / (1 + θ) - (κ + θ / (K : ℝ)) / α) / (β - α))
      atTop (𝓝 (3 * κ * (1 / (1 + θ) - κ / α) / (β - α))) := (hc3.mul hB2).div_const (β - α)
  have hC3 : Tendsto (fun K : ℕ =>
      (1 + θ / (K : ℝ)) * (2 + θ / (K : ℝ)) / ((1 + θ) * (2 + θ)) -
        (3 * κ + 3 * θ / (2 * (K : ℝ))) * ((κ + θ / (K : ℝ)) / α) / β -
        (3 * κ + 3 * θ / (2 * (K : ℝ))) *
          ((1 + θ / (K : ℝ)) / (1 + θ) - (κ + θ / (K : ℝ)) / α) / (β - α))
      atTop (𝓝 (2 / ((1 + θ) * (2 + θ)) - 3 * κ * (κ / α) / β -
        3 * κ * (1 / (1 + θ) - κ / α) / (β - α))) := (hm30.sub hA3).sub hB3
  have h3 : Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochTripleAgreement (P K hK) τ else 0)
      atTop (𝓝 (twoEpochTripleLimit κ θ (τ : ℝ))) := by
    have hlim := (hA3.add (hB3.mul (tendsto_const_nhds (x := Real.exp (-(α * (τ : ℝ))))))).add
      (hC3.mul (tendsto_const_nhds (x := Real.exp (-(β * (τ : ℝ))))))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : 0 < K := hK
    rw [dite_eq_left hKpos, (twoEpoch_agreements_eq hKpos hκ hθ (hν₀ K hKpos) (hP K hKpos) τ).2]
  exact ⟨h2, h3⟩

private theorem exp_neg_mul_log_two (m : ℕ) :
    Real.exp (-((m : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ m := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]

/-- Exact rational values for Witness 1 (`κ = 2`, `θ = 1`, `τ = 2 ln 2`):
`p₂ = 85/128 > 1/2`, `p₃ = 781313/1474560`, ESF-relation defect `-14777/104693760 ≠ 0`. -/
theorem twoEpoch_witness_rate_two_values :
    twoEpochPairLimit 2 1 (2 * Real.log 2) = 85 / 128 ∧
      twoEpochTripleLimit 2 1 (2 * Real.log 2) = 781313 / 1474560 := by
  have h6 : Real.exp (-((2 + 1 : ℝ) * (2 * Real.log 2))) = 1 / 64 := by
    rw [show -((2 + 1 : ℝ) * (2 * Real.log 2)) = -((6 : ℕ) * Real.log 2) by norm_num; ring,
      exp_neg_mul_log_two 6]
    norm_num
  have h15 : Real.exp (-((3 * 2 + 3 * 1 / 2 : ℝ) * (2 * Real.log 2))) = 1 / 32768 := by
    rw [show -((3 * 2 + 3 * 1 / 2 : ℝ) * (2 * Real.log 2)) = -((15 : ℕ) * Real.log 2) by
        norm_num; ring,
      exp_neg_mul_log_two 15]
    norm_num
  constructor
  · unfold twoEpochPairLimit
    rw [h6]
    norm_num
  · unfold twoEpochTripleLimit
    dsimp only
    rw [h6, h15]
    norm_num

/-- Exact rational values for Witness 2 (`κ = 1/2`, `θ = 2`, `τ = 2 ln 2`):
`p₂ = 49/240 < 1/3` (opposite sign), `p₃ = 67/960`, ESF-relation defect `+31/55488 ≠ 0`. -/
theorem twoEpoch_witness_rate_half_values :
    twoEpochPairLimit (1 / 2) 2 (2 * Real.log 2) = 49 / 240 ∧
      twoEpochTripleLimit (1 / 2) 2 (2 * Real.log 2) = 67 / 960 := by
  have h5 : Real.exp (-((1 / 2 + 2 : ℝ) * (2 * Real.log 2))) = 1 / 32 := by
    rw [show -((1 / 2 + 2 : ℝ) * (2 * Real.log 2)) = -((5 : ℕ) * Real.log 2) by norm_num; ring,
      exp_neg_mul_log_two 5]
    norm_num
  have h9 : Real.exp (-((3 * (1 / 2) + 3 * 2 / 2 : ℝ) * (2 * Real.log 2))) = 1 / 512 := by
    rw [show -((3 * (1 / 2) + 3 * 2 / 2 : ℝ) * (2 * Real.log 2)) = -((9 : ℕ) * Real.log 2) by
        norm_num; ring,
      exp_neg_mul_log_two 9]
    norm_num
  constructor
  · unfold twoEpochPairLimit
    rw [h5]
    norm_num
  · unfold twoEpochTripleLimit
    dsimp only
    rw [h5, h9]
    norm_num

/-- **Main refutation theorem (Ewens sampling formula for the Wright–Fisher diffusion of varying size)**:
Two explicit two-epoch `K`-allele Wright–Fisher diffusion families (`κ = 2, θ = 1` and
`κ = 1/2, θ = 2`, each for duration `τ = 2 ln 2`) exist for every `K ≥ 1`, converge as `K → ∞`
to `(85/128, 781313/1474560)` and `(49/240, 67/960)` respectively (matching the variable-size
Kingman coalescent dual), exhibit opposite signs of `p₂ - 1/(1 + θ)`, and neither admits ANY
Ewens parameter `θ' ≥ 0` fitting both pair and triple agreement. -/
theorem wfDiffusion_varyingSize_ewens_refutation :
    let τ : ℝ≥0 := ⟨2 * Real.log 2, mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))⟩
    (∃ (ν₁ : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
       (P₁ : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      (∀ (K : ℕ) (hK : 0 < K),
        IsStationaryLaw 1 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0
          (ν₁ K hK) ∧
        IsTwoEpochKAlleleLaw hK 2 1 (ν₁ K hK) (P₁ K hK)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochPairAgreement (P₁ K hK) τ else 0)
        atTop (𝓝 (85 / 128 : ℝ)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochTripleAgreement (P₁ K hK) τ else 0)
        atTop (𝓝 (781313 / 1474560 : ℝ))) ∧
    (∃ (ν₂ : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
       (P₂ : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      (∀ (K : ℕ) (hK : 0 < K),
        IsStationaryLaw 2 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0
          (ν₂ K hK) ∧
        IsTwoEpochKAlleleLaw hK (1 / 2) 2 (ν₂ K hK) (P₂ K hK)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochPairAgreement (P₂ K hK) τ else 0)
        atTop (𝓝 (49 / 240 : ℝ)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then twoEpochTripleAgreement (P₂ K hK) τ else 0)
        atTop (𝓝 (67 / 960 : ℝ))) ∧
    ((85 / 128 : ℝ) > 1 / (1 + 1) ∧ (49 / 240 : ℝ) < 1 / (1 + 2)) ∧
    (¬ ∃ θ' : ℝ, 0 ≤ θ' ∧
      (85 / 128 : ℝ) = 1 / (1 + θ') ∧
      (781313 / 1474560 : ℝ) = 1 / (1 + θ') * (2 / (2 + θ'))) ∧
    (¬ ∃ θ' : ℝ, 0 ≤ θ' ∧
      (49 / 240 : ℝ) = 1 / (1 + θ') ∧
      (67 / 960 : ℝ) = 1 / (1 + θ') * (2 / (2 + θ'))) := by
  intro τ
  choose ν₁ P₁ h₁ using fun K hK =>
    exists_twoEpochKAlleleLaw hK (by norm_num : (0 : ℝ) < 2) one_pos
  choose ν₂ P₂ h₂ using fun K hK =>
    exists_twoEpochKAlleleLaw hK (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
  have hlim1 := tendsto_twoEpoch_agreements (by norm_num : (0 : ℝ) < 2) one_pos τ ν₁ P₁
    (fun K hK => (h₁ K hK).1) (fun K hK => (h₁ K hK).2)
  have hlim2 := tendsto_twoEpoch_agreements (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) τ ν₂ P₂ (fun K hK => (h₂ K hK).1) (fun K hK => (h₂ K hK).2)
  have hval1 := twoEpoch_witness_rate_two_values
  have hval2 := twoEpoch_witness_rate_half_values
  change Tendsto _ atTop (𝓝 (twoEpochPairLimit 2 1 (2 * Real.log 2))) ∧
      Tendsto _ atTop (𝓝 (twoEpochTripleLimit 2 1 (2 * Real.log 2))) at hlim1
  change Tendsto _ atTop (𝓝 (twoEpochPairLimit (1 / 2) 2 (2 * Real.log 2))) ∧
      Tendsto _ atTop (𝓝 (twoEpochTripleLimit (1 / 2) 2 (2 * Real.log 2))) at hlim2
  rw [hval1.1, hval1.2] at hlim1
  rw [hval2.1, hval2.2] at hlim2
  refine ⟨⟨ν₁, P₁, h₁, hlim1.1, hlim1.2⟩, ⟨ν₂, P₂, h₂, hlim2.1, hlim2.2⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨θ', hθ', hp2, hp3⟩
    rw [ewens_three_from_pair θ' hθ', ← hp2] at hp3
    norm_num at hp3
  · rintro ⟨θ', hθ', hp2, hp3⟩
    rw [ewens_three_from_pair θ' hθ', ← hp2] at hp3
    norm_num at hp3

end GeneratorAndODE

end Rhone.Diffusion
