/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Rhone.MarkovChain.Structured.StructuredMoranSkorokhodLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Half-line Skorokhod J1 scaling limit for two independent overlapping-generation demes

Scaling limit for two isolated demes with overlapping generations (Berestycki 2009, Theorem 2.6,
Eq. (32), p. 49):
1. Identifies the specified one-copy partial-replacement kernel (retain `M - 1` distinct old
   copies, replace one uniformly chosen copy by an independently uniform old parent among all `M`
   copies) with `moranChain M 1 one_pos`.
2. Proves genuine half-line Skorokhod `J1` weak convergence on `(HalfLineCadlag (ℝ × ℝ),
   averagedHalfLineMetric (ℝ × ℝ))` of the accelerated two-deme allele-frequency step paths (clock
   `M^2 / 2` steps per unit time) to the product of two neutral Wright–Fisher diffusions.
3. Instantiates the continuous-time two-deme `J1` limit via `StructuredMoranSkorokhodLimit` at
   zero migration (`q = 0`, `S = Fin 2`).
4. On the literal `M / 2`-step discrete clock, the
   generator on `x^2` equals `x(1 - x) / M → 0 ≠ x(1 - x)`.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion.IndependentDemesOverlapSkorokhod

open Filter Topology MeasureTheory Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

/-- One-copy partial-replacement kernel on `M` gene copies: one uniformly chosen copy dies and is
replaced by an offspring of an independently uniform parent among all `M` old copies. -/
def partialReplacementOneKernel (M : ℕ) (i j : Fin (M + 1)) : ℝ :=
  let pUp := (((M : ℝ) - (i : ℕ)) / M) * ((i : ℕ) / (M : ℝ))
  let pDown := ((i : ℕ) / (M : ℝ)) * (((M : ℝ) - (i : ℕ)) / M)
  (if (j : ℕ) = (i : ℕ) then 1 - pUp - pDown else 0) +
    (if (j : ℕ) = (i : ℕ) + 1 then pUp else 0) +
    (if (i : ℕ) = (j : ℕ) + 1 then pDown else 0)

/-- Exact kernel identity: the one-copy partial-replacement kernel coincides entrywise with the
neutral Moran kernel `moranChain M 1 one_pos`. -/
theorem partialReplacementOneKernel_eq_moran (M : ℕ) (i j : Fin (M + 1)) :
    partialReplacementOneKernel M i j = (moranChain M 1 one_pos).P i j := by
  change partialReplacementOneKernel M i j = moranRow M 1 i j
  unfold partialReplacementOneKernel moranRow
  rw [moranUp_one, moranDown_one]
  have h1 : (((M : ℝ) - (i : ℕ)) / M) * ((i : ℕ) / (M : ℝ)) =
      ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 := by ring
  have h2 : ((i : ℕ) / (M : ℝ)) * (((M : ℝ) - (i : ℕ)) / M) =
      ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 := by ring
  rw [h1, h2]

/-- Pairing two continuous scalar paths into a continuous `ℝ × ℝ`-valued path. -/
def prodContPath (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun t => (w.1 t, w.2 t), w.1.continuous.prodMk w.2.continuous⟩

theorem continuous_prodContPath : Continuous prodContPath :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem continuous_halfLineOfContinuous_prod :
    @Continuous _ _ _ (averagedHalfLineTopology (ℝ × ℝ))
      (HalfLineCadlag.ofContinuous (E := ℝ × ℝ)) := by
  let : TopologicalSpace (HalfLineCadlag (ℝ × ℝ)) := averagedHalfLineTopology (ℝ × ℝ)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply averagedHalfLine_iff_compact_continuityCuts.mpr
  intro T hT _
  exact (continuous_restrictContinuousJ1 (E := ℝ × ℝ) hT.le).tendsto p

private theorem tendsto_integral_coupled_of_uniform_close {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, dist (X n ω) (Y n ω) ≤ ε)
    (F : E →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => dist (∫ ω, F (X n ω) ∂μ n) (∫ ω, F (Y n ω) ∂μ n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε : ℝ := η / (2 * ((L : ℝ) + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [hclose ε he] with n hn
  have hXi : Integrable (fun ω => F (X n ω)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hX n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hYi : Integrable (fun ω => F (Y n ω)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hY n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hbound : dist (∫ ω, F (X n ω) ∂μ n) (∫ ω, F (Y n ω) ∂μ n) ≤ (L : ℝ) * ε := by
    rw [Real.dist_eq, ← integral_sub hXi hYi, ← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C := (L : ℝ) * ε) ?_).trans_eq (by simp)
    filter_upwards [hn] with ω hω
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hω L.property)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hbound.trans_lt (by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((L : ℝ) + 1))).mpr
    calc
      (L : ℝ) * η < (2 * ((L : ℝ) + 1)) * η :=
        mul_lt_mul_of_pos_right (by linarith [show (0 : ℝ) ≤ (L : ℝ) from L.property]) hη
      _ = _ := mul_comm _ _)

noncomputable local instance indDemesOverlapMetric : MetricSpace (HalfLineCadlag (ℝ × ℝ)) :=
  averagedHalfLineMetric (ℝ × ℝ)
noncomputable local instance indDemesOverlapTop : TopologicalSpace (HalfLineCadlag (ℝ × ℝ)) :=
  (averagedHalfLineMetric (ℝ × ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance indDemesOverlapMeas : MeasurableSpace (HalfLineCadlag (ℝ × ℝ)) :=
  @borel _ (averagedHalfLineTopology (ℝ × ℝ))
local instance indDemesOverlapBorel : BorelSpace (HalfLineCadlag (ℝ × ℝ)) :=
  ⟨congrArg (@borel (HalfLineCadlag (ℝ × ℝ))) (averagedHalfLineMetric_topology (ℝ × ℝ)).symm⟩

/-- Joint step-path map for two independent `M`-copy Moran demes on the `M^2 / 2` clock. -/
def pairMoranGridPath (M : ℕ) (ω : (ℕ → Fin (M + 1)) × (ℕ → Fin (M + 1))) :
    HalfLineCadlag (ℝ × ℝ) :=
  HalfLineCadlag.grid (E := ℝ × ℝ) (positiveMoranStep_pos M)
    (fun k => (((ω.1 k : ℕ) : ℝ) / M, ((ω.2 k : ℕ) : ℝ) / M))

theorem measurable_pairMoranGridPath (M : ℕ) :
    Measurable (pairMoranGridPath M) := by
  refine (HalfLineCadlag.measurable_grid_borel (E := ℝ × ℝ) (positiveMoranStep_pos M)).comp ?_
  apply Measurable.of_eval
  intro k
  have hf : Measurable (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M) := Measurable.of_discrete
  exact (hf.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
    (hf.comp ((measurable_pi_apply k).comp measurable_snd))

/-- Borel half-line `J1` probability law of the joint accelerated step-path of two independent
overlapping-generation Moran demes of `M` gene copies each. -/
def independentDemesMoran_halfLineJ1_pathLaw (M : ℕ) (i₁ i₂ : Fin (M + 1)) :
    @ProbabilityMeasure (HalfLineCadlag (ℝ × ℝ)) (@borel _ (averagedHalfLineTopology (ℝ × ℝ))) :=
  ⟨(((moranChain M 1 one_pos).pathLaw i₁).prod ((moranChain M 1 one_pos).pathLaw i₂)).map
      (pairMoranGridPath M),
    (Measure.isProbabilityMeasure_map_iff (measurable_pairMoranGridPath M).aemeasurable).mpr
      inferInstance⟩

/-- Product of two continuous scalar diffusion laws embedded into half-line `J1` space
`D([0, ∞), ℝ × ℝ)`. -/
def productContinuousLaw_halfLineJ1 (P₁ P₂ : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    @ProbabilityMeasure (HalfLineCadlag (ℝ × ℝ)) (@borel _ (averagedHalfLineTopology (ℝ × ℝ))) :=
  (P₁.prod P₂).map (fun w => HalfLineCadlag.ofContinuous (prodContPath w))

theorem moranChain_interpolated_tendsto_proba (i : ∀ M : ℕ, Fin (M + 1)) {x : ℝ}
    (hx : Tendsto (fun M : ℕ => ((i M : ℕ) : ℝ) / M) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    Tendsto (fun M : ℕ =>
        chainPathLaw (moranChain M 1 one_pos) (fun j => ((j : ℕ) : ℝ) / M)
          ((M : ℝ) ^ 2 / 2) (i M)) atTop (𝓝 P) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  exact (moranChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP F).congr fun M =>
    (integral_chainPathLaw _ _ _ _ F.continuous).symm

/-- Source: berestycki2009, Theorem 2.6, Eq. (32), p. 49.
Main theorem: for two independent
isolated demes each evolving under the one-copy partial-replacement / neutral Moran kernel on `M`
gene copies, the accelerated joint allele-frequency step paths (clock `M^2 / 2` events per unit
time) converge weakly in the half-line Skorokhod `J1` topology on `D([0, ∞), ℝ × ℝ)` to the
product of two independent neutral Wright–Fisher diffusions. -/
theorem independent_demes_moran_halfLineJ1_tendsto
    (i₁ i₂ : ∀ M : ℕ, Fin (M + 1)) {x₁ x₂ : ℝ}
    (hx₁ : Tendsto (fun M : ℕ => ((i₁ M : ℕ) : ℝ) / M) atTop (𝓝 x₁))
    (hx₂ : Tendsto (fun M : ℕ => ((i₂ M : ℕ) : ℝ) / M) atTop (𝓝 x₂))
    {P₁ P₂ : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hP₁ : IsWrightFisherDiffusionLaw x₁ P₁) (hP₂ : IsWrightFisherDiffusionLaw x₂ P₂) :
    Tendsto (fun M => independentDemesMoran_halfLineJ1_pathLaw M (i₁ M) (i₂ M)) atTop
      (𝓝 (productContinuousLaw_halfLineJ1 P₁ P₂)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hbound ⟨L, hL⟩
  let F' : HalfLineCadlag (ℝ × ℝ) →ᵇ ℝ := ⟨⟨F, hL.continuous⟩, hbound⟩
  have hcont : Continuous (HalfLineCadlag.ofContinuous (E := ℝ × ℝ)) := by
    change @Continuous _ _ _
      (averagedHalfLineMetric (ℝ × ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    rw [averagedHalfLineMetric_topology]
    exact continuous_halfLineOfContinuous_prod
  have hcompCont : Continuous (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
      HalfLineCadlag.ofContinuous (prodContPath w)) := hcont.comp continuous_prodContPath
  let G : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) →ᵇ ℝ :=
    ⟨⟨fun w => F (HalfLineCadlag.ofContinuous (prodContPath w)), hL.continuous.comp hcompCont⟩,
      ⟨hbound.choose, fun p q => hbound.choose_spec _ _⟩⟩
  let Ω (M : ℕ) := (ℕ → Fin (M + 1)) × (ℕ → Fin (M + 1))
  let μ (M : ℕ) : Measure (Ω M) :=
    ((moranChain M 1 one_pos).pathLaw (i₁ M)).prod ((moranChain M 1 one_pos).pathLaw (i₂ M))
  let a₁ (M : ℕ) (ω : Ω M) (k : ℕ) : ℝ := ((ω.1 k : ℕ) : ℝ) / M
  let a₂ (M : ℕ) (ω : Ω M) (k : ℕ) : ℝ := ((ω.2 k : ℕ) : ℝ) / M
  let X (M : ℕ) (ω : Ω M) := pairMoranGridPath M ω
  let Y (M : ℕ) (ω : Ω M) := HalfLineCadlag.ofContinuous (prodContPath
    (rescaledPath ((M : ℝ) ^ 2 / 2) (a₁ M ω), rescaledPath ((M : ℝ) ^ 2 / 2) (a₂ M ω)))
  have hX (M : ℕ) : Measurable (X M) := measurable_pairMoranGridPath M
  have hY (M : ℕ) : Measurable (Y M) := by
    have hm := measurable_rescaledPath (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M) ((M : ℝ) ^ 2 / 2)
    exact hcompCont.measurable.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  let : ∀ M, IsProbabilityMeasure (μ M) := fun _ => inferInstance
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ M in atTop, ∀ᵐ ω ∂μ M, dist (X M ω) (Y M ω) ≤ ε := by
    obtain ⟨H, _, δ, hδ, hbridge⟩ := exists_horizon_for_averagedHalfLineMetric (E := ℝ × ℝ) hε
    have htail := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hδ
    filter_upwards [eventually_ge_atTop 1, htail] with M hM hn
    have h1 := (Measure.quasiMeasurePreserving_fst
        (μ := (moranChain M 1 one_pos).pathLaw (i₁ M))
        (ν := (moranChain M 1 one_pos).pathLaw (i₂ M))).ae
      ((moranChain M 1 one_pos).ae_pathLaw_step_ne_zero (i₁ M))
    have h2 := (Measure.quasiMeasurePreserving_snd
        (μ := (moranChain M 1 one_pos).pathLaw (i₁ M))
        (ν := (moranChain M 1 one_pos).pathLaw (i₂ M))).ae
      ((moranChain M 1 one_pos).ae_pathLaw_step_ne_zero (i₂ M))
    filter_upwards [h1, h2] with ω hω₁ hω₂
    apply (hbridge (X M ω) (Y M ω) ?_).le
    have heq : positiveMoranStep M = 1 / ((M : ℝ) ^ 2 / 2) := by
      simp [positiveMoranStep, show 0 < M by omega]
    intro t ht
    have hpos : 0 < (M : ℝ) ^ 2 / 2 := by
      have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      positivity
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · change dist (a₁ M ω ⌊(t : ℝ) / positiveMoranStep M⌋₊)
        (rescaledPath ((M : ℝ) ^ 2 / 2) (a₁ M ω) t) ≤ δ
      rw [heq]
      exact (dist_grid_rescaled_value_le_on_horizon hpos H (a₁ M ω)
        (fun k _ => moranChain_abs_freq_change_le_of_ne_zero hM (hω₁ k)) t ht).trans hn.le
    · change dist (a₂ M ω ⌊(t : ℝ) / positiveMoranStep M⌋₊)
        (rescaledPath ((M : ℝ) ^ 2 / 2) (a₂ M ω) t) ≤ δ
      rw [heq]
      exact (dist_grid_rescaled_value_le_on_horizon hpos H (a₂ M ω)
        (fun k _ => moranChain_abs_freq_change_le_of_ne_zero hM (hω₂ k)) t ht).trans hn.le
  have hD := tendsto_integral_coupled_of_uniform_close μ X Y hX hY hclose F' hL
  have hLim₁ := moranChain_interpolated_tendsto_proba i₁ hx₁ hP₁
  have hLim₂ := moranChain_interpolated_tendsto_proba i₂ hx₂ hP₂
  have hProd := (ProbabilityMeasure.continuous_prod.tendsto (P₁, P₂)).comp
    (hLim₁.prodMk_nhds hLim₂)
  have hG : Tendsto (fun M => ∫ ω, F (Y M ω) ∂μ M) atTop (𝓝 (∫ w, G w ∂(P₁.prod P₂))) := by
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hProd) G
    refine hweak.congr fun M => ?_
    let gM (ω : ℕ → Fin (M + 1)) :=
      rescaledPath ((M : ℝ) ^ 2 / 2) (fun k => ((ω k : ℕ) : ℝ) / M)
    have hgM : Measurable gM :=
      measurable_rescaledPath (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M) ((M : ℝ) ^ 2 / 2)
    change ∫ w, G w ∂(((moranChain M 1 one_pos).pathLaw (i₁ M)).map gM).prod
      (((moranChain M 1 one_pos).pathLaw (i₂ M)).map gM) = ∫ ω, F (Y M ω) ∂μ M
    rw [Measure.map_prod_map _ _ hgM hgM,
      integral_map (hgM.prodMap hgM).aemeasurable G.continuous.aestronglyMeasurable]
    rfl
  have hR (M : ℕ) :
      (∫ u, F u ∂independentDemesMoran_halfLineJ1_pathLaw M (i₁ M) (i₂ M)) =
        ∫ ω, F (X M ω) ∂μ M :=
    integral_map (hX M).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  have hLmt :
      (∫ u, F u ∂productContinuousLaw_halfLineJ1 P₁ P₂) = ∫ w, G w ∂(P₁.prod P₂) :=
    integral_map hcompCont.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
  simp_rw [hR, hLmt]
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f (M : ℕ) := ∫ ω, F (X M ω) ∂μ M
  let g (M : ℕ) := ∫ ω, F (Y M ω) ∂μ M
  let l := ∫ w, G w ∂(P₁.prod P₂)
  have hd : Tendsto (fun M => dist (f M) (g M)) atTop (𝓝 0) := hD
  have hg : Tendsto (fun M => dist (g M) l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hG
  exact squeeze_zero (fun _ => dist_nonneg) (fun M => dist_triangle (f M) (g M) l)
    (by simpa only [zero_add] using hd.add hg)

open Rhone.Probability.StructuredMoranSkorokhodLimit in
open Rhone.MarkovChain.External.RandomTrees.Skorokhod in
open Rhone.Probability.StructuredMoranGrid (Grid) in
open Rhone.Probability.StructuredMoranCompactFDD (Cube gridCube) in
open Rhone.Probability.StructuredMoranProductProcess (Path) in
/-- Source: berestycki2009, Theorem 2.6, Eq. (32), p. 49.
Continuous-time form: two independent demes
(`S = Fin 2`, migration matrix `q = 0`, Poisson replacement rate `M^2 / 2` per deme) converge
weakly in the compact Skorokhod `J1` space `D([0, T], [0, 1]^2)`. -/
theorem independent_demes_continuous_moran_skorokhod_limit {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube (Fin 2)))] [BorelSpace (D T (Cube (Fin 2)))]
    (x : Cube (Fin 2)) :
    ∃ (P : ProbabilityMeasure (Path (Fin 2))) (Y : ℝ≥0 → Path (Fin 2) → Cube (Fin 2))
      (hC : ∀ p, Continuous (fun t => Y t p)),
      (∀ t, Measurable (Y t)) ∧
      realizes (fun _ _ : Fin 2 => (0 : ℝ)) (fun _ _ => le_rfl) x P Y ∧
      ∀ (census : ℕ → ℕ) (hN : ∀ n, 0 < census n) (_hbig : Tendsto census atTop atTop)
        (k : ∀ n, Grid (Fin 2) (census n))
        (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n)).map
            (gridTrajectory (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) hT))
          atTop (𝓝 (P.map (continuousTrajectory (T := T) Y hC))) :=
  exists_moran_skorokhod_limit hT (fun _ _ : Fin 2 => (0 : ℝ)) (fun _ _ => le_rfl) x

/-- On the literal discrete `M / 2`-step clock, the rescaled
generator of `moranChain M 1 one_pos` on `f(x) = x^2` equals `x (1 - x) / M`, which converges to
`0` rather than the Wright–Fisher diffusion generator `x (1 - x)` (`1 / 4` at `x = 1 / 2`). -/
theorem moran_literal_halfN_clock_sq_eq {M : ℕ} (hM : 1 ≤ M) (i : Fin (M + 1)) :
    ((M : ℝ) / 2) * ((moranChain M 1 one_pos).expect
        (fun j => (((j : ℕ) : ℝ) / M) ^ 2) i - (((i : ℕ) : ℝ) / M) ^ 2) =
      (((i : ℕ) : ℝ) / M) * (1 - ((i : ℕ) : ℝ) / M) / M := by
  have hMn : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hexp := moran_expect (N := M) (r := 1) (fun j : ℕ => ((j : ℝ) / M) ^ 2) i
  change ((M : ℝ) / 2) * ((moran M 1).expect
      (fun j : Fin (M + 1) => (((j : ℕ) : ℝ) / M) ^ 2) i - (((i : ℕ) : ℝ) / M) ^ 2) = _
  rw [hexp, moranUp_one, moranDown_one]
  have hup : ((((i : ℕ) + 1 : ℕ) : ℝ) / M) ^ 2 - (((i : ℕ) : ℝ) / M) ^ 2 =
      (2 * ((i : ℕ) : ℝ) + 1) / (M : ℝ) ^ 2 := by
    push_cast
    field_simp
    ring
  have hdown : ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 *
      (((((i : ℕ) - 1 : ℕ) : ℝ) / M) ^ 2 - (((i : ℕ) : ℝ) / M) ^ 2) =
      ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 *
        ((-2 * ((i : ℕ) : ℝ) + 1) / (M : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0]; simp
    · congr 1
      rw [Nat.cast_sub (show 1 ≤ (i : ℕ) from hpos)]
      push_cast
      field_simp
      ring
  rw [add_assoc, add_sub_cancel_left, hup]
  have hcomb : ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 *
      ((2 * ((i : ℕ) : ℝ) + 1) / (M : ℝ) ^ 2) +
      ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 2 *
      (((((i : ℕ) - 1 : ℕ) : ℝ) / M) ^ 2 - (((i : ℕ) : ℝ) / M) ^ 2) =
      2 * ((i : ℕ) : ℝ) * ((M : ℝ) - (i : ℕ)) / (M : ℝ) ^ 4 := by
    rw [hdown]
    ring
  rw [hcomb]
  field_simp

theorem moran_literal_halfN_clock_sq_tendsto_zero (i : ∀ M : ℕ, Fin (M + 1)) :
    Tendsto (fun M : ℕ => ((M : ℝ) / 2) * ((moranChain M 1 one_pos).expect
        (fun j => (((j : ℕ) : ℝ) / M) ^ 2) (i M) - (((i M : ℕ) : ℝ) / M) ^ 2))
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun M : ℕ => (1 / 4 : ℝ) / M) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [moran_literal_halfN_clock_sq_eq hM]
    have hx := freq_mem_Icc (show 0 < M by omega) (i M)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    exact div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hM0
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [moran_literal_halfN_clock_sq_eq hM]
    have hx := freq_mem_Icc (show 0 < M by omega) (i M)
    have hq : (((i M : ℕ) : ℝ) / M) * (1 - ((i M : ℕ) : ℝ) / M) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((((i M : ℕ) : ℝ) / M) - 1 / 2)]
    exact div_le_div_of_nonneg_right hq (Nat.cast_nonneg M)

end Rhone.Diffusion.IndependentDemesOverlapSkorokhod
