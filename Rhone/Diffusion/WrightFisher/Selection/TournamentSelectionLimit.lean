/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineWFWeakLimit
public import Rhone.Diffusion.WrightFisher.Selection.MutationConvergence
public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing

/-!
# Half-line Skorokhod J1 limits for potential-parent tournament selected Wright–Fisher chains

Formalizes the jump-measure-zero Wright–Fisher specialization of Gonzalez Casanova–Spanò (2018,
Proposition 3.4, Eqs. 23–24) under the tournament potential-parent rule
(each child draws one uniform potential parent with probability `1 - s` or two with probability
`s` and inherits the favoured type):
- Identifies the tournament success probability `1 - ((1 - s)(1 - x) + s (1 - x)^2)` with
  `x + s x (1 - x)` and with `wfSMProb σ 0 0 M x` at `s = σ / M`.
- Records the exact reduction of diploid genic viability `(1, 1 + s, (1 + s)^2)` on `2N` gene
  copies to the haploid map `p (1 + s) / (1 + s p)`.
- Proves half-line Skorokhod `J1` weak convergence (`HalfLineCadlag ℝ`) for both haploid
  (`M = N`, `s_N = σ / N`, clock `N`) and diploid (`M = 2N`, `s_N = σ / (2N)`, clock `2N`)
  potential-parent tournament Wright–Fisher chains to the selected Wright–Fisher diffusion.
- Proves that unadjusted diploid scaling `s_N = σ / N` on `2N` copies sped by `2N` doubles the
  limiting selection drift to `2σ x (1 - x)`.


Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18 (jump measure zero).
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open Filter Finset MeasureTheory Topology Set MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable local instance wfTournMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedHalfLineMetric ℝ
noncomputable local instance wfTournTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance wfTournMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance wfTournBorel : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

/-- Potential-parent tournament probability of inheriting the favoured type:
each child draws one potential parent with probability `1 - s` or two with probability `s`, and
inherits the deleterious type iff every drawn potential parent is deleterious. -/
def tournamentSuccessProb (s x : ℝ) : ℝ :=
  1 - ((1 - s) * (1 - x) + s * (1 - x) ^ 2)

/-- Exact polynomial form of the potential-parent tournament success probability. -/
theorem tournamentSuccessProb_eq (s x : ℝ) :
    tournamentSuccessProb s x = x + s * x * (1 - x) := by
  unfold tournamentSuccessProb
  ring

/-- For `1 ≤ M` and `|σ| ≤ M`, the tournament map at `s = σ / M` coincides identically with
`wfSMProb σ 0 0 M x`, so `wfSMChain σ 0 0 M` is the exact potential-parent tournament chain. -/
theorem tournamentSuccessProb_eq_wfSMProb (σ : ℝ) (M : ℕ) (hM : 1 ≤ M) (hσ : |σ| ≤ (M : ℝ))
    (x : ℝ) :
    tournamentSuccessProb (σ / M) x = wfSMProb σ 0 0 M x := by
  rw [tournamentSuccessProb_eq]
  have hB : wfSMBound σ 0 0 ≤ (M : ℝ) := by
    simpa [wfSMBound] using hσ
  have hcond : 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ wfSMBound σ 0 0 ≤ (M : ℝ) ∧ 1 ≤ M :=
    ⟨le_rfl, le_rfl, hB, hM⟩
  unfold wfSMProb wfSMDrift
  rw [ite_eq_left hcond]
  ring

/-- Exact reduction of diploid genic viability `(1, 1 + s, (1 + s)^2)` under Hardy–Weinberg
random union of gametes to the haploid selection map `p (1 + s) / (1 + s p)`. -/
theorem diploidGenicSelection_eq_haploid (s p : ℝ) (h : 1 + s * p ≠ 0) :
    (p ^ 2 * (1 + s) ^ 2 + p * (1 - p) * (1 + s)) /
        (p ^ 2 * (1 + s) ^ 2 + 2 * p * (1 - p) * (1 + s) + (1 - p) ^ 2) =
      p * (1 + s) / (1 + s * p) := by
  have hden : p ^ 2 * (1 + s) ^ 2 + 2 * p * (1 - p) * (1 + s) + (1 - p) ^ 2 =
      (1 + s * p) ^ 2 := by ring
  have hnum : p ^ 2 * (1 + s) ^ 2 + p * (1 - p) * (1 + s) =
      p * (1 + s) * (1 + s * p) := by ring
  rw [hden, hnum, sq, mul_div_mul_right _ _ h]

/-- Fourth-moment maximal-jump bound for `wfSMChain σ 0 0 N` over `[0, T]` in generation steps. -/
theorem wfSMChain_zeroMut_eventually_small_maxJump (σ : ℝ) (i : ∀ N : ℕ, Fin (N + 1))
    {T ε η : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (wfSMChain σ 0 0 N).pathLaw (i N)
        {ω | ∃ k ≤ ⌊(N : ℝ) * T⌋₊,
          ε ≤ |((ω (k + 1) : ℕ) : ℝ) / N - ((ω k : ℕ) : ℝ) / N|} ≤ ENNReal.ofReal η := by
  classical
  let C4 : ℝ := 3 / 2 + 8 * wfSMBound σ 0 0 ^ 4
  have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
  have hε4 : 0 < ε ^ 4 := pow_pos hε 4
  have hvan : Tendsto (fun N : ℕ => ((T + 1) * (C4 / ε ^ 4)) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [eventually_ge_atTop 1, wfSMChain_fourthMoment_eventually σ le_rfl le_rfl,
    hvan.eventually (gt_mem_nhds hη)] with N hN h4 hsmall
  let A := wfSMChain σ 0 0 N
  let J : Fin (N + 1) → Fin (N + 1) → Prop :=
    fun s t => ε ≤ |((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N|
  have hker : ∀ s : Fin (N + 1), (A.kernel s).real {t | J s t} ≤ (C4 / ε ^ 4) / (N : ℝ) ^ 2 := by
    intro s
    let F : Finset (Fin (N + 1)) := Finset.univ.filter fun t => J s t
    have hset : ({t : Fin (N + 1) | J s t} : Set (Fin (N + 1))) = ⋃ t ∈ F, ({t} : Set _) := by
      ext t
      simp [F]
    have hreal : (A.kernel s).real {t | J s t} = ∑ t ∈ F, A.P s t := by
      rw [hset, measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.2 hab)
        (fun _ _ => MeasurableSet.of_discrete)]
      exact Finset.sum_congr rfl fun t _ => A.kernel_real_singleton s t
    rw [hreal]
    have hmarkov : ε ^ 4 * (∑ t ∈ F, A.P s t) ≤
        A.expect (fun t => (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4) s := by
      rw [Finset.mul_sum]
      unfold FinChain.expect
      calc ∑ t ∈ F, ε ^ 4 * A.P s t
          ≤ ∑ t ∈ F, A.P s t * (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hJ : ε ≤ |((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N| := (Finset.mem_filter.1 ht).2
            have hp4 : ε ^ 4 ≤ (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4 := by
              have h1 := pow_le_pow_left₀ hε.le hJ 4
              have h2 : |((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N| ^ 4 =
                  (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
              linarith
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hp4 (A.nonneg s t)
        _ ≤ ∑ t : Fin (N + 1), A.P s t * (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun t => ?_
            have h4nn : 0 ≤ (((t : ℕ) : ℝ) / N - ((s : ℕ) : ℝ) / N) ^ 4 := by positivity
            exact mul_nonneg (A.nonneg s t) h4nn
    have hstep := hmarkov.trans (h4 s)
    rw [div_div, mul_comm (ε ^ 4), ← div_div]
    exact (le_div_iff₀' hε4).2 hstep
  let m : ℕ := ⌊(N : ℝ) * T⌋₊ + 1
  have hsub : {ω : ℕ → Fin (N + 1) | ∃ k ≤ ⌊(N : ℝ) * T⌋₊, J (ω k) (ω (k + 1))} ⊆
      ⋃ k : Fin m, FinChain.transitionEvent J (k : ℕ) := by
    rintro ω ⟨k, hk, hJ⟩
    exact Set.mem_iUnion.2 ⟨⟨k, Nat.lt_succ_of_le hk⟩, hJ⟩
  have hreal_bound : (A.pathLaw (i N)).real
      {ω | ∃ k ≤ ⌊(N : ℝ) * T⌋₊, J (ω k) (ω (k + 1))} ≤ η := by
    have h1 := measureReal_mono hsub (measure_ne_top (A.pathLaw (i N)) _)
    have h2 := A.pathLaw_real_iUnion_transitionEvent_le (i N) J ((C4 / ε ^ 4) / (N : ℝ) ^ 2)
      hker (fun k : Fin m => (k : ℕ))
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hm_le : (m : ℝ) ≤ (N : ℝ) * (T + 1) := by
      dsimp [m]
      push_cast
      have hfl := Nat.floor_le (mul_nonneg hNr.le hT)
      nlinarith
    have hprod : (m : ℝ) * ((C4 / ε ^ 4) / (N : ℝ) ^ 2) ≤
        ((T + 1) * (C4 / ε ^ 4)) / (N : ℝ) := by
      have h0 : 0 ≤ (C4 / ε ^ 4) / (N : ℝ) ^ 2 := by positivity
      calc (m : ℝ) * ((C4 / ε ^ 4) / (N : ℝ) ^ 2)
          ≤ ((N : ℝ) * (T + 1)) * ((C4 / ε ^ 4) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hm_le h0
        _ = ((T + 1) * (C4 / ε ^ 4)) / (N : ℝ) := by field_simp
    have hcard : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
    rw [hcard] at h2
    exact (h1.trans h2).trans (hprod.trans hsmall.le)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (A.pathLaw (i N)) _)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- Haploid jump-measure-zero potential-parent tournament Wright–Fisher scaling limit in Borel
half-line Skorokhod `J1` topology (`M = N` copies, `s_N = σ / N`, clock `N`).

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18 (jump measure zero). -/
theorem wfTournament_haploid_halfLineJ1_converges (σ : ℝ)
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x)) :
    ∃ P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P ∧
      Tendsto (fun N => countChain_halfLineJ1_pathLaw N (wfSMChain σ 0 0 N) (i N)) atTop
        (𝓝 (continuousLaw_halfLineJ1 P)) := by
  have hy01 : ∀ N : ℕ, ((i N : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact freq_mem_Icc hN (i N)
  have hx01 : x ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall hy01)
  obtain ⟨μ, hμ⟩ := wrightFisherSelectionMutationDiffusionLaw_exists σ le_rfl le_rfl hx01
  let P : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨μ, hμ.isProbabilityMeasure⟩
  refine ⟨P, hμ, ?_⟩
  exact countChain_halfLineJ1_of_interpolated (fun N => wfSMChain σ 0 0 N) i
    (fun hT hε hη => wfSMChain_zeroMut_eventually_small_maxJump σ i hT hε hη)
    (wfSMChain_pathLaw_tendsto_wrightFisherDiffusion σ le_rfl le_rfl i hx hμ)

/-- Diploid (`N` individuals, `M = 2N` gene copies, `s_N = σ / (2N)`, clock `2N`) jump-measure-zero
potential-parent tournament Wright–Fisher scaling limit in Borel half-line Skorokhod `J1` topology.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18 (jump measure zero). -/
theorem wfTournament_diploid_halfLineJ1_converges (σ : ℝ)
    (c : ∀ m : ℕ, Fin (2 * m + 1)) {x : ℝ}
    (hx : Tendsto (fun m : ℕ => ((c m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) atTop (𝓝 x)) :
    ∃ P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P ∧
      Tendsto (fun m => countChain_halfLineJ1_pathLaw (2 * m) (wfSMChain σ 0 0 (2 * m)) (c m))
        atTop (𝓝 (continuousLaw_halfLineJ1 P)) := by
  let i : ∀ N : ℕ, Fin (N + 1) := fun N =>
    ⟨((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ), by
      have := (c (N / 2)).isLt
      omega⟩
  have hxi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have h1 : Tendsto (fun N : ℕ => ((c (N / 2) : ℕ) : ℝ) / ((2 * (N / 2) : ℕ) : ℝ)) atTop
        (𝓝 x) := hx.comp (Nat.tendsto_div_const_atTop (by norm_num))
    have h2 : Tendsto (fun N : ℕ => ((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hlow : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : (N : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
        rw [show (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hNr.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : ((2 * (N / 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega)
        exact (div_le_one hNr).2 this
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (0 : ℝ) < ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    change _ = (((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ) : ℝ) / (N : ℝ)
    field_simp
  obtain ⟨P, hP, hconv⟩ := wfTournament_haploid_halfLineJ1_converges σ i hxi
  refine ⟨P, hP, ?_⟩
  have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id
  refine (hconv.comp hmul).congr fun m => ?_
  have hcast : ∀ a b : ℕ, a = b →
      ((c a : Fin (2 * a + 1)) : ℕ) = ((c b : Fin (2 * b + 1)) : ℕ) := by
    rintro a b rfl
    rfl
  have hi : i (2 * m) = c m :=
    Fin.ext (hcast _ _ (Nat.mul_div_cancel_left m (by norm_num)))
  simp only [Function.comp]
  rw [hi]

/-- Under diploid individual-count scaling `s_N = σ / N` on `M = 2N` gene copies, the tournament
probability coincides with `wfSMProb (2 * σ) 0 0 (2 * N) x`, doubling the limiting selection
parameter on the `2N`-generation clock. -/
theorem wfTournament_diploid_unadjusted_prob_eq (σ : ℝ) (N : ℕ) (hN : 1 ≤ N) (hσ : |σ| ≤ (N : ℝ))
    (x : ℝ) :
    tournamentSuccessProb (σ / N) x = wfSMProb (2 * σ) 0 0 (2 * N) x := by
  have hM : 1 ≤ 2 * N := by omega
  have h2σ : |2 * σ| ≤ ((2 * N : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    linarith
  have hfrac : (2 * σ) / ((2 * N : ℕ) : ℝ) = σ / (N : ℝ) := by
    push_cast
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  rw [← hfrac]
  exact tournamentSuccessProb_eq_wfSMProb (2 * σ) (2 * N) hM h2σ x

end Rhone.Diffusion
