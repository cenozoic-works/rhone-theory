module
public import Rhone.MarkovChain.WrightFisher.EndpointFisher
public import Rhone.MarkovChain.DriftHeterozygosity
/-! # Neutral Wright-Fisher endpoint scores and exact information -/

@[expose] public section
namespace Rhone.MarkovChain
open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open scoped BigOperators

theorem wfPathSelectionScore_zero_eq_endpoint
    (N n : ℕ) (i : Fin (N + 1)) (ω : Fin n → Fin (N + 1)) :
    wfPathSelectionScore N 0 n i ω =
      ((FinChain.finitePathEndpoint i ω : Fin (N + 1)) : ℝ) - (i : ℝ) := by
  have hfreq (j : Fin (N + 1)) :
      N * wfSelectedFrequency 0 ((j : ℝ) / N) = (j : ℝ) := by
    simp only [wfSelectedFrequency, wfSelectionNormalizer, Real.exp_zero, one_mul,
      sub_add_cancel, div_one]
    by_cases hN : N = 0
    · have hj : (j : ℕ) = 0 := by omega
      simp [hN, hj]
    · field_simp [Nat.cast_ne_zero.mpr hN]
  induction n generalizing i with
  | zero => simp [wfPathSelectionScore, FinChain.finitePathEndpoint]
  | succ n ih =>
    rw [wfPathSelectionScore, hfreq, ih]
    have he : FinChain.finitePathEndpoint i ω =
        FinChain.finitePathEndpoint (ω 0) (fun k => ω k.succ) := by
      unfold FinChain.finitePathEndpoint
      change (Fin.cons i ω : Fin (n + 2) → Fin (N + 1)) (Fin.last n).succ = _
      rw [Fin.cons_succ]
      exact (congrFun (Fin.cons_self_tail ω) (Fin.last n)).symm
    rw [he]
    ring

theorem hasDerivAt_wfEndpointMass_zero
    (N n : ℕ) (i : Fin (N + 1)) (j : Fin (N + 1)) :
    HasDerivAt (fun s => (FinChain.endpointLaw (wfSelectedChain N s) n i).mass j)
      ((FinChain.endpointLaw (wfSelectedChain N 0) n i).mass j * ((j : ℝ) - (i : ℝ))) 0 := by
  have hpath (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun s => (wfSelectedChain N s).finitePathMass n i ω)
        ((wfSelectedChain N 0).finitePathMass n i ω *
          (((FinChain.finitePathEndpoint i ω : Fin (N + 1)) : ℝ) - (i : ℝ))) 0 := by
    convert ((hasDerivAt_wfPathLogRatio N 0 n i ω).exp.const_mul
      ((wfChain N).finitePathMass n i ω)) using 1
    · funext s
      exact wf_finitePathMass_tilt N s n i ω
    · rw [wfPathSelectionScore_zero_eq_endpoint, wf_finitePathMass_tilt N 0 n i ω]
      ring
  classical
  change HasDerivAt (fun s => ∑ ω : Fin n → Fin (N + 1),
    if FinChain.finitePathEndpoint i ω = j then
      (wfSelectedChain N s).finitePathMass n i ω else 0) _ 0
  have hterm (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun s => if FinChain.finitePathEndpoint i ω = j then
        (wfSelectedChain N s).finitePathMass n i ω else 0)
        (if FinChain.finitePathEndpoint i ω = j then
          (wfSelectedChain N 0).finitePathMass n i ω *
            (((FinChain.finitePathEndpoint i ω : Fin (N + 1)) : ℝ) - (i : ℝ)) else 0) 0 := by
    by_cases h : FinChain.finitePathEndpoint i ω = j
    · simpa only [h, ite_true] using hpath ω
    · simp only [h, ite_false]
      exact hasDerivAt_const (0 : ℝ) 0
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ω _ => hterm ω
  convert hsum using 1
  change (∑ ω : Fin n → Fin (N + 1), if FinChain.finitePathEndpoint i ω = j then
    (wfSelectedChain N 0).finitePathMass n i ω else 0) * ((j : ℝ) - (i : ℝ)) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : FinChain.finitePathEndpoint i ω = j
  · simp only [h, ite_true]
  · simp [h]

theorem wf_endpointFisherInformation_zero_eq_path
    (N n : ℕ) (i : Fin (N + 1)) :
    FinChain.endpointFisherInformation (wfSelectedChain N) 0 n i =
      FinChain.pathFisherInformation (wfSelectedChain N) 0 n i := by
  have hpath (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun s => (wfSelectedChain N s).finitePathMass n i ω)
        ((wfSelectedChain N 0).finitePathMass n i ω *
          (((FinChain.finitePathEndpoint i ω : Fin (N + 1)) : ℝ) - (i : ℝ))) 0 := by
    convert ((hasDerivAt_wfPathLogRatio N 0 n i ω).exp.const_mul
      ((wfChain N).finitePathMass n i ω)) using 1
    · funext s
      exact wf_finitePathMass_tilt N s n i ω
    · rw [wfPathSelectionScore_zero_eq_endpoint, wf_finitePathMass_tilt N 0 n i ω]
      ring
  classical
  have hquot (p z : ℝ) : (p * z) ^ 2 / p = p * z ^ 2 := by
    by_cases hp : p = 0
    · simp [hp]
    · field_simp [hp]
  have hendpoint : FinChain.endpointFisherInformation (wfSelectedChain N) 0 n i =
      ∑ j : Fin (N + 1), (FinChain.endpointLaw (wfSelectedChain N 0) n i).mass j *
        ((j : ℝ) - (i : ℝ)) ^ 2 := by
    unfold FinChain.endpointFisherInformation fisherScore
    exact Finset.sum_congr rfl fun j _ => by
      rw [(hasDerivAt_wfEndpointMass_zero N n i j).deriv, hquot]
  have hfull : FinChain.pathFisherInformation (wfSelectedChain N) 0 n i =
      ∑ ω : Fin n → Fin (N + 1), (wfSelectedChain N 0).finitePathMass n i ω *
        ((((FinChain.finitePathEndpoint i ω : Fin (N + 1)) : ℝ)) - (i : ℝ)) ^ 2 := by
    unfold FinChain.pathFisherInformation fisherScore
    exact Finset.sum_congr rfl fun ω _ => by rw [(hpath ω).deriv, hquot]
  rw [hendpoint, hfull]
  change (∑ j : Fin (N + 1),
    (∑ ω : Fin n → Fin (N + 1), if FinChain.finitePathEndpoint i ω = j then
      (wfSelectedChain N 0).finitePathMass n i ω else 0) *
        ((j : ℝ) - (i : ℝ)) ^ 2) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [ite_mul, zero_mul]
  simp

theorem wf_pathFisherInformation_zero_closedForm
    (N n : ℕ) (i : Fin (N + 1)) :
    FinChain.pathFisherInformation (wfSelectedChain N) 0 n i =
      (i : ℝ) * ((N : ℝ) - (i : ℝ)) * (1 - (1 - 1 / (N : ℝ)) ^ n) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wf_pathFisherInformation, FinChain.expectN_const]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hC : wfSelectedChain N 0 = wfChain N := by
    unfold wfSelectedChain wfChain CountKernel.toFinChain
    congr 1
    funext x y
    exact wfSelectedRow_zero N x y
  let f : Fin (N + 1) → ℝ := fun j => N * ((j : ℝ) / N) * (1 - (j : ℝ) / N)
  have hf : f = (N / 2 : ℝ) • (fun j : Fin (N + 1) => het N j) := by
    funext j
    dsimp [f, het]
    ring
  have he (k : ℕ) : (wfChain N).expectN k f i =
      (N / 2 : ℝ) * (1 - 1 / (N : ℝ)) ^ k * het N i := by
    rw [hf, FinChain.expectN_smul]
    change (N / 2 : ℝ) * ((wf N).toFinChain (wf_isStochastic N)).expectN k
      (fun j => het N j) i = _
    rw [CountKernel.toFinChain_expectN, wf_expectIter_het]
    ring
  rw [wf_pathFisherInformation]
  simp only [wfSelectedFrequency, wfSelectionNormalizer, Real.exp_zero, one_mul,
    sub_add_cancel, div_one]
  rw [hC]
  change (∑ k ∈ Finset.range n, (wfChain N).expectN k f i) = _
  simp_rw [he]
  have hfactor : (∑ k ∈ Finset.range n,
      (N / 2 : ℝ) * (1 - 1 / (N : ℝ)) ^ k * het N i) =
      ((N / 2 : ℝ) * het N i) * ∑ k ∈ Finset.range n, (1 - 1 / (N : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfactor]
  have hg := geom_sum_mul_neg (1 - 1 / (N : ℝ)) n
  have hsub : 1 - (1 - 1 / (N : ℝ)) = 1 / (N : ℝ) := by ring
  rw [hsub, mul_one_div] at hg
  have hs := (div_eq_iff hNr).1 hg
  rw [hs]
  unfold het
  field_simp [hNr]

theorem wf_pathFisherInformation_zero_monotone
    (N : ℕ) (i : Fin (N + 1)) :
    Monotone (fun n : ℕ => FinChain.pathFisherInformation (wfSelectedChain N) 0 n i) := by
  have hcap : 0 ≤ (i : ℝ) * ((N : ℝ) - (i : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast Fin.is_le i))
  have ha0 : 0 ≤ 1 - 1 / (N : ℝ) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
      exact sub_nonneg.2 (by simpa only [one_div] using inv_le_one_of_one_le₀ hN1)
  have ha1 : 1 - 1 / (N : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  intro n m hnm
  dsimp only
  rw [wf_pathFisherInformation_zero_closedForm, wf_pathFisherInformation_zero_closedForm]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_of_le_one ha0 ha1 hnm) 1) hcap

theorem wf_pathFisherInformation_zero_le
    (N n : ℕ) (i : Fin (N + 1)) :
    FinChain.pathFisherInformation (wfSelectedChain N) 0 n i ≤
      (i : ℝ) * ((N : ℝ) - (i : ℝ)) := by
  have hcap : 0 ≤ (i : ℝ) * ((N : ℝ) - (i : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast Fin.is_le i))
  have ha0 : 0 ≤ 1 - 1 / (N : ℝ) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
      exact sub_nonneg.2 (by simpa only [one_div] using inv_le_one_of_one_le₀ hN1)
  rw [wf_pathFisherInformation_zero_closedForm]
  exact mul_le_of_le_one_right hcap (sub_le_self _ (pow_nonneg ha0 n))

theorem tendsto_wf_pathFisherInformation_zero
    (N : ℕ) (i : Fin (N + 1)) :
    Filter.Tendsto (fun n : ℕ => FinChain.pathFisherInformation (wfSelectedChain N) 0 n i)
      Filter.atTop (nhds ((i : ℝ) * ((N : ℝ) - (i : ℝ)))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wf_pathFisherInformation_zero_closedForm]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hN)
  have ha0 : 0 ≤ 1 - 1 / (N : ℝ) :=
    sub_nonneg.2 (by simpa only [one_div] using inv_le_one_of_one_le₀ hN1)
  have ha1 : 1 - 1 / (N : ℝ) < 1 := by
    linarith [one_div_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hlim := (hpow.const_sub (1 : ℝ)).const_mul ((i : ℝ) * ((N : ℝ) - (i : ℝ)))
  simpa only [wf_pathFisherInformation_zero_closedForm, sub_zero, mul_one] using hlim

end Rhone.MarkovChain
