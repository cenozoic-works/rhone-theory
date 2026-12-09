module
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.Probability.FiniteDivergence.Redraw
public import Mathlib.Data.Nat.Choose.Vandermonde
/-! # Selection information in a sample of Wright-Fisher offspring -/

@[expose] public section
namespace Rhone.Statistics.WrightFisherSampleInformation
open Rhone.MarkovChain Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open scoped BigOperators

noncomputable def hypergeometricObservation (N m : ℕ) (hm : m ≤ N)
    (j : Fin (N + 1)) : FiniteLaw (Fin (m + 1)) where
  mass k := ((j.val.choose k.val : ℝ) * ((N - j.val).choose (m - k.val) : ℝ)) /
    (N.choose m : ℝ)
  nonneg k := by positivity
  total := by
    rw [← Finset.sum_div]
    have hv := Nat.add_choose_eq j.val (N - j.val) m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.add_sub_of_le (Fin.is_le j)] at hv
    have hsum : (∑ k : Fin (m + 1),
        (j.val.choose k.val : ℝ) * ((N - j.val).choose (m - k.val) : ℝ)) =
        (N.choose m : ℝ) := by
      calc
        _ = ∑ k ∈ Finset.range (m + 1),
            (j.val.choose k : ℝ) * ((N - j.val).choose (m - k) : ℝ) := by
          simpa only using Fin.sum_univ_eq_sum_range
            (fun k : ℕ => (j.val.choose k : ℝ) * ((N - j.val).choose (m - k) : ℝ)) (m + 1)
        _ = _ := by exact_mod_cast hv.symm
    rw [hsum, div_self]
    exact_mod_cast (Nat.choose_pos hm).ne'

noncomputable def sampledWrightFisherLaw (N m : ℕ) (hm : m ≤ N)
    (s : ℝ) (i : Fin (N + 1)) : FiniteLaw (Fin (m + 1)) :=
  mixture
    { mass := wfSelectedRow N s i
      nonneg := wfSelectedRow_nonneg N s i
      total := sum_wfSelectedRow N s i }
    (hypergeometricObservation N m hm)

noncomputable def sampledWrightFisherInformation (N m : ℕ) (hm : m ≤ N)
    (s : ℝ) (i : Fin (N + 1)) : ℝ :=
  fisherScore (fun t k => (sampledWrightFisherLaw N m hm t i).mass k) s

theorem hypergeometric_binomial_comp
    (N m : ℕ) (hm : m ≤ N) (p : ℝ) (k : Fin (m + 1)) :
    (∑ j : Fin (N + 1), binomRow N p j * (hypergeometricObservation N m hm j).mass k) =
      binomRow m p k := by
  classical
  have hk : k.val ≤ m := Fin.is_le k
  have hkN : k.val ≤ N := hk.trans hm
  have hden : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_ne_zero hm)
  have hdisjoint (L a b : ℕ) :
      L.choose a * (L - a).choose b = L.choose b * (L - b).choose a := by
    calc
      _ = L.choose (a + b) * (a + b).choose a := by
        simpa only [Nat.add_sub_cancel_left] using
          (Nat.choose_mul (n := L) (k := a + b) (s := a) (Nat.le_add_right a b)).symm
      _ = L.choose (a + b) * (a + b).choose b := by rw [Nat.choose_symm_add]
      _ = _ := by
        simpa only [Nat.add_sub_cancel_right] using
          (Nat.choose_mul (n := L) (k := a + b) (s := b) (Nat.le_add_left b a))
  have hcoeff (j : ℕ) (hkj : k.val ≤ j) :
      N.choose j * j.choose k.val * (N - j).choose (m - k.val) =
        N.choose m * m.choose k.val * (N - m).choose (j - k.val) := by
    rw [Nat.choose_mul hkj, mul_assoc]
    have he := hdisjoint (N - k.val) (j - k.val) (m - k.val)
    rw [tsub_tsub_tsub_cancel_right hkj, tsub_tsub_tsub_cancel_right hk] at he
    rw [he, ← mul_assoc, ← Nat.choose_mul hk]
  let f : ℕ → ℝ := fun j => binomRow N p j *
    (((j.choose k.val : ℝ) * ((N - j).choose (m - k.val) : ℝ)) / (N.choose m : ℝ))
  change (∑ j : Fin (N + 1), f j.val) = binomRow m p k
  rw [Fin.sum_univ_eq_sum_range f (N + 1)]
  have hsplit : N + 1 = k.val + (N - k.val + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hlo : (∑ j ∈ Finset.range k.val, f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hzero := Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)
    simp [f, hzero]
  rw [hlo, zero_add]
  have htrim : (∑ u ∈ Finset.range (N - k.val + 1), f (k.val + u)) =
      ∑ u ∈ Finset.range (N - m + 1), f (k.val + u) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro u hu hnot
    have hu' : u ≤ N - k.val := by simpa using Finset.mem_range.1 hu
    have hnot' : N - m < u := by simpa using hnot
    have hbad : N - (k.val + u) < m - k.val := by omega
    simp [f, Nat.choose_eq_zero_of_lt hbad]
  rw [htrim]
  have hterm (u : ℕ) (hu : u ≤ N - m) :
      f (k.val + u) = binomRow m p k.val * binomRow (N - m) p u := by
    have hc : (N.choose (k.val + u) : ℝ) * ((k.val + u).choose k.val : ℝ) *
        ((N - (k.val + u)).choose (m - k.val) : ℝ) =
        (N.choose m : ℝ) * (m.choose k.val : ℝ) * ((N - m).choose u : ℝ) := by
      have hcNat := hcoeff (k.val + u) (Nat.le_add_right k.val u)
      simp only [Nat.add_sub_cancel_left] at hcNat
      exact_mod_cast hcNat
    have hexp : N - (k.val + u) = (m - k.val) + (N - m - u) := by omega
    have hpowers : p ^ (k.val + u) * (1 - p) ^ (N - (k.val + u)) =
        p ^ k.val * (1 - p) ^ (m - k.val) * p ^ u * (1 - p) ^ (N - m - u) := by
      rw [hexp, pow_add, pow_add]
      ring
    calc
      f (k.val + u) =
          ((N.choose (k.val + u) : ℝ) * ((k.val + u).choose k.val : ℝ) *
            ((N - (k.val + u)).choose (m - k.val) : ℝ)) / (N.choose m : ℝ) *
            (p ^ (k.val + u) * (1 - p) ^ (N - (k.val + u))) := by
        dsimp [f, binomRow]
        ring
      _ = _ := by
        rw [hc, hpowers]
        dsimp [binomRow]
        field_simp [hden]
  rw [Finset.sum_congr rfl (fun u hu => hterm u (by simpa using Finset.mem_range.1 hu)),
    ← Finset.mul_sum]
  rw [sum_binomRow, mul_one]

theorem sampledWrightFisherLaw_mass
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) (k : Fin (m + 1)) :
    (sampledWrightFisherLaw N m hm s i).mass k =
      binomRow m (wfSelectedFrequency s ((i : ℝ) / N)) k := by
  change (∑ j : Fin (N + 1), wfSelectedRow N s i j *
    (hypergeometricObservation N m hm j).mass k) = _
  exact hypergeometric_binomial_comp N m hm (wfSelectedFrequency s ((i : ℝ) / N)) k

theorem hasDerivAt_sampledWrightFisherMass
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) (k : Fin (m + 1)) :
    HasDerivAt (fun t => (sampledWrightFisherLaw N m hm t i).mass k)
      ((sampledWrightFisherLaw N m hm s i).mass k *
        ((k : ℝ) - m * wfSelectedFrequency s ((i : ℝ) / N))) s := by
  simp_rw [sampledWrightFisherLaw_mass]
  have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < N)).2
        (by exact_mod_cast Fin.is_le i)
  have hz : HasDerivAt (fun t => wfSelectionNormalizer t ((i : ℝ) / N))
      (Real.exp s * ((i : ℝ) / N)) s := by
    simpa only [wfSelectionNormalizer] using
      ((Real.hasDerivAt_exp s).mul_const ((i : ℝ) / N)).const_add (1 - (i : ℝ) / N)
  have hl := (hz.log (wfSelectionNormalizer_pos s hx).ne').const_mul (m : ℝ)
  have hlog : HasDerivAt
      (fun t => t * (k : ℝ) - m * Real.log (wfSelectionNormalizer t ((i : ℝ) / N)))
      ((k : ℝ) - m * wfSelectedFrequency s ((i : ℝ) / N)) s := by
    simpa only [wfSelectedFrequency, one_mul] using!
      ((hasDerivAt_id s).mul_const (k : ℝ)).fun_sub hl
  have he : (fun t => binomRow m (wfSelectedFrequency t ((i : ℝ) / N)) k) =
      fun t => binomRow m ((i : ℝ) / N) k *
        Real.exp (t * (k : ℝ) - m * Real.log (wfSelectionNormalizer t ((i : ℝ) / N))) :=
    funext fun t => binomRow_wfSelection_tilt m t hx k (Fin.is_le k)
  rw [he]
  convert hlog.exp.const_mul (binomRow m ((i : ℝ) / N) k) using 1
  rw [binomRow_wfSelection_tilt m s hx k (Fin.is_le k)]
  ring

theorem hasDerivAt_log_sampledWrightFisherMass
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) (k : Fin (m + 1))
    (hk : 0 < (sampledWrightFisherLaw N m hm s i).mass k) :
    HasDerivAt (fun t => Real.log ((sampledWrightFisherLaw N m hm t i).mass k))
      ((k : ℝ) - m * wfSelectedFrequency s ((i : ℝ) / N)) s := by
  convert (hasDerivAt_sampledWrightFisherMass N m hm s i k).log hk.ne' using 1
  field_simp [hk.ne']

theorem sampledWrightFisherInformation_eq
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) :
    sampledWrightFisherInformation N m hm s i =
      m * wfSelectedFrequency s ((i : ℝ) / N) *
        (1 - wfSelectedFrequency s ((i : ℝ) / N)) := by
  classical
  let p := wfSelectedFrequency s ((i : ℝ) / N)
  have he (k : Fin (m + 1)) :
      deriv (fun t => (sampledWrightFisherLaw N m hm t i).mass k) s ^ 2 /
          (sampledWrightFisherLaw N m hm s i).mass k =
        (sampledWrightFisherLaw N m hm s i).mass k * ((k : ℝ) - m * p) ^ 2 := by
    rw [(hasDerivAt_sampledWrightFisherMass N m hm s i k).deriv]
    by_cases hz : (sampledWrightFisherLaw N m hm s i).mass k = 0
    · simp [hz]
    · dsimp [p]
      field_simp [hz]
  unfold sampledWrightFisherInformation fisherScore
  simp_rw [he, sampledWrightFisherLaw_mass]
  change (∑ k : Fin (m + 1), binomRow m p k * ((k : ℝ) - m * p) ^ 2) = m * p * (1 - p)
  have hre : (∑ k : Fin (m + 1), binomRow m p k * ((k : ℝ) - m * p) ^ 2) =
      ∑ k ∈ Finset.range (m + 1), binomRow m p k * ((k : ℝ) - m * p) ^ 2 := by
    simpa only using! Fin.sum_univ_eq_sum_range
      (fun k : ℕ => binomRow m p k * ((k : ℝ) - m * p) ^ 2) (m + 1)
  rw [hre]
  have hp (k : ℕ) : binomRow m p k * ((k : ℝ) - m * p) ^ 2 =
      binomRow m p k * ((k : ℝ) * k) - 2 * (m * p) * (binomRow m p k * k) +
        (m * p) ^ 2 * binomRow m p k := by ring
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_binomRow_mul_mul, sum_binomRow_mul, sum_binomRow]
  ring

theorem sampledWrightFisherInformation_ratio
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) :
    sampledWrightFisherInformation N m hm s i =
      ((m : ℝ) / N) * fisherScore (fun t j => wfSelectedRow N t i j) s := by
  rw [sampledWrightFisherInformation_eq, fisherScore_wfSelectedRow]
  by_cases hN : N = 0
  · have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hN ▸ hm)
    simp [hN, hm0]
  · field_simp [Nat.cast_ne_zero.mpr hN]

theorem sampledWrightFisherInformation_le_full
    (N m : ℕ) (hm : m ≤ N) (s : ℝ) (i : Fin (N + 1)) :
    sampledWrightFisherInformation N m hm s i ≤
      fisherScore (fun t j => wfSelectedRow N t i j) s := by
  have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < N)).2
        (by exact_mod_cast Fin.is_le i)
  have hp := wfSelectedFrequency_mem s hx
  rw [sampledWrightFisherInformation_eq, fisherScore_wfSelectedRow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (show (m : ℝ) ≤ N by exact_mod_cast hm)
    (mul_nonneg hp.1 (sub_nonneg.2 hp.2))

end Rhone.Statistics.WrightFisherSampleInformation
