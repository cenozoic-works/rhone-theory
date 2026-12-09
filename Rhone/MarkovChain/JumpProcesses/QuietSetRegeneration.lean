/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.GeneratorLimits
public import Rhone.MarkovChain.JumpProcesses.QuietSetLimit
public import Rhone.MarkovChain.JumpProcesses.QuietSetDuration

/-! # Regenerative limit from direct and excursion transition probabilities -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

section Return

variable {U : Type*} [MeasurableSpace U] (P : DiscreteProcess U)

theorem quietReturnTime_top_null_of_tail_bound {Q : Set U} (x : U) {M : ℝ}
    (hM : ∀ n : ℕ, (∑ j ∈ range n, P.quietAvoidProb Q x (j + 1)) ≤ M) :
    (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0 := by
  let A : Set (ℕ → U) := {ω | quietReturnTime Q ω = ⊤}
  have hle (j : ℕ) : (P.pathLaw x).real A ≤ P.quietAvoidProb Q x (j + 1) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    change quietReturnTime Q ω = ⊤ at hω
    rw [quietReturnTime, hittingAfter_eq_top_iff] at hω
    intro i _
    exact hω (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  have hsum (n : ℕ) : (n : ℝ) * (P.pathLaw x).real A ≤ M := by
    calc
      _ = ∑ _ ∈ range n, (P.pathLaw x).real A := by simp
      _ ≤ ∑ j ∈ range n, P.quietAvoidProb Q x (j + 1) := sum_le_sum fun j _ => hle j
      _ ≤ M := hM n
  have hzero : (P.pathLaw x).real A = 0 := by
    by_contra! h
    have hpos : 0 < (P.pathLaw x).real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    obtain ⟨n, hn⟩ := exists_nat_gt (M / ((P.pathLaw x).real A))
    exact ((div_lt_iff₀ hpos).mp hn).not_ge (hsum n)
  simpa [A, measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hzero

end Return

section Limit

variable {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)] [∀ N, MeasurableSingletonClass (S N)]
  [∀ N, Countable (S N)] (P : ∀ N, DiscreteProcess (S N))
  {Q : ∀ N, Set (S N)} [∀ N, Finite (Q N)] [∀ N, DecidableEq (Q N)]
  {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  (e : ∀ N, Q N ≃ K)

private theorem tendsto_weighted_excursion {a b : ℕ → ℝ} {β J : ℝ}
    (ha : Tendsto a atTop (𝓝 β)) (hβ : 0 ≤ β)
    (hb₀ : ∀ᶠ N in atTop, 0 ≤ a N) (hb : ∀ N, 0 ≤ b N ∧ b N ≤ 1)
    (hJ : 0 < β → Tendsto b atTop (𝓝 J)) :
    Tendsto (fun N => a N * b N) atTop (𝓝 (β * J)) := by
  by_cases hpos : 0 < β
  · exact ha.mul (hJ hpos)
  have hzero : β = 0 := le_antisymm (le_of_not_gt hpos) hβ
  subst β
  rw [zero_mul]
  refine squeeze_zero' (hb₀.mono fun N hN => mul_nonneg hN (hb N).1)
    (hb₀.mono fun N hN => mul_le_of_le_one_right hN (hb N).2) ha

theorem exists_rateChain_tendsto_projected_originalClock_fdd
    (hQ : ∀ N, MeasurableSet (Q N)) (p : ∀ N, S N → K) (hp : ∀ N (z : Q N), p N z = e N z)
    (c M : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) (hc₀ : Tendsto c atTop (𝓝 0))
    (hM₀ : ∀ N, 0 ≤ M N) (hM : Tendsto M atTop (𝓝 0))
    (htail : ∀ N (z : Q N) (n : ℕ),
      (∑ j ∈ range n, (P N).quietAvoidProb (Q N) z (j + 1)) ≤ M N)
    (G₀ J : Matrix K K ℝ) (β : K → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hDirect : ∀ i j, i ≠ j → Tendsto (fun N =>
      ((P N).step ((e N).symm i)).real {((e N).symm j : S N)} / c N) atTop (𝓝 (G₀ i j)))
    (hLeave : ∀ i, Tendsto (fun N =>
      ((P N).step ((e N).symm i)).real (Q N)ᶜ / c N) atTop (𝓝 (β i)))
    (hExcursion : ∀ i j, 0 < β i → Tendsto (fun N =>
      (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j)) atTop (𝓝 (J i j))) :
    ∃ R : RateChain K,
      R.Q = Rhone.Coalescent.MohleSagitov.offDiagonalCompletion (fun i j => G₀ i j + β i * J i j) ∧
      ∀ {m : ℕ} (t : Fin m → ℝ), Monotone t → (∀ i, 0 ≤ t i) →
        ∀ (x : K) (y : Fin m → K),
          Tendsto (fun N => ((P N).pathLaw ((e N).symm x)).real
            {ω | ∀ i, p N (ω ⌊t i / c N⌋₊) = y i}) atTop (𝓝 (R.fddMass x t y)) := by
  have (N : ℕ) : Fintype (Q N) := Fintype.ofFinite _
  have hreturn N (z : Q N) :=
    (P N).quietReturnTime_top_null_of_tail_bound z (htail N z)
  let T (N : ℕ) : Matrix K K ℝ := fun i j =>
    ((P N).quietTrace (Q N) (hQ N) (hreturn N)).P ((e N).symm i) ((e N).symm j)
  have hnonneg (N : ℕ) (i j : K) : 0 ≤ T N i j :=
    ((P N).quietTrace (Q N) (hQ N) (hreturn N)).nonneg _ _
  have hrow (i : K) : ∀ᶠ N in atTop, ∑ j, T N i j = 1 := by
    apply Filter.Eventually.of_forall
    intro N
    dsimp [T]
    rw [(e N).symm.sum_comp]
    exact ((P N).quietTrace (Q N) (hQ N) (hreturn N)).row_sum _
  have hoff (i j : K) (hij : i ≠ j) :
      Tendsto (fun N => T N i j / c N) atTop (𝓝 (G₀ i j + β i * J i j)) := by
    have hLeave₀ : ∀ᶠ N in atTop, 0 ≤ ((P N).step ((e N).symm i)).real (Q N)ᶜ / c N :=
      hc.mono fun _ hN => div_nonneg measureReal_nonneg hN.le
    have hbound (N : ℕ) :
        0 ≤ (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j) ∧
        (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j) ≤ 1 := by
      let D := (P N).quietExcursionChain (Q N) (hQ N) (hreturn N)
      have h := single_le_sum (fun z _ => D.nonneg ((e N).symm i) z)
        (mem_univ ((e N).symm j))
      rw [D.row_sum] at h
      exact ⟨D.nonneg _ _, h⟩
    have hprod := tendsto_weighted_excursion (hLeave i) (hβ i) hLeave₀ hbound (hExcursion i j)
    refine ((hDirect i j hij).add hprod).congr fun N => ?_
    dsimp only [T]
    rw [(P N).quietTrace_eq_direct_add_exit_mul (Q N) (hQ N) (hreturn N), add_div]
    change _ = _ + (_ * (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j)) / c N
    ring
  obtain ⟨R, hR, hgen⟩ :=
    Rhone.Coalescent.MohleSagitov.exists_rateChain_tendsto_generator_of_offDiagonal
      T c (fun i j => G₀ i j + β i * J i j) hnonneg hc hrow hoff
  refine ⟨R, hR, fun t ht ht₀ x y => ?_⟩
  exact tendsto_projected_originalClock_fdd_of_trace_generator P hQ hreturn e p hp R c M hc hc₀
    hM₀ hM htail (fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hgen i) j) t ht ht₀ x y

theorem exists_rateChain_tendsto_projected_originalClock_fdd_of_expected_duration
    (hQ : ∀ N, MeasurableSet (Q N)) (p : ∀ N, S N → K)
    (hp : ∀ N (z : Q N), p N z = e N z)
    (c : ℕ → ℝ) (M : ℕ → ℝ≥0∞) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hc₀ : Tendsto c atTop (𝓝 0)) (hM : Tendsto M atTop (𝓝 0))
    (hdur : ∀ᶠ N in atTop, ∀ z : Q N,
      (∫⁻ ω, quietExcursionDuration (Q N) ω ∂((P N).pathLaw z)) ≤ M N)
    (G₀ J : Matrix K K ℝ) (β : K → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hDirect : ∀ i j, i ≠ j → Tendsto (fun N =>
      ((P N).step ((e N).symm i)).real {((e N).symm j : S N)} / c N) atTop (𝓝 (G₀ i j)))
    (hLeave : ∀ i, Tendsto (fun N =>
      ((P N).step ((e N).symm i)).real (Q N)ᶜ / c N) atTop (𝓝 (β i)))
    (hExcursion : ∀ i j, 0 < β i → Tendsto (fun N =>
      (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j)) atTop (𝓝 (J i j))) :
    ∃ R : RateChain K,
      R.Q = Rhone.Coalescent.MohleSagitov.offDiagonalCompletion (fun i j => G₀ i j + β i * J i j) ∧
      ∀ {m : ℕ} (t : Fin m → ℝ), Monotone t → (∀ i, 0 ≤ t i) →
        ∀ (x : K) (y : Fin m → K),
          Tendsto (fun N => ((P N).pathLaw ((e N).symm x)).real
            {ω | ∀ i, p N (ω ⌊t i / c N⌋₊) = y i}) atTop (𝓝 (R.fddMass x t y)) := by
  have hfinite : ∀ᶠ N in atTop, M N ≠ ⊤ := by
    filter_upwards [hM.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))] with N hN
    exact ne_of_lt hN
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hfinite.and hdur)
  have htail (N : ℕ) (z : Q (N + N₀)) (n : ℕ) :
      (∑ j ∈ range n, (P (N + N₀)).quietAvoidProb (Q (N + N₀)) z (j + 1)) ≤
        (M (N + N₀)).toReal := by
    obtain ⟨hfinite', hdur'⟩ := hN₀ (N + N₀) (Nat.le_add_left N₀ N)
    exact (P (N + N₀)).sum_quietAvoidProb_le_lintegral_quietExcursionDuration
      (hQ (N + N₀)) z n ENNReal.toReal_nonneg (by
        rw [ENNReal.ofReal_toReal hfinite']
        exact hdur' z)
  have hMreal : Tendsto (fun N => (M N).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM
  obtain ⟨R, hR, hlim⟩ :=
    exists_rateChain_tendsto_projected_originalClock_fdd
      (fun N => P (N + N₀)) (fun N => e (N + N₀)) (fun N => hQ (N + N₀))
      (fun N => p (N + N₀)) (fun N => hp (N + N₀)) (fun N => c (N + N₀))
      (fun N => (M (N + N₀)).toReal) ((tendsto_add_atTop_nat N₀).eventually hc)
      ((tendsto_add_atTop_iff_nat N₀).2 hc₀) (fun _ => ENNReal.toReal_nonneg)
      ((tendsto_add_atTop_iff_nat N₀).2 hMreal) htail G₀ J β hβ
      (fun i j hij => (tendsto_add_atTop_iff_nat N₀).2 (hDirect i j hij))
      (fun i => (tendsto_add_atTop_iff_nat N₀).2 (hLeave i))
      (fun i j hi => (tendsto_add_atTop_iff_nat N₀).2 (hExcursion i j hi))
  refine ⟨R, hR, fun t ht ht₀ x y => ?_⟩
  exact (tendsto_add_atTop_iff_nat N₀).1 (hlim t ht ht₀ x y)

end Limit

end Rhone.MarkovChain.DiscreteProcess
