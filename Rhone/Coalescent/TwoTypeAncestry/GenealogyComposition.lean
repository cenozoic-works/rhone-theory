/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.ExcursionPartitionGenerator
public import Rhone.Coalescent.TwoTypeAncestry.QuietKingman
public import Rhone.Coalescent.WrightFisherMoran.WrightFisherIndependentParents
public import Rhone.MarkovChain.JumpProcesses.QuietSetRegeneration
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.MarkovChain.TwoTypeAncestry.CountDuration

/-! # Assembling the two-type genealogy limit from the typed backward transition rule -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Matrix Rhone.MarkovChain
open scoped Topology ENNReal NNReal

section Model

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Partitions" => Finpartition (univ : Finset α)

variable
  {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, DecidableEq (S N)]
  [∀ N, MeasurableSpace (S N)] [∀ N, DiscreteMeasurableSpace (S N)]

theorem tendsto_twoType_genealogy_fdd_of_offDiagonal_excursions
    (A : ∀ N, FinChain (S N)) (count : ∀ N, S N → Fin (N + 1))
    (p : ∀ N, S N → Partitions)
    (e : ∀ N, {s : S N // count N s = 0} ≃ Partitions)
    (he : ∀ N (s : {x : S N // count N x = 0}), p N s = e N s)
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (π₀ : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π₀ N j)
    (hπsum : ∀ N, ∑ j, π₀ N j = 1)
    (hπ : ∀ N, π₀ N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = π₀ N)
    (hL : ∀ N, (A N).Lumps (count N)
      ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
        (π₀ N) (hπ₀ N) (hπ N)))
    (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N))) atTop (𝓝 (η : ℝ)))
    (hquiet : ∀ i j : Partitions, i ≠ j → ∀ᶠ N in atTop,
      (A N).P ((e N).symm i) ((e N).symm j) =
        (1 - ε N) ^ N * wfIndependentParentEntry N i j)
    (hExcursion : ∀ i j : Partitions, i ≠ j → Tendsto (fun N =>
      (A N).toProcess.quietExcursionProb {s | count N s = 0} ((e N).symm i) ((e N).symm j))
      atTop (𝓝 (excursionPartitionEntry ν i j)))
    {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 ≤ t i)
    (x : Partitions) (y : Fin m → Partitions) :
    Tendsto (fun N : ℕ => ((A N).pathLaw ((e N).symm x)).real
      {ω | ∀ i, p N (ω ⌊t i / ((N : ℝ) * ε N)⌋₊) = y i})
      atTop (𝓝 ((lambdaPartitionChain α (excursionLambda η ν)).fddMass x t y)) := by
  let P (N : ℕ) := (A N).toProcess
  let Q (N : ℕ) : Set (S N) := {s | count N s = 0}
  have hQ (N : ℕ) : MeasurableSet (Q N) := MeasurableSet.of_discrete
  let c (N : ℕ) := (N : ℝ) * ε N
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [eventually_ge_atTop 1, hεpos] with N hN hεN
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) hεN
  have hDirect (i j : Partitions) (hij : i ≠ j) :
      Tendsto (fun N => ((P N).step ((e N).symm i)).real {((e N).symm j : S N)} / c N)
        atTop (𝓝 ((η : ℝ) * partitionQ i j)) := by
    refine (tendsto_twoType_quiet_kingman_entry ε η hεpos hc hη hij).congr' ?_
    filter_upwards [hquiet i j hij, eventually_ge_atTop 1,
      eventually_ge_atTop i.parts.card] with N hN hpos hb
    change _ = ((A N).kernel ((e N).symm i)).real {((e N).symm j : S N)} / c N
    rw [FinChain.kernel_real_singleton, hN,
      wfIndependentParentEntry_eq_ancestralMatrix (by omega) i j hb]
  have hLeave (i : Partitions) :
      Tendsto (fun N => ((P N).step ((e N).symm i)).real (Q N)ᶜ / c N) atTop (𝓝 1) := by
    refine (tendsto_twoTypeCountChain_reverse_exit_div w ρ ε hw hρ hε π₀ hπ₀ hπ hεpos hc).congr
      fun N => ?_
    rw [probReal_compl_eq_one_sub (hQ N)]
    have heq := (hL N).kernel_real_fibre ((e N).symm i : S N) 0
    change ((P N).step ((e N).symm i)).real (Q N) = _ at heq
    rw [heq, (e N).symm i |>.property]
  let duration (N : ℕ) (i : Partitions) :=
    ∫⁻ ω, DiscreteProcess.quietExcursionDuration (Q N) ω ∂((P N).pathLaw ((e N).symm i))
  let M (N : ℕ) := ∑ i : Partitions, duration N i
  have hM : Tendsto M atTop (𝓝 0) := by
    have hd (i : Partitions) : Tendsto (fun N => duration N i) atTop (𝓝 0) :=
      tendsto_twoType_augmentation_quietDuration w ρ ε hw hρ hε π₀ hπ₀ hπ hr hπsum hρlim hc
        A count hL (fun N => (e N).symm i) (fun N => ((e N).symm i).property)
    simpa [M] using tendsto_finsetSum univ (fun i _ => hd i)
  have hlong (N : ℕ) (z : Q N) :
      (∫⁻ ω, DiscreteProcess.quietExcursionDuration (Q N) ω ∂((P N).pathLaw z)) ≤ M N := by
    have ha : duration N (e N z) ≤ M N :=
      single_le_sum (fun _ _ => bot_le) (mem_univ (e N z))
    simpa [duration] using ha
  let J (i j : Partitions) :=
    if i = j then 1 - ∑ k ∈ univ.erase i, excursionPartitionEntry ν i k
    else excursionPartitionEntry ν i j
  have hJ (i j : Partitions) : Tendsto (fun N => (P N).quietExcursionProb (Q N)
      ((e N).symm i) ((e N).symm j)) atTop (𝓝 (J i j)) := by
    by_cases hij : i = j
    · subst j
      have hfinite : ∀ᶠ N in atTop, M N ≠ ⊤ :=
        (hM.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono (fun _ h => h.ne)
      have hrow : ∀ᶠ N in atTop, ∑ j : Partitions, (P N).quietExcursionProb (Q N)
          ((e N).symm i) ((e N).symm j) = 1 := by
        filter_upwards [hfinite] with N hfin
        have hreturn (z : Q N) := (P N).quietReturnTime_top_null_of_tail_bound z fun n =>
          (P N).sum_quietAvoidProb_le_lintegral_quietExcursionDuration (hQ N) z n
            ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin]; exact hlong N z)
        rw [(e N).symm.sum_comp]
        exact ((P N).quietExcursionChain (Q N) (hQ N) hreturn).row_sum _
      have h := MohleSagitov.tendsto_diagonal_div_of_offDiagonal
        (fun N j => (P N).quietExcursionProb (Q N) ((e N).symm i) ((e N).symm j))
        (fun _ => 1) (excursionPartitionEntry ν i) i hrow
        (fun j hne => by simpa only [div_one] using hExcursion i j hne)
      rw [show J i i = 1 + (-∑ k ∈ univ.erase i, excursionPartitionEntry ν i k) by
        simp [J, sub_eq_add_neg]]
      refine (h.const_add 1).congr fun N => ?_
      simp only [div_one]
      ring
    · simpa only [J, ite_eq_right hij] using hExcursion i j hij
  obtain ⟨R, hR, hlim⟩ :=
    DiscreteProcess.exists_rateChain_tendsto_projected_originalClock_fdd_of_expected_duration
      P e hQ p he c M hcpos hc hM (Filter.Eventually.of_forall hlong)
      (fun i j => (η : ℝ) * partitionQ i j) J (fun _ => 1) (fun _ => zero_le_one)
      hDirect hLeave (fun i j _ => hJ i j)
  have hmat : R.Q = (lambdaPartitionChain α (excursionLambda η ν)).Q := by
    rw [hR, lambdaPartitionChain_Q, lambdaPartitionQ_excursion_offDiagonalCompletion η ν hν]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [MohleSagitov.offDiagonalCompletion, ite_true]
      congr 1
      exact sum_congr rfl fun k hk => by
        simp only [one_mul, J, ite_eq_right (ne_of_mem_erase hk).symm]
    · simp only [MohleSagitov.offDiagonalCompletion, ite_eq_right hij, J, one_mul]
  have heq (U V : RateChain Partitions) (h : U.Q = V.Q) : U = V := by
    cases U
    cases V
    cases h
    rfl
  have hR' := heq R (lambdaPartitionChain α (excursionLambda η ν)) hmat
  rw [← hR']
  exact hlim t ht ht₀ x y

end Model

end Rhone.Coalescent
