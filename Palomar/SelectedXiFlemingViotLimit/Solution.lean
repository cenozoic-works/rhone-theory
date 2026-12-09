module

public import Rhone.Coalescent.FlemingViot.SelectedXiFVMartingaleUniqueness
public import Rhone.Coalescent.Xi.PotentialParentXiLimit

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Palomar.SelectedXiFlemingViotLimit

open MeasureTheory ProbabilityTheory Filter Topology Set
open Rhone.MarkovChain Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open Rhone.Coalescent.MohleSagitov.XiExpansion (kingmanMass)
open scoped NNReal ENNReal

attribute [local instance] Rhone.Coalescent.ppXiMeas

noncomputable local instance selXiLimitTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedLogHalfLineUniformity ℝ).toTopologicalSpace

local instance selXiLimitBorel : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedLogHalfLineUniformity_topology ℝ).symm⟩

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, Eq. 17, p. 15 and Prop. 3.4, Eqs. 23–24. -/
theorem exists_selectedXiFV_moment_duality
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) :
    ∃ (R : ∀ K : ℕ, RateChain (Option (Fin (K + 1)))) (p : ℝ → ℕ → ℕ → ℝ),
      (∀ K, (R K).Q = xiASGCappedQ Ξ s K) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ n m : ℕ,
        0 ≤ p t n m ∧
        Tendsto (fun K =>
          if h : n ≤ K ∧ m ≤ K then
            (R K).semigroup t (some ⟨n, Nat.lt_succ_of_le h.1⟩) (some ⟨m, Nat.lt_succ_of_le h.2⟩)
          else 0) atTop (𝓝 (p t n m))) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ n : ℕ, HasSum (fun m => p t n m) 1) ∧
      (∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))},
          IsSelectedXiFVMartingaleLaw Ξ s x P →
          ∀ (n : ℕ) (t : ℝ≥0),
            ∫ q, (q.val t) ^ n ∂P = ∑' m, p t n m * x ^ m) := by
  refine ⟨xiASGCappedChain Ξ s hs0 hs_nn hs_sum, xiASGTransition Ξ s hs0 hs_nn hs_sum,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro t ht n m
    refine ⟨xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m, ?_⟩
    have hlim := tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum
      (fun j => if j = m then 1 else 0) zero_le_one
      (fun j => by split_ifs <;> norm_num) n ht
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max n m)] with K hK
    have hnK : n ≤ K := (le_max_left n m).trans hK
    have hmK : m ≤ K := (le_max_right n m).trans hK
    rw [xiASGCapExpect, dite_eq_left hnK, dite_eq_left ⟨hnK, hmK⟩]
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hmK⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ m := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro t ht n
    exact hasSum_xiASGTransition_one Ξ s hs0 hs_nn hs_sum n ht
  · intro x hx P hP n t
    exact selectedXiFV_moment_duality hs0 hs_nn hs_sum hx hP n t

end Rhone.Palomar.SelectedXiFlemingViotLimit
