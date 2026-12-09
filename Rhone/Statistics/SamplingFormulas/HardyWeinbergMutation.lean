module

public import Rhone.Dynamics.HardyWeinberg
public import Rhone.Statistics.SamplingFormulas.HardyWeinbergExact
public import Rhone.MarkovChain.Diploid.FiniteHardyWeinberg
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.HardyWeinbergMutation
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def gameteFrequency (p : ℝ) (i : Fin 2) : ℝ := if i = 0 then p else 1-p

def mutationWeight (u v : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then gameteFrequency (1-u) j else gameteFrequency v j

def mutationStep (u v p : ℝ) : ℝ := (1-u)*p+v*(1-p)

def mutateZygote (u v p : ℝ) (a b : Fin 2) : ℝ :=
    ∑ i : Fin 2, ∑ j : Fin 2,
      gameteFrequency p i * gameteFrequency p j * mutationWeight u v i a * mutationWeight u v j b

theorem mutateZygote_eq_randomUnion (u v p : ℝ) (a b : Fin 2) :
    mutateZygote u v p a b =
      gameteFrequency (mutationStep u v p) a * gameteFrequency (mutationStep u v p) b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [mutateZygote, mutationWeight, gameteFrequency, mutationStep, Fin.sum_univ_two] <;> ring

theorem mutateZygote_HardyWeinberg (u v p : ℝ) :
    mutateZygote u v p 0 0 = mutationStep u v p ^ 2 ∧
    mutateZygote u v p 0 1+mutateZygote u v p 1 0 =
      2*mutationStep u v p*(1-mutationStep u v p) ∧
    mutateZygote u v p 1 1 = (1-mutationStep u v p)^2 := by
  simp only [mutateZygote_eq_randomUnion]
  norm_num [gameteFrequency]
  exact ⟨by ring, by ring, by ring⟩

theorem mutateRandomMating (u v : ℝ) (g : Fin 2 × Fin 2 → ℝ)
    (hg : ∑ ab, g ab = 1) (a b : Fin 2) :
    (∑ i : Fin 2, ∑ j : Fin 2, Rhone.Dynamics.randomMating g (i,j) *
      mutationWeight u v i a * mutationWeight u v j b) =
      gameteFrequency (mutationStep u v (Rhone.Dynamics.alleleFreq g 0)) a *
      gameteFrequency (mutationStep u v (Rhone.Dynamics.alleleFreq g 0)) b := by
  have hs := Rhone.Dynamics.sum_alleleFreq g hg
  rw [Fin.sum_univ_two] at hs
  have hf (i : Fin 2) : Rhone.Dynamics.alleleFreq g i =
      gameteFrequency (Rhone.Dynamics.alleleFreq g 0) i := by
    fin_cases i
    · rfl
    · simp only [gameteFrequency, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ite_false]
      linarith
  rw [← mutateZygote_eq_randomUnion]
  unfold Rhone.Dynamics.randomMating mutateZygote
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hf i, hf j]

theorem mutationStep_fixed_iff (u v p : ℝ) (h : u+v ≠ 0) :
    mutationStep u v p = p ↔ p = v/(u+v) := by
  rw [eq_div_iff h]
  unfold mutationStep
  constructor <;> intro H <;> nlinarith

theorem mutationStep_iterate (u v p : ℝ) (h : u+v ≠ 0) (t : ℕ) :
    ((mutationStep u v)^[t]) p =
      v/(u+v)+(1-u-v)^t*(p-v/(u+v)) := by
  have hfix := (mutationStep_fixed_iff u v (v/(u+v)) h).2 rfl
  have hshift (x : ℝ) : mutationStep u v x-v/(u+v) =
      (1-u-v)*(x-v/(u+v)) := by
    unfold mutationStep at hfix ⊢
    linarith
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    linarith [hshift (((mutationStep u v)^[t]) p),
      congrArg (fun y : ℝ => (1-u-v)*y) ih]

theorem mutationStep_unitInterval (u v p : Set.Icc (0:ℝ) 1) :
    mutationStep u v p ∈ Set.Icc (0:ℝ) 1 := by
  change 0 ≤ mutationStep u v p ∧ mutationStep u v p ≤ 1
  have h1 : 0 ≤ (1-(u:ℝ)) * p := mul_nonneg (sub_nonneg.mpr u.2.2) p.2.1
  have h2 : 0 ≤ (v:ℝ)*(1-(p:ℝ)) := mul_nonneg v.2.1 (sub_nonneg.mpr p.2.2)
  have h3 : (1-(u:ℝ))*p ≤ 1*p := mul_le_mul_of_nonneg_right (by linarith [u.2.1]) p.2.1
  have h4 : (v:ℝ)*(1-(p:ℝ)) ≤ 1*(1-(p:ℝ)) :=
    mul_le_mul_of_nonneg_right v.2.2 (sub_nonneg.mpr p.2.2)
  exact ⟨add_nonneg h1 h2, by unfold mutationStep; linarith⟩

def mutatedParameter (u v p : Set.Icc (0:ℝ) 1) : Set.Icc (0:ℝ) 1 :=
  ⟨mutationStep u v p, mutationStep_unitInterval u v p⟩

def mutatedGameteLaw (u v p : Set.Icc (0:ℝ) 1) : Measure (Fin 2) :=
  bernoulliMeasure 0 1 (mutatedParameter u v p)

instance (u v p : Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (mutatedGameteLaw u v p) := by
  unfold mutatedGameteLaw
  infer_instance

theorem mutatedGameteLaw_zero (u v p : Set.Icc (0:ℝ) 1) :
    mutatedGameteLaw u v p {0} = ENNReal.ofReal (mutationStep u v p) := by
  classical
  simp [mutatedGameteLaw]
  change ((unitInterval.toNNReal (mutatedParameter u v p) : ℝ≥0) : ℝ≥0∞) =
    ((Real.toNNReal (mutationStep u v p) : ℝ≥0) : ℝ≥0∞)
  congr 1
  apply Subtype.ext
  exact congrArg (fun z : ℝ≥0 => (z : ℝ))
    (Real.toNNReal_of_nonneg (mutationStep_unitInterval u v p).1).symm

theorem finite_mutation_zygote_counts (u v p : Set.Icc (0:ℝ) 1) (N : ℕ)
    (b : Rhone.MarkovChain.AlleleCounts N 3) :
    let μ := mutatedGameteLaw u v p
    let q := ENNReal.ofReal (mutationStep u v p)
    Measure.pi (fun _ : Fin N => μ.prod μ)
        {z | Rhone.MarkovChain.wfAlleleAllocationCounts N 3
            (fun i => Rhone.MarkovChain.diploidZygoteClass (z i)) = b} =
      (Nat.multinomial (univ : Finset (Fin 3)) b.val : ℝ≥0∞) *
        ∏ i : Fin 3, (![q^2, 2*q*(1-q), (1-q)^2] : Fin 3 → ℝ≥0∞) i ^ b.val i := by
  dsimp
  rw [Rhone.MarkovChain.hardyWeinberg_finite_zygote_counts, mutatedGameteLaw_zero]

theorem finite_mutation_zygote_mean (u v p : Set.Icc (0:ℝ) 1) (N : ℕ) (i : Fin 3) :
    let μ := mutatedGameteLaw u v p
    let q := ENNReal.ofReal (mutationStep u v p)
    (∫⁻ z : Fin N → Fin 2 × Fin 2,
      ((Rhone.MarkovChain.wfAlleleAllocationCounts N 3
        (fun k => Rhone.MarkovChain.diploidZygoteClass (z k))).val i : ℝ≥0∞)
        ∂Measure.pi (fun _ : Fin N => μ.prod μ)) =
      (N : ℝ≥0∞) * (![q^2, 2*q*(1-q), (1-q)^2] : Fin 3 → ℝ≥0∞) i := by
  dsimp
  rw [Rhone.MarkovChain.hardyWeinberg_finite_zygote_mean, mutatedGameteLaw_zero]

theorem finite_mutation_conditional_genotypes (u v p : Set.Icc (0:ℝ) 1)
    {N j : ℕ} (b : Rhone.MarkovChain.AlleleCounts N 3)
    (hb : Rhone.Statistics.HardyWeinbergExact.alleleCopies b = j)
    (hobs : let μ := mutatedGameteLaw u v p
      Measure.pi (fun _ : Fin N => μ.prod μ)
        (Rhone.Statistics.HardyWeinbergExact.counts ⁻¹'
          ↑(Rhone.Statistics.HardyWeinbergExact.stratum N j)) ≠ 0) :
    let μ := mutatedGameteLaw u v p
    (cond (Measure.pi (fun _ : Fin N => μ.prod μ))
      (Rhone.Statistics.HardyWeinbergExact.counts ⁻¹'
        ↑(Rhone.Statistics.HardyWeinbergExact.stratum N j)))
      (Rhone.Statistics.HardyWeinbergExact.counts ⁻¹' {b}) =
      (Rhone.Statistics.HardyWeinbergExact.pairingWeight b : ℝ≥0∞) /
        ((2*N).choose j : ℝ≥0∞) :=
  Rhone.Statistics.HardyWeinbergExact.conditional_genotype_probability
    (mutatedGameteLaw u v p) b hb hobs

end Rhone.Dynamics.HardyWeinbergMutation
