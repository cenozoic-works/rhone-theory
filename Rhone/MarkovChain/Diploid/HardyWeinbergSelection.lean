module

public import Rhone.Dynamics.HardyWeinberg
public import Rhone.Dynamics.DiploidSelection
public import Rhone.MarkovChain.Diploid.FiniteHardyWeinberg
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.HardyWeinbergSelection
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def zygoteWeights (p : ℝ) : Fin 3 → ℝ := ![p^2, 2*p*(1-p), (1-p)^2]

def weightedMass (g w : Fin 3 → ℝ) : ℝ := ∑ k, g k * w k

def selectedAdults (g w : Fin 3 → ℝ) (i : Fin 3) : ℝ := g i*w i/weightedMass g w

def selectedGameteFrequency (g w : Fin 3 → ℝ) : ℝ :=
  selectedAdults g w 0+selectedAdults g w 1/2

theorem selectedAdults_sum (g w : Fin 3 → ℝ) (h : weightedMass g w ≠ 0) :
    ∑ i, selectedAdults g w i = 1 := by
  unfold selectedAdults
  rw [← sum_div]
  exact div_self h

theorem weightedMass_zygote (p a b c : ℝ) :
    weightedMass (zygoteWeights p) ![a,b,c] = meanFit a b c p := by
  simp [weightedMass, zygoteWeights, meanFit, Fin.sum_univ_three]

theorem selectedGameteFrequency_zygote (p a b c : ℝ) :
    selectedGameteFrequency (zygoteWeights p) ![a,b,c] = selStep a b c p := by
  unfold selectedGameteFrequency selectedAdults selStep
  rw [weightedMass_zygote]
  simp [zygoteWeights]
  ring

theorem adult_determinant (p a b c : ℝ) :
    let g := selectedAdults (zygoteWeights p) ![a,b,c]
    g 0*g 2-(g 1/2)^2 = p^2*(1-p)^2*(a*c-b^2)/(meanFit a b c p)^2 := by
  dsimp only [selectedAdults]
  rw [weightedMass_zygote]
  simp [zygoteWeights, div_pow]
  ring

theorem selectedAdults_HW_iff (p a b c : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hfit : meanFit a b c p ≠ 0) :
    let g := selectedAdults (zygoteWeights p) ![a,b,c]
    g 0 = (g 0+g 1/2)^2 ↔ a*c = b^2 := by
  let g := selectedAdults (zygoteWeights p) ![a,b,c]
  change g 0 = (g 0+g 1/2)^2 ↔ a*c = b^2
  have hs := selectedAdults_sum (zygoteWeights p) ![a,b,c]
    (by rwa [weightedMass_zygote])
  rw [Fin.sum_univ_three] at hs
  rw [hw_fixed_iff (g 0) (g 1) (g 2) hs, ← sub_eq_zero, adult_determinant,
    div_eq_zero_iff]
  have hprod : p^2*(1-p)^2 ≠ 0 := by positivity
  simp [hfit, hprod, sub_eq_zero]

theorem selectedGameteFrequency_unitInterval (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) :
    selectedGameteFrequency g w ∈ Set.Icc (0:ℝ) 1 := by
  have hh (k : Fin 3) : 0 ≤ selectedAdults g w k :=
    div_nonneg (mul_nonneg (hg k) (hw k)) h.le
  have hs := selectedAdults_sum g w h.ne'
  rw [Fin.sum_univ_three] at hs
  exact ⟨add_nonneg (hh 0) (div_nonneg (hh 1) (by norm_num)), by
    unfold selectedGameteFrequency
    linarith [hh 1, hh 2]⟩

def selectedParameter (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) : Set.Icc (0:ℝ) 1 :=
  ⟨selectedGameteFrequency g w, selectedGameteFrequency_unitInterval g w hg hw h⟩

def selectedGameteLaw (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) : Measure (Fin 2) :=
  bernoulliMeasure 0 1 (selectedParameter g w hg hw h)

instance (g w : Fin 3 → ℝ) (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k)
    (h : 0 < weightedMass g w) : IsProbabilityMeasure (selectedGameteLaw g w hg hw h) := by
  unfold selectedGameteLaw
  infer_instance

theorem selectedGameteLaw_zero (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) :
    selectedGameteLaw g w hg hw h {0} = ENNReal.ofReal (selectedGameteFrequency g w) := by
  classical
  simp [selectedGameteLaw]
  change ((unitInterval.toNNReal (selectedParameter g w hg hw h) : ℝ≥0) : ℝ≥0∞) =
    ((Real.toNNReal (selectedGameteFrequency g w) : ℝ≥0) : ℝ≥0∞)
  congr 1
  apply Subtype.ext
  exact congrArg (fun x : ℝ≥0 => (x : ℝ))
    (Real.toNNReal_of_nonneg (selectedGameteFrequency_unitInterval g w hg hw h).1).symm

theorem finite_parent_genotype_matters :
    selectedGameteFrequency ![1,0,1] ![2,1,1] = 2/3 ∧
      selectedGameteFrequency ![0,2,0] ![2,1,1] = 1/2 ∧
      selStep (2:ℝ) 1 1 (1/2) = 3/5 := by
  norm_num [selectedGameteFrequency, selectedAdults, weightedMass, selStep, meanFit, Fin.sum_univ_three]

theorem finite_selected_zygote_counts (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) (N : ℕ)
    (b : Rhone.MarkovChain.AlleleCounts N 3) :
    let μ := selectedGameteLaw g w hg hw h
    let q := ENNReal.ofReal (selectedGameteFrequency g w)
    Measure.pi (fun _ : Fin N => μ.prod μ)
        {z | Rhone.MarkovChain.wfAlleleAllocationCounts N 3
            (fun i => Rhone.MarkovChain.diploidZygoteClass (z i)) = b} =
      (Nat.multinomial (univ : Finset (Fin 3)) b.val : ℝ≥0∞) *
        ∏ i : Fin 3, (![q^2, 2*q*(1-q), (1-q)^2] : Fin 3 → ℝ≥0∞) i ^ b.val i := by
  dsimp
  rw [Rhone.MarkovChain.hardyWeinberg_finite_zygote_counts, selectedGameteLaw_zero]

theorem finite_selected_zygote_mean (g w : Fin 3 → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) (h : 0 < weightedMass g w) (N : ℕ) (i : Fin 3) :
    let μ := selectedGameteLaw g w hg hw h
    let q := ENNReal.ofReal (selectedGameteFrequency g w)
    (∫⁻ z : Fin N → Fin 2 × Fin 2,
      ((Rhone.MarkovChain.wfAlleleAllocationCounts N 3
        (fun k => Rhone.MarkovChain.diploidZygoteClass (z k))).val i : ℝ≥0∞)
        ∂Measure.pi (fun _ : Fin N => μ.prod μ)) =
      (N : ℝ≥0∞) * (![q^2, 2*q*(1-q), (1-q)^2] : Fin 3 → ℝ≥0∞) i := by
  dsimp
  rw [Rhone.MarkovChain.hardyWeinberg_finite_zygote_mean, selectedGameteLaw_zero]

end Rhone.Dynamics.HardyWeinbergSelection
