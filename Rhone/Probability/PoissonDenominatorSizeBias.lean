module

public import Rhone.Probability.PoissonGeneratingFunction
public import Rhone.Probability.FinitePoissonCounts
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Poisson denominator size bias -/

@[expose] public section
noncomputable section
namespace Rhone.Probability

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem poisson_count_sizeBias (r : ℝ≥0) (g : ℕ → ℝ) (K : ℝ) (hK : ∀ n, ‖g n‖ ≤ K) :
    (∫ k : ℕ, (k : ℝ) * g k ∂poissonMeasure r) =
      (r : ℝ) * ∫ k : ℕ, g (k+1) ∂poissonMeasure r := by
  have hI : Integrable (fun k : ℕ => (k : ℝ) * g k) (poissonMeasure r) := by
    refine ((poisson_integrable_count r).mul_const K).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with k
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_left (hK k) (Nat.cast_nonneg k)
  have hJ : Integrable (fun k : ℕ => g (k+1)) (poissonMeasure r) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun k => hK (k+1))
  have hs := (hasSum_integral_poissonMeasure hI).summable
  simp only [smul_eq_mul] at hs
  rw [integral_poissonMeasure' hI, integral_poissonMeasure' hJ]
  simp only [smul_eq_mul]
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem poisson_pair_count_sizeBias (a b : ℝ≥0) (g : ℕ → ℝ) (K : ℝ) (hK : ∀ n, ‖g n‖ ≤ K) :
    (∫ p : ℕ × ℕ, (p.2 : ℝ) * g (p.1 + p.2) ∂(poissonMeasure a).prod (poissonMeasure b)) =
      (b : ℝ) * ∫ p : ℕ × ℕ, g (p.1 + p.2 + 1) ∂(poissonMeasure a).prod (poissonMeasure b) := by
  let μ := (poissonMeasure a).prod (poissonMeasure b)
  have hI : Integrable (fun p : ℕ × ℕ => (p.2 : ℝ) * g (p.1 + p.2)) μ := by
    have h := (measurePreserving_snd (μ := poissonMeasure a) (ν := poissonMeasure b)).integrable_comp_of_integrable
      (poisson_integrable_count b)
    refine (h.mul_const K).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg p.2)]
    exact mul_le_mul_of_nonneg_left (hK (p.1+p.2)) (Nat.cast_nonneg p.2)
  have hJ : Integrable (fun p : ℕ × ℕ => g (p.1 + p.2 + 1)) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun p => hK (p.1+p.2+1))
  rw [integral_prod _ hI, integral_prod _ hJ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simpa only [Nat.add_assoc] using poisson_count_sizeBias b (fun j => g (x + j)) K (fun j => hK (x+j))

theorem pi_poisson_count_total_sizeBias {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℝ≥0) (a : I) (g : ℕ → ℝ) (K : ℝ) (hK : ∀ n, ‖g n‖ ≤ K) :
    (∫ x : I → ℕ, (x a : ℝ) * g (∑ i, x i) ∂Measure.pi (fun i => poissonMeasure (r i))) =
      (r a : ℝ) * ∫ k : ℕ, g (k+1) ∂poissonMeasure (∑ i, r i) := by
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  let u (x : I → ℕ) : ℕ := ∑ j ∈ univ.erase a, x j
  let v (x : I → ℕ) : ℕ := x a
  let w (x : I → ℕ) := (u x,v x)
  have huv (x : I → ℕ) : u x + v x = ∑ i, x i := sum_erase_add _ _ (mem_univ a)
  have hu : Measurable u := Measurable.of_discrete
  have hv : Measurable v := measurable_pi_apply a
  have hw : Measurable w := hu.prodMk hv
  have hind : iIndepFun (fun i (x : I → ℕ) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hi : IndepFun u v μ := by
    have h := hind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
      (show a ∉ univ.erase a by simp)
    rw [show (∑ j ∈ univ.erase a, fun x : I → ℕ => x j) = u by
      funext x
      simp only [u, Finset.sum_apply]] at h
    exact h
  have hU : μ.map u = poissonMeasure (∑ j ∈ univ.erase a, r j) :=
    (pi_poisson_hasLaw_finsetSum r (univ.erase a)).map_eq
  have hV : μ.map v = poissonMeasure (r a) :=
    (measurePreserving_eval (fun i => poissonMeasure (r i)) a).map_eq
  have hW : μ.map w = (poissonMeasure (∑ j ∈ univ.erase a, r j)).prod (poissonMeasure (r a)) := by
    exact (hi.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).trans
      (congrArg₂ Measure.prod hU hV)
  let f (p : ℕ×ℕ) : ℝ := (p.2 : ℝ) * g (p.1+p.2)
  let G (p : ℕ×ℕ) : ℝ := g (p.1+p.2+1)
  change (∫ x : I → ℕ, (x a : ℝ) * g (∑ i, x i) ∂μ) = _
  calc
    _ = ∫ p, f p ∂μ.map w := by
      rw [integral_map hw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      simp [f,w,v,huv]
    _ = (r a : ℝ) * ∫ p, G p ∂μ.map w := by
      rw [hW]
      exact poisson_pair_count_sizeBias _ _ g K hK
    _ = _ := by
      rw [integral_map hw.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        ← pi_poisson_map_sum r, integral_map (Measurable.of_discrete : Measurable (fun x : I → ℕ => ∑ i, x i)).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      simp only [G, w, huv]
      rfl

theorem pi_poisson_weighted_total_sizeBias {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℝ≥0) (w : I → ℝ) (g : ℕ → ℝ) (K : ℝ) (hK : ∀ n, ‖g n‖ ≤ K) :
    (∫ x : I → ℕ, (∑ i, w i * (x i : ℝ)) * g (∑ i, x i)
        ∂Measure.pi (fun i => poissonMeasure (r i))) =
      (∑ i, w i * (r i : ℝ)) * ∫ k : ℕ, g (k+1) ∂poissonMeasure (∑ i, r i) := by
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  have hi (i : I) : Integrable (fun x : I → ℕ => (x i : ℝ) * g (∑ j, x j)) μ := by
    refine ((pi_poisson_integrable_count r i).mul_const K).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (x i))]
    exact mul_le_mul_of_nonneg_left (hK _) (Nat.cast_nonneg _)
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (fun v : ℝ => w i * v) (pi_poisson_count_total_sizeBias r i g K hK)

theorem pi_poisson_joint_generating_function {I : Type*} [Fintype I] (r : I → ℝ≥0)
    (z : I → ℝ) :
    (∫ x : I → ℕ, ∏ i, z i ^ x i ∂Measure.pi (fun i => poissonMeasure (r i))) =
      Real.exp (-∑ i, (r i : ℝ) * (1-z i)) := by
  have hi : iIndepFun (fun i (x : I → ℕ) => x i)
      (Measure.pi (fun i => poissonMeasure (r i))) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := hi.integral_prod_comp (𝕜 := ℝ) (f := fun i k => z i ^ k)
    (fun i => (measurable_pi_apply i).aemeasurable)
    (fun i => Measurable.of_discrete.aestronglyMeasurable)
  simp only [Finset.prod_apply, Function.comp_apply] at h
  rw [h]
  have he (i : I) : (∫ x : I → ℕ, z i ^ x i ∂Measure.pi (fun j => poissonMeasure (r j))) =
      Real.exp (-((r i : ℝ) * (1-z i))) := by
    have hm := integral_map (μ := Measure.pi (fun j => poissonMeasure (r j)))
      (φ := fun x : I → ℕ => x i) (f := fun k : ℕ => z i ^ k)
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [(measurePreserving_eval (fun j => poissonMeasure (r j)) i).map_eq] at hm
    rw [← hm, poisson_integral_pow]
  simp_rw [he]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

end Rhone.Probability
