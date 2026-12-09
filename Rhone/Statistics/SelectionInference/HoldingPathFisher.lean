module
public import Rhone.Statistics.SelectionInference.HoldingFisher
public import Rhone.MarkovChain.WrightFisher.PathFisher
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
/-! # Fisher information in completed jumps and holding times -/

@[expose] public section
namespace Rhone.Statistics.HoldingPathFisher
open MeasureTheory ProbabilityTheory Rhone.Probability.FiniteDivergence
open Rhone.Statistics.HoldingFisher Rhone.MarkovChain Rhone.MarkovChain.FinChain
open scoped BigOperators

noncomputable def holdingClockSum {n : ℕ} (r dr : Fin n → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ i, holdingScore (r i) (dr i) (t i)

noncomputable def completedPathLogDensity {α : Type*} [Fintype α] {n : ℕ}
    (q : ℝ → FiniteLaw α) (r : ℝ → α → Fin n → ℝ) (s : ℝ) (a : α)
    (t : Fin n → ℝ) : ℝ :=
  Real.log ((q s).mass a * ∏ i, exponentialPDFReal (r s a i) (t i))

noncomputable def completedPathScoreInformation {α : Type*} [Fintype α] {n : ℕ}
    (q : ℝ → FiniteLaw α) (r : ℝ → α → Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ a, (q θ).mass a * ∫ t : Fin n → ℝ,
    (deriv (fun s => completedPathLogDensity q r s a t) θ) ^ 2
      ∂Measure.pi (fun i => expMeasure (r θ a i))

theorem holdingClockSum_integrable {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (dr : Fin n → ℝ) :
    Integrable (holdingClockSum r dr) (Measure.pi (fun i => expMeasure (r i))) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  exact integrable_finsetSum _ fun i _ =>
    integrable_comp_eval (holdingScore_integrable (hr i) (dr i))

theorem holdingClockSum_sq_integrable {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (dr : Fin n → ℝ) :
    Integrable (fun t => (holdingClockSum r dr t) ^ 2)
      (Measure.pi (fun i => expMeasure (r i))) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have h : ∀ i, MemLp (holdingScore (r i) (dr i)) 2 (expMeasure (r i)) := fun i =>
    (memLp_two_iff_integrable_sq (by unfold holdingScore; fun_prop)).2
      (holdingScore_sq_integrable (hr i) (dr i))
  exact (memLp_finsetSum Finset.univ (fun i _ =>
    (h i).comp_measurePreserving (measurePreserving_eval _ i))).integrable_sq

theorem integral_holdingClockSum {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (dr : Fin n → ℝ) :
    (∫ t, holdingClockSum r dr t ∂Measure.pi (fun i => expMeasure (r i))) = 0 := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  unfold holdingClockSum
  rw [integral_finsetSum _ (fun i _ =>
    integrable_comp_eval (holdingScore_integrable (hr i) (dr i)))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_comp_eval (μ := fun i => expMeasure (r i))
    (holdingScore_integrable (hr i) (dr i)).aestronglyMeasurable,
    integral_holdingScore (hr i) (dr i)]

theorem integral_holdingClockSum_sq {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (dr : Fin n → ℝ) :
    (∫ t, (holdingClockSum r dr t) ^ 2 ∂Measure.pi (fun i => expMeasure (r i))) =
      ∑ i, (dr i / r i) ^ 2 := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have h : ∀ i, MemLp (holdingScore (r i) (dr i)) 2 (expMeasure (r i)) := fun i =>
    (memLp_two_iff_integrable_sq (by unfold holdingScore; fun_prop)).2
      (holdingScore_sq_integrable (hr i) (dr i))
  rw [← variance_of_integral_eq_zero
    (holdingClockSum_integrable hr dr).aestronglyMeasurable.aemeasurable
    (integral_holdingClockSum hr dr)]
  have he : holdingClockSum r dr = ∑ i, fun t => holdingScore (r i) (dr i) (t i) := by
    ext t
    simp [holdingClockSum]
  rw [he, variance_sum_pi h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (h i).aestronglyMeasurable.aemeasurable
    (integral_holdingScore (hr i) (dr i)), integral_holdingScore_sq (hr i) (dr i)]

theorem integral_holdingClockSum_add_sq {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (dr : Fin n → ℝ) (c : ℝ) :
    (∫ t, (holdingClockSum r dr t + c) ^ 2 ∂Measure.pi (fun i => expMeasure (r i))) =
      (∑ i, (dr i / r i) ^ 2) + c ^ 2 := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have hi := holdingClockSum_integrable hr dr
  have hi2 := holdingClockSum_sq_integrable hr dr
  have he : (fun t => (holdingClockSum r dr t + c) ^ 2) =
      (fun t => (holdingClockSum r dr t) ^ 2 + 2 * c * holdingClockSum r dr t + c ^ 2) := by
    ext t
    ring
  have hlin : Integrable
      (fun t => (holdingClockSum r dr t) ^ 2 + 2 * c * holdingClockSum r dr t)
      (Measure.pi (fun i => expMeasure (r i))) := hi2.add (hi.const_mul (2 * c))
  rw [he, integral_add hlin (integrable_const _),
    integral_add hi2 (hi.const_mul (2 * c)), integral_const_mul,
    integral_holdingClockSum_sq hr dr, integral_holdingClockSum hr dr]
  simp

theorem hasDerivAt_completedPathLogDensity_ae {α : Type*} [Fintype α] {n : ℕ}
    (q : ℝ → FiniteLaw α) {r : ℝ → α → Fin n → ℝ}
    {θ dq : ℝ} (dr : Fin n → ℝ) (a : α)
    (hr : ∀ i, 0 < r θ a i) (ha : 0 < (q θ).mass a)
    (hd : ∀ i, HasDerivAt (fun s => r s a i) (dr i) θ)
    (hq : HasDerivAt (fun s => (q s).mass a) dq θ) :
    ∀ᵐ t ∂Measure.pi (fun i => expMeasure (r θ a i)),
      HasDerivAt (fun s => completedPathLogDensity q r s a t)
        (holdingClockSum (r θ a) dr t + dq / (q θ).mass a) θ := by
  classical
  let : ∀ i, IsProbabilityMeasure (expMeasure (r θ a i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have hn : ∀ᵐ t ∂Measure.pi (fun i => expMeasure (r θ a i)), ∀ i, 0 ≤ t i :=
    ae_all_iff.2 fun i => Measure.tendsto_eval_ae_ae.eventually
      (Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure (hr i))
  have hp : ∀ᶠ s in nhds θ, ∀ i, 0 < r s a i :=
    Filter.eventually_all.2 fun i => (hd i).continuousAt.eventually (lt_mem_nhds (hr i))
  filter_upwards [hn] with t ht
  have hdlog := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hasDerivAt_holdingLogLikelihood (hr i) (hd i) (t i))
  apply (hdlog.add (hq.log ha.ne')).congr_of_eventuallyEq
  filter_upwards [hp, hq.continuousAt.eventually (lt_mem_nhds ha)] with s hs hqs
  have hpdf (i : Fin n) : exponentialPDFReal (r s a i) (t i) ≠ 0 := by
    have he : exponentialPDFReal (r s a i) (t i) =
        r s a i * Real.exp (-(r s a i * t i)) := by
      simp [exponentialPDFReal, gammaPDFReal, ht i, Real.Gamma_one]
    rw [he]
    exact mul_ne_zero (hs i).ne' (Real.exp_ne_zero _)
  unfold completedPathLogDensity
  rw [Real.log_mul hqs.ne' (Finset.prod_ne_zero_iff.2 fun i _ => hpdf i),
    Real.log_prod (fun i _ => hpdf i), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (holdingLogLikelihood_eq_logPDF (hs i) (ht i)).symm

theorem completedPathScoreInformation_eq {α : Type*} [Fintype α] {n : ℕ}
    (q : ℝ → FiniteLaw α) {r : ℝ → α → Fin n → ℝ}
    {θ : ℝ} (dr : α → Fin n → ℝ) (dq : α → ℝ)
    (hr : ∀ a i, 0 < r θ a i)
    (hd : ∀ a i, HasDerivAt (fun s => r s a i) (dr a i) θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) :
    completedPathScoreInformation q r θ =
      Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ +
      ∑ a, (q θ).mass a * ∑ i, (dr a i / r θ a i) ^ 2 := by
  classical
  have hterm (a : α) :
      (q θ).mass a * (∫ t : Fin n → ℝ,
        (deriv (fun s => completedPathLogDensity q r s a t) θ) ^ 2
          ∂Measure.pi (fun i => expMeasure (r θ a i))) =
        (dq a) ^ 2 / (q θ).mass a +
          (q θ).mass a * ∑ i, (dr a i / r θ a i) ^ 2 := by
    by_cases hp : (q θ).mass a = 0
    · simp [hp]
    have hpos : 0 < (q θ).mass a := lt_of_le_of_ne ((q θ).nonneg a) (Ne.symm hp)
    have he := (hasDerivAt_completedPathLogDensity_ae q (dr a) a (hr a)
      hpos (hd a) (hq a)).mono fun t ht => congrArg (fun v : ℝ => v ^ 2) ht.deriv
    rw [integral_congr_ae he, integral_holdingClockSum_add_sq (hr a) (dr a)
      (dq a / (q θ).mass a)]
    field_simp [hp]
    ring
  have hfi : Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ =
      ∑ a, (dq a) ^ 2 / (q θ).mass a := by
    unfold Rhone.Probability.Fisher.fisherScore
    exact Finset.sum_congr rfl fun a _ => by rw [(hq a).deriv]
  unfold completedPathScoreInformation
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hfi]

set_option linter.unusedDecidableInType false in
theorem completedChainScoreInformation_eq {S : Type*} [Fintype S] [DecidableEq S]
    (C : ℝ → FinChain S) (rate : ℝ → S → ℝ) (θ : ℝ) (dr : S → ℝ)
    (hC : ∀ y z, DifferentiableAt ℝ (fun s => (C s).P y z) θ)
    (hr : ∀ y, 0 < rate θ y)
    (hd : ∀ y, HasDerivAt (fun s => rate s y) (dr y) θ) (n : ℕ) (x : S) :
    completedPathScoreInformation (fun s => finitePathLaw (C s) n x)
        (fun s ω i => rate s ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc)) θ =
      pathFisherInformation C θ n x +
      ∑ ω : Fin n → S, finitePathMass (C θ) n x ω *
        ∑ i : Fin n, (dr ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc) /
          rate θ ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc)) ^ 2 := by
  exact completedPathScoreInformation_eq (fun s => finitePathLaw (C s) n x)
    (fun ω i => dr ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc))
    (fun ω => deriv (fun s => finitePathMass (C s) n x ω) θ)
    (fun ω i => hr _) (fun ω i => hd _)
    (fun ω => (finitePathMass_differentiableAt C θ hC n x ω).hasDerivAt)

theorem finitePath_reward_sum {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (f : S → ℝ) (n : ℕ) (x : S) :
    (∑ ω : Fin n → S, finitePathMass C n x ω *
      ∑ i : Fin n, f ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc)) =
      ∑ k ∈ Finset.range n, C.expectN k f x := by
  classical
  induction n generalizing x with
  | zero => simp [finitePathMass]
  | succ n ih =>
    have hreward (y : S) (τ : Fin n → S) :
        (∑ i : Fin (n + 1), f ((Fin.cons x (Fin.cons y τ) : Fin (n + 2) → S) i.castSucc)) =
          f x + ∑ i : Fin n, f ((Fin.cons y τ : Fin (n + 1) → S) i.castSucc) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => S))
      (fun ω => finitePathMass C (n + 1) x ω *
        ∑ i : Fin (n + 1), f ((Fin.cons x ω : Fin (n + 2) → S) i.castSucc))]
    change (∑ z : S × (Fin n → S), C.P x z.1 * finitePathMass C n z.1 z.2 *
      ∑ i : Fin (n + 1), f ((Fin.cons x (Fin.cons z.1 z.2) : Fin (n + 2) → S) i.castSucc)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [hreward]
    have hinner (y : S) :
        (∑ τ : Fin n → S, C.P x y * finitePathMass C n y τ *
          (f x + ∑ i : Fin n, f ((Fin.cons y τ : Fin (n + 1) → S) i.castSucc))) =
          C.P x y * f x + C.P x y * ∑ k ∈ Finset.range n, C.expectN k f y := by
      simp_rw [show ∀ (m R : ℝ), C.P x y * m * (f x + R) =
        (C.P x y * f x) * m + C.P x y * (m * R) by intros; ring]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_finitePathMass, mul_one, ih]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, C.row_sum, one_mul,
      Finset.sum_range_succ']
    simp only [expectN_zero, expectN_succ, expect_apply]
    conv_rhs => rw [add_comm]
    congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]

theorem completedChainScoreInformation_eq_sum {S : Type*} [Fintype S] [DecidableEq S]
    (C : ℝ → FinChain S) (rate : ℝ → S → ℝ) (θ : ℝ) (dr : S → ℝ)
    (hC : ∀ y z, DifferentiableAt ℝ (fun s => (C s).P y z) θ)
    (hr : ∀ y, 0 < rate θ y)
    (hd : ∀ y, HasDerivAt (fun s => rate s y) (dr y) θ) (n : ℕ) (x : S) :
    completedPathScoreInformation (fun s => finitePathLaw (C s) n x)
        (fun s ω i => rate s ((Fin.cons x ω : Fin (n + 1) → S) i.castSucc)) θ =
      ∑ k ∈ Finset.range n, (C θ).expectN k
        (fun y => Rhone.Probability.Fisher.fisherScore (fun s z => (C s).P y z) θ +
          (dr y / rate θ y) ^ 2) x := by
  rw [completedChainScoreInformation_eq C rate θ dr hC hr hd n x,
    pathFisherInformation_eq_sum C θ hC n x,
    finitePath_reward_sum (C θ) (fun y => (dr y / rate θ y) ^ 2) n x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrFun ((C θ).expectN_add_fun k
    (fun y => Rhone.Probability.Fisher.fisherScore (fun s z => (C s).P y z) θ)
    (fun y => (dr y / rate θ y) ^ 2)) x).symm

end Rhone.Statistics.HoldingPathFisher
