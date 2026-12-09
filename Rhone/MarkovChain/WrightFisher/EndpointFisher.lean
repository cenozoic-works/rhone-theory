module
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.Probability.Fisher.DataProcessing
public import Rhone.Probability.FiniteDivergence.DataProcessing
/-! # Fisher information in finite-chain endpoints -/

@[expose] public section
namespace Rhone.MarkovChain.FinChain
open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open scoped BigOperators

def finitePathEndpoint {S : Type*} {n : ℕ} (x : S) (ω : Fin n → S) : S :=
  (Fin.cons x ω : Fin (n + 1) → S) (Fin.last n)

noncomputable def endpointLaw {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (n : ℕ) (x : S) : FiniteLaw S :=
  push (finitePathEndpoint x) (finitePathLaw C n x)

noncomputable def endpointFisherInformation {S : Type*} [Fintype S] [DecidableEq S]
    (C : ℝ → FinChain S) (θ : ℝ) (n : ℕ) (x : S) : ℝ :=
  fisherScore (fun s y => (endpointLaw (C s) n x).mass y) θ

theorem endpointLaw_mass_eq_stepN
    {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S) (n : ℕ) (x y : S) :
    (endpointLaw C n x).mass y = C.stepN n x y := by
  classical
  change (∑ ω : Fin n → S, if finitePathEndpoint x ω = y then finitePathMass C n x ω else 0) = _
  induction n generalizing x with
  | zero => simp [finitePathEndpoint, finitePathMass, stepN_zero, Matrix.one_apply]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => S))
      (fun ω => if finitePathEndpoint x ω = y then finitePathMass C (n + 1) x ω else 0)]
    have he (z : S × (Fin n → S)) :
        finitePathEndpoint x (Fin.cons z.1 z.2) = finitePathEndpoint z.1 z.2 := by
      change (Fin.cons x (Fin.cons z.1 z.2) : Fin (n + 2) → S) (Fin.last n).succ = _
      rw [Fin.cons_succ]
      rfl
    change (∑ z : S × (Fin n → S), if finitePathEndpoint x (Fin.cons z.1 z.2) = y then
      C.P x z.1 * finitePathMass C n z.1 z.2 else 0) = _
    simp_rw [he]
    have hs : C.stepN (n + 1) x y = ∑ z, C.P x z * C.stepN n z y := by
      change (C.P ^ (n + 1)) x y = _
      rw [pow_succ', Matrix.mul_apply]
      rfl
    rw [Fintype.sum_prod_type, hs]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← ih z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by split <;> simp_all

theorem hasDerivAt_endpointLaw_mass
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun s => (C s).P x y) θ) (n : ℕ) (x y : S) :
    HasDerivAt (fun s => (endpointLaw (C s) n x).mass y)
      (∑ ω : Fin n → S, if finitePathEndpoint x ω = y then
        finitePathMass (C θ) n x ω * finitePathScore C θ n x ω else 0) θ := by
  classical
  change HasDerivAt (fun s => ∑ ω : Fin n → S,
    if finitePathEndpoint x ω = y then finitePathMass (C s) n x ω else 0) _ θ
  apply HasDerivAt.fun_sum
  intro ω _
  by_cases h : finitePathEndpoint x ω = y
  · simpa only [h, ite_true, ← deriv_finitePathMass C θ hd n x ω] using
      (finitePathMass_differentiableAt C θ hd n x ω).hasDerivAt
  · simp only [h, ite_false]
    exact hasDerivAt_const θ 0

theorem endpointFisherInformation_le_path
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun s => (C s).P x y) θ) (n : ℕ) (x : S) :
    endpointFisherInformation C θ n x ≤ pathFisherInformation C θ n x := by
  classical
  let K : (Fin n → S) → FiniteLaw S := fun ω =>
    { mass := fun y => if finitePathEndpoint x ω = y then 1 else 0
      nonneg := fun y => by split <;> norm_num
      total := by simp }
  have he (s : ℝ) : mixture (finitePathLaw (C s) n x) K = endpointLaw (C s) n x := by
    apply finiteLaw_ext
    intro y
    change (∑ ω, finitePathMass (C s) n x ω * (if finitePathEndpoint x ω = y then 1 else 0)) =
      ∑ ω, if finitePathEndpoint x ω = y then finitePathMass (C s) n x ω else 0
    exact Finset.sum_congr rfl fun ω _ => by split <;> simp_all
  have h := fisherScore_mixture_le_of_differentiable
    (fun s => finitePathLaw (C s) n x) K θ
    (fun ω => finitePathMass_differentiableAt C θ hd n x ω)
  simp_rw [he] at h
  simpa only [endpointFisherInformation, pathFisherInformation, finitePathLaw] using! h

theorem endpointFisherInformation_zero
    {S : Type*} [Fintype S] [DecidableEq S] (C : ℝ → FinChain S) (θ : ℝ) (x : S) :
    endpointFisherInformation C θ 0 x = 0 := by
  simp [endpointFisherInformation, endpointLaw, push, finitePathEndpoint,
    finitePathLaw, finitePathMass, fisherScore]

theorem wf_endpointFisherInformation_le
    (N : ℕ) (s : ℝ) (n : ℕ) (i : Fin (N + 1)) :
    endpointFisherInformation (Rhone.MarkovChain.wfSelectedChain N) s n i ≤
      ∑ k ∈ Finset.range n, (Rhone.MarkovChain.wfSelectedChain N s).expectN k
        (fun j => N * Rhone.MarkovChain.wfSelectedFrequency s ((j : ℝ) / N) *
          (1 - Rhone.MarkovChain.wfSelectedFrequency s ((j : ℝ) / N))) i := by
  rw [← Rhone.MarkovChain.wf_pathFisherInformation]
  apply endpointFisherInformation_le_path
  intro x y
  exact (Rhone.MarkovChain.hasDerivAt_wfSelectedRow N s x y).differentiableAt

end Rhone.MarkovChain.FinChain
