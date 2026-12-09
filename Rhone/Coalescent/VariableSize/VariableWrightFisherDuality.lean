module

public import Rhone.Coalescent.VariableSize.WrightFisherVariableCensusDuality

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.VariableWrightFisherDuality
open Finset Matrix MarkovChain

def occupancy (b K : ℕ) : Matrix (Fin (K+1)) (Fin (K+1)) ℝ :=
  fun n m => (Nat.stirlingSecond n m : ℝ) * (b.descFactorial m : ℝ) / (b : ℝ) ^ (n : ℕ)

def powerKernel (a K : ℕ) : Matrix (Fin (a+1)) (Fin (K+1)) ℝ :=
  fun i n => ((i : ℝ)/a) ^ (n : ℕ)

theorem occupancy_stochastic (b K : ℕ) (hb : 0 < b) :
    ∀ n, (∀ m, 0 ≤ occupancy b K n m) ∧ ∑ m, occupancy b K n m = 1 := by
  intro n
  constructor
  · intro m
    unfold occupancy
    positivity
  · unfold occupancy
    rw [← sum_div, sum_fin_stirlingSecond_mul K n (fun m => (b.descFactorial m : ℝ)),
      sum_stirlingSecond_descFactorial_cast]
    exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne'))

theorem varyingSize_step (a b K : ℕ) :
    wfCensusForward a b * powerKernel b K = powerKernel a K * (occupancy b K)ᵀ := by
  ext i n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ j, wfCensusForward a b i j * powerKernel b K j n = _ :=
    (Fin.sum_univ_eq_sum_range
      (fun j => binomRow b ((i : ℝ)/a) j * ((j : ℝ)/b) ^ (n : ℕ)) (b + 1)).trans
      (sum_binomRow_mul_div_pow b n _)
  have hR : ∑ m, powerKernel a K i m * (occupancy b K)ᵀ m n =
      ∑ m ∈ range ((n : ℕ) + 1), (Nat.stirlingSecond n m : ℝ) *
        ((b.descFactorial m : ℝ) * ((i : ℝ)/a) ^ m / (b : ℝ) ^ (n : ℕ)) :=
    (sum_congr rfl fun m _ => by
      change ((i : ℝ)/a) ^ (m : ℕ) *
        ((Nat.stirlingSecond n m : ℝ) * (b.descFactorial m : ℝ) / (b : ℝ) ^ (n : ℕ)) = _
      ring).trans
      (sum_fin_stirlingSecond_mul K n
        (fun m => (b.descFactorial m : ℝ) * ((i : ℝ)/a) ^ m / (b : ℝ) ^ (n : ℕ)))
  rw [hL,hR,sum_div]
  exact sum_congr rfl fun m _ => by ring

def powerBackward (K : ℕ) : {a b : ℕ} → WFCensusPath a b →
    Matrix (Fin (K+1)) (Fin (K+1)) ℝ
  | _, _, .nil _ => 1
  | _, _, .cons (M := M) _ tail => powerBackward K tail * occupancy M K

theorem varyingSize_duality {a b : ℕ} (path : WFCensusPath a b) (K : ℕ) :
    path.forward * powerKernel b K = powerKernel a K * (powerBackward K path)ᵀ := by
  induction path with
  | nil a => simp [WFCensusPath.forward, powerBackward]
  | @cons N M B hN tail ih =>
    rw [WFCensusPath.forward, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, varyingSize_step,
      Matrix.mul_assoc, powerBackward, Matrix.transpose_mul]

def diploidCopies : {a b : ℕ} → WFCensusPath a b → WFCensusPath (2*a) (2*b)
  | _, _, .nil a => .nil (2*a)
  | _, _, .cons h tail => .cons (by omega) (diploidCopies tail)

theorem diploid_varyingSize_sampling_duality {a b : ℕ} (path : WFCensusPath a b) :
    (diploidCopies path).forward * hypergeomDual (2*b) =
      hypergeomDual (2*a) * (diploidCopies path).backwardᵀ :=
  (diploidCopies path).duality

theorem diploid_varyingSize_power_duality {a b : ℕ} (path : WFCensusPath a b) (K : ℕ) :
    (diploidCopies path).forward * powerKernel (2*b) K =
      powerKernel (2*a) K * (powerBackward K (diploidCopies path))ᵀ :=
  varyingSize_duality (diploidCopies path) K

end Rhone.Coalescent.VariableWrightFisherDuality
