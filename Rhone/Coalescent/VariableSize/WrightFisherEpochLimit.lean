/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyFiniteDim

/-! # Wright fisher epoch limit -/

@[expose] public section

namespace Rhone.Coalescent.WrightFisherEpochLimit

open Finset Filter Topology Rhone.MarkovChain

variable (α : Type*) [Fintype α] [DecidableEq α]

theorem tendsto_epoch (K g : ℕ → ℕ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop) {t : ℝ}
    (hg : Tendsto (fun m => (g m : ℝ) / K m) atTop (𝓝 t))
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m => ((wfModel (K m)).ancestralMatrix α ^ g m) π σ)
      atTop (𝓝 ((partitionChain α).semigroup t π σ)) := by
  have hev : ∀ᶠ m in atTop, (3 : ℝ) ≤ K m := hK.eventually_ge_atTop 3
  have hp : ∀ᶠ m in atTop, (wfModel (K m)).pairCoalProb = 1 / (K m : ℝ) := by
    filter_upwards [hev] with m hm
    have hn : 3 ≤ K m := by exact_mod_cast hm
    exact wfModel_pairCoalProb (K m) (by omega)
  refine mohle_limit_sequence K (fun m => wfModel (K m)) α hK ?_ ?_ ?_ π σ
  · have hi : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) := by
      exact hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
    refine hi.congr' ?_
    filter_upwards [hev, hp] with m hm hpair
    rw [hpair, wfModel_tripleCoalProb (K m) (by exact_mod_cast hm)]
    have : (K m : ℝ) ≠ 0 := by linarith
    field_simp
  · filter_upwards [hev, hp] with m hm hpair
    rw [hpair]
    positivity
  · refine hg.congr' ?_
    filter_upwards [hp] with m hpair
    rw [hpair, div_eq_mul_inv, one_div]

noncomputable def epochProduct (K g : ℕ → ℕ) :
    ℕ → Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ
  | 0 => 1
  | n + 1 => epochProduct K g n * (wfModel (K n)).ancestralMatrix α ^ g n

theorem tendsto_epochProduct (K g : ℕ → ℕ → ℕ) (t : ℕ → ℝ) (n : ℕ)
    (hK : ∀ i < n, Tendsto (fun m => (K m i : ℝ)) atTop atTop)
    (hg : ∀ i < n, Tendsto (fun m => (g m i : ℝ) / K m i) atTop (𝓝 (t i)))
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m => epochProduct α (K m) (g m) n π σ)
      atTop (𝓝 ((partitionChain α).semigroup (∑ i ∈ range n, t i) π σ)) := by
  classical
  induction n generalizing π σ with
  | zero =>
    rw [Finset.sum_range_zero, RateChain.semigroup_zero]
    exact tendsto_const_nhds
  | succ n ihn =>
    rw [Finset.sum_range_succ, RateChain.semigroup_add, Matrix.mul_apply]
    simp only [epochProduct, Matrix.mul_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (ihn (fun j hj => hK j (Nat.lt_succ_of_lt hj)) (fun j hj => hg j (Nat.lt_succ_of_lt hj)) π i).mul
      (tendsto_epoch α (fun m => K m n) (fun m => g m n)
        (hK n (Nat.lt_succ_self n)) (hg n (Nat.lt_succ_self n)) i σ)

theorem tendsto_epochCylinder {k : ℕ} (K g : Fin k → ℕ → ℕ → ℕ)
    (t : Fin k → ℕ → ℝ) (n : Fin k → ℕ)
    (hK : ∀ i j, j < n i → Tendsto (fun m => (K i m j : ℝ)) atTop atTop)
    (hg : ∀ i j, j < n i → Tendsto (fun m => (g i m j : ℝ) / K i m j) atTop (𝓝 (t i j)))
    (π : Finpartition (univ : Finset α)) (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun m => chainProd
        (fun i => epochProduct α (K i m) (g i m) (n i)) π y)
      atTop (𝓝 (chainProd
        (fun i => (partitionChain α).semigroup (∑ j ∈ range (n i), t i j)) π y)) := by
  unfold chainProd
  exact tendsto_finsetProd _ fun i _ =>
    tendsto_epochProduct α (K i) (g i) (t i) (n i) (hK i) (hg i) _ _

end Rhone.Coalescent.WrightFisherEpochLimit
