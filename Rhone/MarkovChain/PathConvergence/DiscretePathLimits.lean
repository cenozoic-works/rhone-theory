/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.MarkovChain.JumpProcesses.GeometricHoldingLimit

/-! # Finite-chain prefix probabilities and their limits -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Filter Finset MeasureTheory Topology

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_pathLaw_real_cylinder {ι : Type*} {l : Filter ι}
    (Cs : ι → FinChain S) (D : FinChain S)
    (h : ∀ a b, Tendsto (fun n => (Cs n).P a b) l (𝓝 (D.P a b)))
    (x : S) (z : ℕ → S) (k : ℕ) :
    Tendsto (fun n => ((Cs n).pathLaw x).real {ω | ∀ i ≤ k, ω i = z i}) l
      (𝓝 ((D.pathLaw x).real {ω | ∀ i ≤ k, ω i = z i})) := by
  classical
  simp_rw [pathLaw_real_cylinder]
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => h (z i) (z (i + 1)))

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem pathLaw_real_stay_prefix (C : FinChain S) (x : S) (k : ℕ) :
    (C.pathLaw x).real {ω | ∀ i ≤ k, ω i = x} = C.P x x ^ k := by
  classical
  simpa using C.pathLaw_real_cylinder x (fun _ => x) k

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem pathLaw_real_stay_prefix_then (C : FinChain S) (x y : S) (k : ℕ) :
    (C.pathLaw x).real {ω | (∀ i ≤ k, ω i = x) ∧ ω (k + 1) = y} = C.P x x ^ k * C.P x y := by
  classical
  let z (i : ℕ) := if i ≤ k then x else y
  have hset : {ω : ℕ → S | (∀ i ≤ k, ω i = x) ∧ ω (k + 1) = y} =
      {ω | ∀ i ≤ k + 1, ω i = z i} := by
    ext ω
    constructor
    · rintro ⟨h, hlast⟩ i hi
      by_cases hsmall : i ≤ k
      · simpa only [z, ite_eq_left hsmall] using h i hsmall
      · have hi' : i = k + 1 := by omega
        subst i
        simpa [z] using hlast
    · intro h
      exact ⟨fun i hi => by simpa only [z, ite_eq_left hi] using h i (by omega),
        by simpa [z] using h (k + 1) le_rfl⟩
  have hz (i : ℕ) (hi : i ≤ k) : z i = x := ite_eq_left hi
  have hlast : z (k + 1) = y := ite_eq_right (by omega)
  rw [hset, C.pathLaw_real_cylinder, hz 0 (Nat.zero_le _), ite_eq_left rfl, one_mul,
    Finset.prod_range_succ, hz k le_rfl, hlast]
  congr 1
  calc
    ∏ i ∈ range k, C.P (z i) (z (i + 1)) = ∏ _i ∈ range k, C.P x x := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hz i (by omega), hz (i + 1) (by omega)]
    _ = C.P x x ^ k := by simp

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_pathLaw_real_stay_prefix_scaled {ι : Type*} {l : Filter ι}
    (Cs : ι → FinChain S) {c : ι → ℝ} (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (x : S) {r : ℝ}
    (hr : Tendsto (fun n => (1 - (Cs n).P x x) / c n) l (𝓝 r))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ((Cs n).pathLaw x).real {ω | ∀ i ≤ ⌊t / c n⌋₊, ω i = x}) l
      (𝓝 (Real.exp (-(r * t)))) := by
  refine (tendsto_geometric_holding_survival hc hc0 hr ht).congr' ?_
  filter_upwards [hc] with n hcn
  rw [pathLaw_real_stay_prefix]
  congr 1
  field_simp
  ring

end Rhone.MarkovChain.FinChain
