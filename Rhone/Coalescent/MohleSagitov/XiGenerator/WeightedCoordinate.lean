/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxCollision
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintbox
public import Rhone.Coalescent.MohleSagitov.MomentUniqueness

/-! # Xi-weighted coordinate functionals on the finite coalescent simplex -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
def simplexOrigin (r : ℕ) : FiniteCoalescentSimplex r :=
  ⟨fun _ => ⟨0, by simp⟩, by simp⟩

theorem xiMass_le_one (p : RankedMass) (i : ℕ) : p.1 i ≤ 1 := PMF.coe_le_one p.1 i

theorem sum_xiMass_le_one (p : RankedMass) {r : ℕ} (c : Fin r → ℕ) (hc : Function.Injective c) :
    ∑ l, p.1 (c l + 1) ≤ 1 := by
  classical
  have hinj : Function.Injective (fun l => c l + 1) := fun a b h => hc (by simpa using h)
  calc ∑ l, p.1 (c l + 1) = ∑ x ∈ univ.image (fun l => c l + 1), p.1 x := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑' x, p.1 x := ENNReal.sum_le_tsum _
    _ = 1 := p.1.tsum_coe

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiSimplexPoint (p : RankedMass) {r : ℕ} (c : Fin r → ℕ) (hc : Function.Injective c) :
    FiniteCoalescentSimplex r :=
  ⟨fun l => ⟨(p.1 (c l + 1)).toReal, ENNReal.toReal_nonneg, by
      have := xiMass_le_one p (c l + 1)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩, by
    have hfin : ∀ l ∈ (univ : Finset (Fin r)), p.1 (c l + 1) ≠ ∞ :=
      fun l _ => ne_top_of_le_ne_top ENNReal.one_ne_top (xiMass_le_one p _)
    change ∑ l, (p.1 (c l + 1)).toReal ≤ 1
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using sum_xiMass_le_one p c hc)⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10--11; mohle_sagitov1999_preprint, eq. (19), p. 5. -/
def xiWeightedCoordinate (r : ℕ) (g : FiniteCoalescentSimplex r → ℝ) (p : RankedMass) : ℝ :=
  if paintboxCollisionMass p = 0 then (if r = 1 then g (simplexOrigin r) else 0)
  else ∑' c : {c : Fin r → ℕ // Function.Injective c},
    ((∏ l, (p.1 (c.1 l + 1)) ^ 2) / paintboxCollisionMass p).toReal *
      g (xiSimplexPoint p c.1 c.2)

end Rhone.Coalescent.MohleSagitov
