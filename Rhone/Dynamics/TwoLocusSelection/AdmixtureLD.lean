/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.LDMeasures
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Linkage disequilibrium after a pulse of admixture

Source: loh2013_admixture_ld, eq. (1)–(2); lewontin_kojima1960, eq. (3). -/

@[expose] public section

namespace Rhone.Dynamics.Gametes

open Finset

variable {F : Type*} [Field F]

def admix (a : F) (g h : Gametes F) : Gametes F where
  x11 := a * g.x11 + (1-a) * h.x11
  x12 := a * g.x12 + (1-a) * h.x12
  x21 := a * g.x21 + (1-a) * h.x21
  x22 := a * g.x22 + (1-a) * h.x22

theorem admix_total (a : F) (g h : Gametes F) :
    (admix a g h).total = a * g.total + (1-a) * h.total := by
  simp only [admix, total]
  ring

theorem admix_isDist [LinearOrder F] [IsStrictOrderedRing F] {a : F} (ha : a ∈ Set.Icc 0 1)
    {g h : Gametes F} (hg : g.IsDist) (hh : h.IsDist) : (admix a g h).IsDist := by
  have hw := sub_nonneg.mpr ha.2
  have hc {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ a * u + (1-a) * v := add_nonneg (mul_nonneg ha.1 hu) (mul_nonneg hw hv)
  refine ⟨hc hg.x11_nonneg hh.x11_nonneg, hc hg.x12_nonneg hh.x12_nonneg,
    hc hg.x21_nonneg hh.x21_nonneg, hc hg.x22_nonneg hh.x22_nonneg, ?_⟩
  rw [admix_total, hg.total_eq, hh.total_eq]
  ring

theorem D_admix (a : F) {g h : Gametes F} (hg : g.total = 1) (hh : h.total = 1) :
    (admix a g h).D = a*g.D + (1-a)*h.D + a*(1-a)*(g.pA-h.pA)*(g.pB-h.pB) := by
  have hs : (admix a g h).total = 1 := by rw [admix_total, hg, hh]; ring
  rw [D_eq_x11_sub hs, D_eq_x11_sub hg, D_eq_x11_sub hh]
  simp only [admix, pA, pB]
  ring

theorem D_recombine_after_admix (a r : F) (t : ℕ) {g h : Gametes F}
    (hg : g.total = 1) (hh : h.total = 1) :
    ((recombine r)^[t] (admix a g h)).D =
      (1-r)^t * (a*g.D + (1-a)*h.D + a*(1-a)*(g.pA-h.pA)*(g.pB-h.pB)) := by
  rw [D_iterate r (by rw [admix_total, hg, hh]; ring), D_admix a hg hh]

theorem D_recombine_after_admix_of_equilibrium (a r : F) (t : ℕ) {g h : Gametes F}
    (hg : g.total = 1) (hh : h.total = 1) (hDg : g.D = 0) (hDh : h.D = 0) :
    ((recombine r)^[t] (admix a g h)).D =
      (1-r)^t * (a*(1-a)*(g.pA-h.pA)*(g.pB-h.pB)) := by
  rw [D_recombine_after_admix a r t hg hh, hDg, hDh]
  ring

variable {ι : Type*} [Fintype ι]

def admixMany (w : ι → F) (g : ι → Gametes F) : Gametes F where
  x11 := ∑ i, w i * (g i).x11
  x12 := ∑ i, w i * (g i).x12
  x21 := ∑ i, w i * (g i).x21
  x22 := ∑ i, w i * (g i).x22

theorem admixMany_total (w : ι → F) (g : ι → Gametes F) :
    (admixMany w g).total = ∑ i, w i * (g i).total := by
  simp [admixMany, total, mul_add, sum_add_distrib]

theorem admixMany_pA (w : ι → F) (g : ι → Gametes F) :
    (admixMany w g).pA = ∑ i, w i * (g i).pA := by
  simp [admixMany, pA, mul_add, sum_add_distrib]

theorem admixMany_pB (w : ι → F) (g : ι → Gametes F) :
    (admixMany w g).pB = ∑ i, w i * (g i).pB := by
  simp [admixMany, pB, mul_add, sum_add_distrib]

theorem D_admixMany (w : ι → F) (g : ι → Gametes F) (hw : ∑ i, w i = 1)
    (hg : ∀ i, (g i).total = 1) :
    (admixMany w g).D = (∑ i, w i * (g i).D) +
      ∑ i, w i * ((g i).pA - (admixMany w g).pA) * ((g i).pB - (admixMany w g).pB) := by
  let a := (admixMany w g).pA
  let b := (admixMany w g).pB
  have ht : (admixMany w g).total = 1 := by simpa [admixMany_total, hg] using hw
  rw [D_eq_x11_sub ht]
  change (∑ i, w i * (g i).x11) - a*b = _ + ∑ i, w i * ((g i).pA-a) * ((g i).pB-b)
  have ha : (∑ i, w i * (g i).pA) = a := (admixMany_pA w g).symm
  have hb : (∑ i, w i * (g i).pB) = b := (admixMany_pB w g).symm
  have hc (i : ι) : w i * ((g i).pA-a) * ((g i).pB-b) =
      w i * ((g i).pA * (g i).pB) - (w i * (g i).pA)*b - (w i * (g i).pB)*a + w i*(a*b) := by ring
  have within (i : ι) : w i * (g i).D = w i * (g i).x11 - w i * ((g i).pA * (g i).pB) := by
    rw [D_eq_x11_sub (hg i), mul_sub]
  simp_rw [within, hc]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul, ha, hb, hw, one_mul]
  ring

end Rhone.Dynamics.Gametes
