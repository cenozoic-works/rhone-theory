/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/Infinite.lean, Descent/Coalescent/Restriction.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.restrictFinite <-
    Descent.Coalescent.restrict, Rhone.Coalescent.ExchangeablePartition.EInf <-
    Descent.Coalescent.EInf, Rhone.Coalescent.ExchangeablePartition.restrictInf <-
    Descent.Coalescent.restrictInf, Rhone.Coalescent.ExchangeablePartition.restrictInf_rel <-
    Descent.Coalescent.restrictInf_rel,
    Rhone.Coalescent.ExchangeablePartition.restrictInf_restrictFinite <-
    Descent.Coalescent.restrictInf_restrict, Rhone.Coalescent.ExchangeablePartition.rel_indep <-
    Descent.Coalescent.rel_indep, Rhone.Coalescent.ExchangeablePartition.ofCompatible <-
    Descent.Coalescent.ofCompatible, Rhone.Coalescent.ExchangeablePartition.restrictInf_ofCompatible
    <- Descent.Coalescent.restrictInf_ofCompatible,
    Rhone.Coalescent.ExchangeablePartition.eq_ofCompatible <- Descent.Coalescent.eq_ofCompatible
  changes: Ported from Lean v4.24.0; renamed namespace; source statements preserved.
-/
module

public import Mathlib.Tactic

/-! # Compatible finite partitions and their infinite limit -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

/-- Source: sauers2026_descent, “Descent/Coalescent/Restriction.lean: restrict”. -/
def restrictFinite {m n : ℕ} (h : m ≤ n) (ξ : Setoid (Fin n)) : Setoid (Fin m) := Setoid.comap
    (Fin.castLE h) ξ

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: EInf”. -/
abbrev EInf := Setoid ℕ

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: restrictInf”. -/
def restrictInf (n : ℕ) (R : EInf) : Setoid (Fin n) := Setoid.comap (fun i : Fin n ↦ (i : ℕ)) R

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: restrictInf_rel”. -/
theorem restrictInf_rel (n : ℕ) (R : EInf) (x y : Fin n) :
    (restrictInf n R).r x y ↔ R.r (x : ℕ) (y : ℕ) := Iff.rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: restrictInf_restrict”. -/
theorem restrictInf_restrictFinite {m n : ℕ} (h : m ≤ n) (R : EInf) :
    restrictFinite h (restrictInf n R) = restrictInf m R :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: rel_indep”. -/
theorem rel_indep {ξ : ∀ n, Setoid (Fin n)}
    (hcomp : ∀ (m n : ℕ) (h : m ≤ n), restrictFinite h (ξ n) = ξ m)
    {i j M N : ℕ} (hiM : i < M) (hjM : j < M) (hiN : i < N) (hjN : j < N) :
    ((ξ M).r ⟨i, hiM⟩ ⟨j, hjM⟩ ↔ (ξ N).r ⟨i, hiN⟩ ⟨j, hjN⟩) := by
  have key : ∀ {P Q : ℕ} (hPQ : P ≤ Q) (hiP : i < P) (hjP : j < P) (hiQ : i < Q) (hjQ : j < Q),
      ((ξ P).r ⟨i, hiP⟩ ⟨j, hjP⟩ ↔ (ξ Q).r ⟨i, hiQ⟩ ⟨j, hjQ⟩) := by
    intro P Q hPQ hiP hjP hiQ hjQ
    have hres := hcomp P Q hPQ
    constructor
    · intro hr
      have : (restrictFinite hPQ (ξ Q)).r ⟨i, hiP⟩ ⟨j, hjP⟩ := by
        rw [hres]
        exact hr
      have hcast : (restrictFinite hPQ (ξ Q)).r ⟨i, hiP⟩ ⟨j, hjP⟩
          ↔ (ξ Q).r (Fin.castLE hPQ ⟨i, hiP⟩) (Fin.castLE hPQ ⟨j, hjP⟩) := Iff.rfl
      have hi : (Fin.castLE hPQ (⟨i, hiP⟩ : Fin P)) = (⟨i, hiQ⟩ : Fin Q) := Fin.ext rfl
      have hj : (Fin.castLE hPQ (⟨j, hjP⟩ : Fin P)) = (⟨j, hjQ⟩ : Fin Q) := Fin.ext rfl
      rw [hcast, hi, hj] at this
      exact this
    · intro hr
      have hcast : (restrictFinite hPQ (ξ Q)).r ⟨i, hiP⟩ ⟨j, hjP⟩
          ↔ (ξ Q).r (Fin.castLE hPQ ⟨i, hiP⟩) (Fin.castLE hPQ ⟨j, hjP⟩) := Iff.rfl
      have hi : (Fin.castLE hPQ (⟨i, hiP⟩ : Fin P)) = (⟨i, hiQ⟩ : Fin Q) := Fin.ext rfl
      have hj : (Fin.castLE hPQ (⟨j, hjP⟩ : Fin P)) = (⟨j, hjQ⟩ : Fin Q) := Fin.ext rfl
      have hback : (restrictFinite hPQ (ξ Q)).r ⟨i, hiP⟩ ⟨j, hjP⟩ := by
        rw [hcast, hi, hj]
        exact hr
      rw [hres] at hback
      exact hback
  rcases le_total M N with hMN | hNM
  · exact key hMN hiM hjM hiN hjN
  · exact (key hNM hiN hjN hiM hjM).symm

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: ofCompatible”. -/
@[instance_reducible]
def ofCompatible (ξ : ∀ n, Setoid (Fin n))
    (hcomp : ∀ (m n : ℕ) (h : m ≤ n), restrictFinite h (ξ n) = ξ m) : EInf where
  r i j := (ξ (max i j + 1)).r ⟨i, by omega⟩ ⟨j, by omega⟩
  iseqv := by
    constructor
    · intro i
      exact (ξ (max i i + 1)).iseqv.refl _
    · intro i j hij
      have := (ξ (max i j + 1)).iseqv.symm hij
      exact (rel_indep hcomp (by omega) (by omega) (by omega) (by omega)).mp this
    · intro i j k hij hjk
      have hij' : (ξ (max (max i j) (max j k) + 1)).r ⟨i, by omega⟩ ⟨j, by omega⟩ :=
        (rel_indep hcomp (by omega) (by omega) (by omega) (by omega)).mp hij
      have hjk' : (ξ (max (max i j) (max j k) + 1)).r ⟨j, by omega⟩ ⟨k, by omega⟩ :=
        (rel_indep hcomp (by omega) (by omega) (by omega) (by omega)).mp hjk
      have := (ξ (max (max i j) (max j k) + 1)).iseqv.trans hij' hjk'
      exact (rel_indep hcomp (by omega) (by omega) (by omega) (by omega)).mp this

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: restrictInf_ofCompatible”. -/
theorem restrictInf_ofCompatible (ξ : ∀ n, Setoid (Fin n))
    (hcomp : ∀ (m n : ℕ) (h : m ≤ n), restrictFinite h (ξ n) = ξ m) (n : ℕ) :
    restrictInf n (ofCompatible ξ hcomp) = ξ n := by
  refine Setoid.ext fun x y ↦ ?_
  change (ξ (max (x : ℕ) (y : ℕ) + 1)).r ⟨(x : ℕ), by omega⟩ ⟨(y : ℕ), by omega⟩ ↔ (ξ n).r x y
  have hx : (x : ℕ) < n := x.isLt
  have hy : (y : ℕ) < n := y.isLt
  have h := rel_indep (ξ := ξ) hcomp (i := (x : ℕ)) (j := (y : ℕ))
    (M := max (x : ℕ) (y : ℕ) + 1) (N := n) (by omega) (by omega) hx hy
  have hx' : (⟨(x : ℕ), hx⟩ : Fin n) = x := Fin.ext rfl
  have hy' : (⟨(y : ℕ), hy⟩ : Fin n) = y := Fin.ext rfl
  rw [h, hx', hy']

/-- Source: sauers2026_descent, “Descent/Coalescent/Infinite.lean: eq_ofCompatible”. -/
theorem eq_ofCompatible {R S : EInf} (h : ∀ n, restrictInf n R = restrictInf n S) : R = S := by
  refine Setoid.ext fun i j ↦ ?_
  have hn := h (max i j + 1)
  constructor
  · intro hr
    have : (restrictInf (max i j + 1) R).r ⟨i, by omega⟩ ⟨j, by omega⟩ := hr
    rw [hn] at this
    exact this
  · intro hr
    have : (restrictInf (max i j + 1) S).r ⟨i, by omega⟩ ⟨j, by omega⟩ := hr
    rw [← hn] at this
    exact this

end Rhone.Coalescent.ExchangeablePartition
