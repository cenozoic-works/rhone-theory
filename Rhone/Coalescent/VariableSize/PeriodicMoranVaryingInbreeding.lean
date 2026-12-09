/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.MarkovChain.PeriodicMoranCycleSpectrum
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance
public import Rhone.Probability.FiniteLaws.FiniteIIDTaggedExpectation
public import Rhone.MarkovChain.CanningsHeterozygosity

/-! # Inbreeding effective size of periodically resized Moran and Cannings cycles

Inbreeding effective size for Moran and Cannings models of varying size, at the label level,
for two nonidentity conventions and for both step and stage clocks:

- **Distinct-pair convention** (`nonidDistinct`, nonidentity `1 - F`):
  a single WF redraw `a -> b` contributes parent-size factor `1 - 1/a` (the offspring-size
  factor `1 - 1/M_j` fails, with the `2 -> 3` witness `1/2 ≠ 2/3`), while each Moran event
  contributes `1 - 2/a^2`
  and any periodic cycle (`M m = M 0`) has exact multiplier `cycleMult M k m`.
- **With-replacement convention** (`nonidRepl`, nonidentity `1 - hom`):
  a single WF redraw `a -> b` contributes offspring-size factor `1 - 1/b`, each
  Moran event contributes `1 - 2/a^2`, and the cycle multiplier is `cycleMult M k m`
  without requiring periodicity.
- **Harmonic-mean non-determination**:
  two explicit periodic cycles `(2, 3), k = (1, 2)` and `(2, 4), k = (2, 1)` share
  `m = 2` stages, `T = 5` elementary census steps, and census harmonic mean `5/2`
  (both before-step and after-step), yet have distinct exact cycle multipliers
  `49/486 ≠ 21/256` and hence distinct `cycleNe L T` for every `T ≠ 0`.


Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55). -/

@[expose] public section

namespace Rhone.Coalescent.PeriodicMoranVaryingInbreeding

open Finset Rhone.MarkovChain Rhone.MarkovChain.EffectiveSize Rhone.MarkovChain.EffectiveSpectrum

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {A : Type*} [DecidableEq A]

/-- Label-level one-step Wright–Fisher redraw from `M` parent copies to `M'` offspring copies. -/
noncomputable def wfOpE (M M' : ℕ) (Q : (Fin M' → A) → ℝ) (g : Fin M → A) : ℝ :=
  iidExpect (fun _ : Fin M => 1 / (M : ℝ)) (fun φ : Fin M' → Fin M => Q (g ∘ φ))

/-- Label-level one-step neutral discrete-event Moran operator on `M` copies
(realized directly via the exchangeable Cannings model `moranModel`). -/
noncomputable def moranOpE (M : ℕ) (Q : (Fin M → A) → ℝ) (g : Fin M → A) : ℝ :=
  if h : 0 < M then
    ∑ ω, (moranModel M h).w ω * Q ((moranModel M h).offspringLabel g ω)
  else 0

/-- `k` consecutive neutral Moran events on `M` copies. -/
noncomputable def moranIterE (M k : ℕ) (Q : (Fin M → A) → ℝ) : (Fin M → A) → ℝ :=
  (moranOpE (A := A) M)^[k] Q

/-- One stage: `k j` Moran events at census `M j` followed by a WF redraw to `M (j + 1)`. -/
noncomputable def stageE (M k : ℕ → ℕ) (j : ℕ) (Q : (Fin (M (j + 1)) → A) → ℝ) :
    (Fin (M j) → A) → ℝ :=
  moranIterE (M j) (k j) (wfOpE (M j) (M (j + 1)) Q)

/-- Full `m`-stage cycle expectation operator on labelled rosters. -/
noncomputable def cycleE (M k : ℕ → ℕ) :
    (m : ℕ) → ((Fin (M m) → A) → ℝ) → (Fin (M 0) → A) → ℝ
  | 0, Q => Q
  | m + 1, Q => cycleE M k m (stageE M k m Q)

/-- Distinct-pair nonidentity `1 - F`. -/
noncomputable def nonidDistinct (K : ℕ) (h : Fin K → A) : ℝ := 1 - distinctCopyIbd K h

/-- With-replacement nonidentity `1 - hom`. -/
noncomputable def nonidRepl (K : ℕ) (h : Fin K → A) : ℝ := 1 - offspringCopyIbd K h

private theorem sum_unif {M : ℕ} (hM : 0 < M) : ∑ _z : Fin M, (1 / (M : ℝ)) = 1 := by
  have : (M : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const]
  field_simp

theorem wfOpE_sub {M M' : ℕ} (hM : 0 < M) (Q : (Fin M' → A) → ℝ) (a b : ℝ) (g : Fin M → A) :
    wfOpE M M' (fun h => a - b * Q h) g = a - b * wfOpE M M' Q g := by
  unfold wfOpE
  have h := iidExpect_sub (I := Fin M') (fun _ : Fin M => 1 / (M : ℝ))
    (fun _ => a) (fun φ => b * Q (g ∘ φ))
  rw [iidExpect_const _ (sum_unif hM), iidExpect_const_mul] at h
  exact h

theorem wfOpE_mul {M M' : ℕ} (c : ℝ) (Q : (Fin M' → A) → ℝ) (g : Fin M → A) :
    wfOpE M M' (fun h => c * Q h) g = c * wfOpE M M' Q g := by
  unfold wfOpE
  exact iidExpect_const_mul _ _ c

private theorem iid_pair_prod {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I] (q : Z → ℝ)
    (hq : ∑ z, q z = 1) (x y : I) (hxy : x ≠ y) (w : Z) (a b : Z → ℝ) :
    iidExpect q (fun φ : I → Z => a (φ x) * b (φ y)) =
      (∑ z, q z * a z) * (∑ z, q z * b z) := by
  have h1 := iidExpect_mul_tagged_update q a hq x w (fun φ : I → Z => b (φ y))
  simp only [Function.update_of_ne hxy.symm] at h1
  rw [h1]
  have h2 := iidExpect_mul_tagged_update q b hq y w (fun _ : I → Z => (1 : ℝ))
  simp only [mul_one] at h2
  rw [h2, iidExpect_const q hq]
  ring

private theorem wf_pair_coincide {M M' : ℕ} (hM : 0 < M) (x y : Fin M') (hxy : x ≠ y)
    (g : Fin M → A) :
    iidExpect (fun _ : Fin M => 1 / (M : ℝ))
      (fun φ : Fin M' → Fin M => if g (φ x) = g (φ y) then (1 : ℝ) else 0) =
      (∑ u, ∑ v, if g u = g v then (1 : ℝ) else 0) / (M : ℝ) ^ 2 := by
  have e : ∀ φ : Fin M' → Fin M, (if g (φ x) = g (φ y) then (1 : ℝ) else 0) =
      ∑ u, ∑ v, (if g u = g v then (1 : ℝ) else 0) *
        ((if φ x = u then (1 : ℝ) else 0) * (if φ y = v then (1 : ℝ) else 0)) := by
    intro φ
    simp [mul_ite, Finset.sum_ite_eq]
  have hq := sum_unif hM
  have hu : ∀ u : Fin M, ∑ z : Fin M, 1 / (M : ℝ) * (if z = u then (1 : ℝ) else 0) = 1 / M := by
    intro u; simp
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hw : Fin M := ⟨0, hM⟩
  rw [show (fun φ : Fin M' → Fin M => if g (φ x) = g (φ y) then (1 : ℝ) else 0) =
    fun φ => ∑ u, ∑ v, (if g u = g v then (1 : ℝ) else 0) *
        ((if φ x = u then (1 : ℝ) else 0) * (if φ y = v then (1 : ℝ) else 0)) from funext e]
  rw [iidExpect_sum]
  have h2 : ∀ u : Fin M, iidExpect (I := Fin M') (fun _ : Fin M => 1 / (M : ℝ))
      (fun φ => ∑ v, (if g u = g v then (1 : ℝ) else 0) *
        ((if φ x = u then (1 : ℝ) else 0) * (if φ y = v then (1 : ℝ) else 0))) =
      ∑ v, (if g u = g v then (1 : ℝ) else 0) * (1 / (M : ℝ) * (1 / M)) := by
    intro u
    rw [iidExpect_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [iidExpect_const_mul, iid_pair_prod _ hq x y hxy hw (fun z => if z = u then (1 : ℝ) else 0)
      (fun z => if z = v then (1 : ℝ) else 0), hu u, hu v]
  rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp

private theorem wfOpE_selfPairs {M M' : ℕ} (hM : 0 < M) (g : Fin M → A) :
    wfOpE M M' (fun h => ∑ x, ∑ y, if h x = h y then (1 : ℝ) else 0) g =
      (M' : ℝ) + ((M' : ℝ) * M' - M') *
        ((∑ u, ∑ v, if g u = g v then (1 : ℝ) else 0) / (M : ℝ) ^ 2) := by
  unfold wfOpE
  set S : ℝ := (∑ u, ∑ v, if g u = g v then (1 : ℝ) else 0) / (M : ℝ) ^ 2 with hS
  rw [iidExpect_sum]
  have h1 : ∀ x : Fin M', iidExpect (fun _ : Fin M => 1 / (M : ℝ))
      (fun φ : Fin M' → Fin M => ∑ y, if (g ∘ φ) x = (g ∘ φ) y then (1 : ℝ) else 0) =
      ∑ y : Fin M', if x = y then (1 : ℝ) else S := by
    intro x
    rw [iidExpect_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [Function.comp_apply, ite_true]
      exact iidExpect_const _ (sum_unif hM) 1
    · simp only [hxy, ite_false]
      exact wf_pair_coincide hM x y hxy g
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  have : ∀ x y : Fin M', (if x = y then (1 : ℝ) else S) = S + (if x = y then 1 - S else 0) := by
    intro x y; by_cases h : x = y <;> simp [h]
  simp_rw [this]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

theorem wfOpE_distinctIbd {M M' : ℕ} (hM : 2 ≤ M) (hM' : 2 ≤ M') (g : Fin M → A) :
    wfOpE M M' (distinctCopyIbd M') g = 1 / (M : ℝ) + (1 - 1 / (M : ℝ)) * distinctCopyIbd M g := by
  have hM0 : 0 < M := by omega
  have e : (fun h : Fin M' → A => distinctCopyIbd M' h) = fun h =>
      (1 / ((M' : ℝ) * (M' - 1 : ℕ))) *
        ((∑ x, ∑ y, if h x = h y then (1 : ℝ) else 0) - M') := by
    funext h
    rw [Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub]; ring
  unfold wfOpE at *
  simp only [e]
  have h := iidExpect_const_mul (I := Fin M') (fun _ : Fin M => 1 / (M : ℝ))
    (fun φ => (∑ x, ∑ y, if (g ∘ φ) x = (g ∘ φ) y then (1 : ℝ) else 0) - M')
    (1 / ((M' : ℝ) * (M' - 1 : ℕ)))
  have h2 := iidExpect_sub (I := Fin M') (fun _ : Fin M => 1 / (M : ℝ))
    (fun φ => ∑ x, ∑ y, if (g ∘ φ) x = (g ∘ φ) y then (1 : ℝ) else 0) (fun _ => (M' : ℝ))
  have h3 := wfOpE_selfPairs (M' := M') hM0 g
  unfold wfOpE at h3
  rw [iidExpect_const _ (sum_unif hM0)] at h2
  rw [h, h2, h3, Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub]
  have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hM1' : ((M' - 1 : ℕ) : ℝ) = (M' : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMr' : (2 : ℝ) ≤ M' := by exact_mod_cast hM'
  rw [hM1, hM1']
  have a1 : (M : ℝ) ≠ 0 := by linarith
  have a2 : (M : ℝ) - 1 ≠ 0 := by linarith
  have a3 : (M' : ℝ) ≠ 0 := by linarith
  have a4 : (M' : ℝ) - 1 ≠ 0 := by linarith
  field_simp [a1, a2, a3, a4]
  ring

theorem moranOpE_distinctIbd {M : ℕ} (hM : 2 ≤ M) (g : Fin M → A) :
    moranOpE M (distinctCopyIbd M) g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * distinctCopyIbd M g := by
  have hM0 : 0 < M := by omega
  simp only [moranOpE, hM0, ↓reduceDIte]
  change (moranModel M hM0).offspringDistinctIbd g = _
  rw [CanningsModel.offspringDistinctIbd_eq_pairCoalProb _ hM g,
    CanningsModel.pairCoalProb_eq_offspringVariance _ ⟨0, hM0⟩,
    moranModel_offspringVariance M hM0 ⟨0, hM0⟩]
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (M : ℝ) - 1 ≠ 0 := by linarith
  have a1 : (M : ℝ) ≠ 0 := by linarith
  field_simp [a1, a2]

theorem moranOpE_sub {M : ℕ} (hM : 0 < M) (Q : (Fin M → A) → ℝ) (a b : ℝ) (g : Fin M → A) :
    moranOpE M (fun h => a - b * Q h) g = a - b * moranOpE M Q g := by
  simp only [moranOpE, hM, ↓reduceDIte]
  have hw := (moranModel M hM).sum_w
  calc ∑ ω, (moranModel M hM).w ω * (a - b * Q ((moranModel M hM).offspringLabel g ω))
      = ∑ ω, (moranModel M hM).w ω * a -
          b * ∑ ω, (moranModel M hM).w ω * Q ((moranModel M hM).offspringLabel g ω) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by rw [← Finset.sum_mul, hw]; ring

theorem moranOpE_mul {M : ℕ} (c : ℝ) (Q : (Fin M → A) → ℝ) (g : Fin M → A) :
    moranOpE M (fun h => c * Q h) g = c * moranOpE M Q g := by
  by_cases hM : 0 < M
  · simp only [moranOpE, hM, ↓reduceDIte]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  · simp [moranOpE, hM]

theorem moranIterE_mul {M : ℕ} (k : ℕ) (c : ℝ) (Q : (Fin M → A) → ℝ) (g : Fin M → A) :
    moranIterE M k (fun h => c * Q h) g = c * moranIterE M k Q g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold moranIterE at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have : (moranOpE M)^[k] (fun h => c * Q h) = fun h => c * (moranOpE M)^[k] Q h :=
      funext ih
    rw [this, moranOpE_mul]

theorem moranIterE_eig {M : ℕ} (k : ℕ) (Q : (Fin M → A) → ℝ) (l : ℝ)
    (h : ∀ g, moranOpE M Q g = l * Q g) (g : Fin M → A) :
    moranIterE M k Q g = l ^ k * Q g := by
  induction k generalizing g with
  | zero => simp [moranIterE]
  | succ k ih =>
    have ih' : (moranOpE M)^[k] Q = fun h => l ^ k * Q h := funext ih
    unfold moranIterE at *
    rw [Function.iterate_succ_apply', ih', moranOpE_mul, h, pow_succ]
    ring

theorem stageE_mul {M k : ℕ → ℕ} (j : ℕ) (c : ℝ) (Q : (Fin (M (j + 1)) → A) → ℝ)
    (g : Fin (M j) → A) :
    stageE M k j (fun h => c * Q h) g = c * stageE M k j Q g := by
  unfold stageE
  have : wfOpE (M j) (M (j + 1)) (fun h => c * Q h) = fun h => c * wfOpE (M j) (M (j + 1)) Q h :=
    funext fun g => wfOpE_mul c Q g
  rw [this, moranIterE_mul]

theorem cycleE_mul {M k : ℕ → ℕ} (m : ℕ) (c : ℝ) (Q : (Fin (M m) → A) → ℝ)
    (g : Fin (M 0) → A) :
    cycleE M k m (fun h => c * Q h) g = c * cycleE M k m Q g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change cycleE M k m (stageE M k m (fun h => c * Q h)) g = c * cycleE M k m (stageE M k m Q) g
    have : stageE M k m (fun h => c * Q h) = fun h => c * stageE M k m Q h :=
      funext fun g => stageE_mul m c Q g
    rw [this, ih]

theorem cycleE_eig {M k : ℕ → ℕ} (Nf : (j : ℕ) → (Fin (M j) → A) → ℝ) (a : ℕ → ℝ)
    (hst : ∀ j g, stageE M k j (Nf (j + 1)) g = a j * Nf j g) (m : ℕ) (g : Fin (M 0) → A) :
    cycleE M k m (Nf m) g = (∏ j ∈ range m, a j) * Nf 0 g := by
  induction m with
  | zero => simp [cycleE]
  | succ m ih =>
    change cycleE M k m (stageE M k m (Nf (m + 1))) g = _
    have : stageE M k m (Nf (m + 1)) = fun h => a m * Nf m h := funext (hst m)
    rw [this, cycleE_mul, ih, Finset.prod_range_succ]
    ring

private theorem nonidDistinct_eq (K : ℕ) : (nonidDistinct K : (Fin K → A) → ℝ) =
    fun h => 1 - 1 * distinctCopyIbd K h := by
  funext h; unfold nonidDistinct; ring

theorem nonidRepl_eq {K : ℕ} (hK : 2 ≤ K) (h : Fin K → A) :
    nonidRepl K h = (1 - 1 / (K : ℝ)) * nonidDistinct K h := by
  unfold nonidRepl nonidDistinct
  rw [offspring_copy_ibd_recursion K hK h]
  ring

/-- Distinct-pair WF redraw factor: `1 - 1/M` (parent size). -/
theorem wf_nonidDistinct {M M' : ℕ} (hM : 2 ≤ M) (hM' : 2 ≤ M') (g : Fin M → A) :
    wfOpE M M' (nonidDistinct M') g = (1 - 1 / (M : ℝ)) * nonidDistinct M g := by
  rw [nonidDistinct_eq M', wfOpE_sub (by omega : 0 < M), wfOpE_distinctIbd hM hM' g]
  unfold nonidDistinct
  ring

/-- With-replacement WF redraw factor: `1 - 1/M'` (offspring size). -/
theorem wf_nonidRepl {M M' : ℕ} (hM : 2 ≤ M) (hM' : 2 ≤ M') (g : Fin M → A) :
    wfOpE M M' (nonidRepl M') g = (1 - 1 / (M' : ℝ)) * nonidRepl M g := by
  have heq : (nonidRepl M' : (Fin M' → A) → ℝ) =
      fun h => (1 - 1 / (M' : ℝ)) * nonidDistinct M' h :=
    funext fun h => nonidRepl_eq hM' h
  rw [heq, wfOpE_mul, wf_nonidDistinct hM hM' g, nonidRepl_eq hM g]

/-- Distinct-pair Moran event factor: `1 - 2/M^2`. -/
theorem moran_nonidDistinct {M : ℕ} (hM : 2 ≤ M) (g : Fin M → A) :
    moranOpE M (nonidDistinct M) g = (1 - 2 / ((M : ℝ) ^ 2)) * nonidDistinct M g := by
  rw [nonidDistinct_eq M, moranOpE_sub (by omega : 0 < M), moranOpE_distinctIbd hM g]
  dsimp only
  ring

/-- With-replacement Moran event factor: `1 - 2/M^2`. -/
theorem moran_nonidRepl {M : ℕ} (hM : 2 ≤ M) (g : Fin M → A) :
    moranOpE M (nonidRepl M) g = (1 - 2 / ((M : ℝ) ^ 2)) * nonidRepl M g := by
  have heq : (nonidRepl M : (Fin M → A) → ℝ) =
      fun h => (1 - 1 / (M : ℝ)) * nonidDistinct M h :=
    funext fun h => nonidRepl_eq hM h
  rw [heq, moranOpE_mul, moran_nonidDistinct hM g]
  dsimp only
  ring

theorem stage_nonidDistinct {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (j : ℕ) (g : Fin (M j) → A) :
    stageE M k j (nonidDistinct (M (j + 1))) g =
      ((1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M j : ℝ))) * nonidDistinct (M j) g := by
  unfold stageE
  have h1 : wfOpE (A := A) (M j) (M (j + 1)) (nonidDistinct (M (j + 1))) =
      fun h => (1 - 1 / (M j : ℝ)) * nonidDistinct (M j) h :=
    funext fun g => wf_nonidDistinct (hM j) (hM (j + 1)) g
  rw [h1, moranIterE_mul, moranIterE_eig (k j) _ _ (moran_nonidDistinct (hM j))]
  ring

theorem stage_nonidRepl {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (j : ℕ) (g : Fin (M j) → A) :
    stageE M k j (nonidRepl (M (j + 1))) g =
      ((1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M (j + 1) : ℝ))) * nonidRepl (M j) g := by
  unfold stageE
  have h1 : wfOpE (A := A) (M j) (M (j + 1)) (nonidRepl (M (j + 1))) =
      fun h => (1 - 1 / (M (j + 1) : ℝ)) * nonidRepl (M j) h :=
    funext fun g => wf_nonidRepl (hM j) (hM (j + 1)) g
  rw [h1, moranIterE_mul, moranIterE_eig (k j) _ _ (moran_nonidRepl (hM j))]
  ring

theorem cycle_nonidDistinct {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (m : ℕ) (g : Fin (M 0) → A) :
    cycleE M k m (nonidDistinct (M m)) g =
      (∏ j ∈ range m, ((1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M j : ℝ)))) *
        nonidDistinct (M 0) g :=
  cycleE_eig (A := A) (fun j => nonidDistinct (M j)) _ (fun j g => stage_nonidDistinct hM j g) m g

theorem cycle_nonidRepl {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (m : ℕ) (g : Fin (M 0) → A) :
    cycleE M k m (nonidRepl (M m)) g = cycleMult M k m * nonidRepl (M 0) g :=
  cycleE_eig (A := A) (fun j => nonidRepl (M j)) _ (fun j g => stage_nonidRepl hM j g) m g

theorem cycleMult_eq_parent {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (m : ℕ) (hper : M m = M 0) :
    ∏ j ∈ range m, ((1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M j : ℝ))) =
      cycleMult M k m := by
  unfold cycleMult
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  have h0 : (1 - 1 / (M 0 : ℝ)) ≠ 0 := by
    have : (2 : ℝ) ≤ M 0 := by exact_mod_cast hM 0
    have : 1 / (M 0 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have h1 := Finset.prod_range_succ (fun j => (1 - 1 / (M j : ℝ))) m
  have h2 := Finset.prod_range_succ' (fun j => (1 - 1 / (M j : ℝ))) m
  rw [hper] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans h2)

theorem cycle_nonidDistinct_mult {M k : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) (m : ℕ) (hper : M m = M 0)
    (g : Fin (M 0) → A) :
    cycleE M k m (nonidDistinct (M m)) g = cycleMult M k m * nonidDistinct (M 0) g := by
  rw [cycle_nonidDistinct hM m g, cycleMult_eq_parent hM m hper]

theorem nonidDistinct_two {a0 a1 : A} (h : a0 ≠ a1) : nonidDistinct 2 ![a0, a1] = 1 := by
  simp [nonidDistinct, distinctCopyIbd, Fintype.sum_prod_type, Fin.sum_univ_two, h, h.symm]

theorem nonidRepl_two {a0 a1 : A} (h : a0 ≠ a1) : nonidRepl 2 ![a0, a1] = 1 / 2 := by
  rw [nonidRepl_eq (le_refl 2), nonidDistinct_two h]
  norm_num

/-- Exact witness under the distinct-pair convention: a WF redraw `2 -> 3` from two
distinct labels yields `1 - F' = 1/2 ≠ 2/3 = (1 - 1/3) * (1 - F)`. -/
theorem inbreeding_redraw_two_three_distinct_witness (a0 a1 : A) (h01 : a0 ≠ a1) :
    wfOpE 2 3 (nonidDistinct 3) ![a0, a1] = 1 / 2 ∧ nonidDistinct 2 ![a0, a1] = 1 ∧
      (1 / 2 : ℝ) ≠ (1 - 1 / (3 : ℝ)) * nonidDistinct 2 ![a0, a1] := by
  have h1 := nonidDistinct_two h01
  refine ⟨?_, h1, ?_⟩
  · rw [wf_nonidDistinct (le_refl 2) (by norm_num), h1]; norm_num
  · rw [h1]; norm_num

/-- Exact witness under the with-replacement convention: a WF redraw `2 -> 3` from two
distinct labels yields `1 - hom' = 1/3 = (1 - 1/3) * (1/2) ≠ (1 - 1/2) * (1/2)`. -/
theorem inbreeding_redraw_two_three_withrepl_witness (a0 a1 : A) (h01 : a0 ≠ a1) :
    wfOpE 2 3 (nonidRepl 3) ![a0, a1] = 1 / 3 ∧ nonidRepl 2 ![a0, a1] = 1 / 2 ∧
      (1 / 3 : ℝ) = (1 - 1 / (3 : ℝ)) * nonidRepl 2 ![a0, a1] ∧
      (1 / 3 : ℝ) ≠ (1 - 1 / (2 : ℝ)) * nonidRepl 2 ![a0, a1] := by
  have h1 := nonidRepl_two h01
  refine ⟨?_, h1, ?_, ?_⟩
  · rw [wf_nonidRepl (le_refl 2) (by norm_num), h1]; norm_num
  · rw [h1]; norm_num
  · rw [h1]; norm_num

private theorem cycleNe_pos_and_spec {M k : ℕ → ℕ} {m T : ℕ}
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hT : T ≠ 0) :
    0 < cycleNe (cycleMult M k m) T ∧
      (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m := by
  obtain ⟨hpos, hlt⟩ := cycleMult_pos_lt_one M k hm hM
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hT)
  exact ⟨one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hpos.le hlt (one_div_pos.mpr hTp))),
    cycleNe_spec hpos.le hT⟩

private theorem inbreeding_moran_varying_distinct_pair_core {M k : ℕ → ℕ} {m T : ℕ}
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) (hT : T ≠ 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) T ∧
      (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
      cycleE M k m (nonidDistinct (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidDistinct (M 0) g := by
  have h := cycle_nonidDistinct_mult (k := k) hM m hper g
  obtain ⟨hpos, hspec⟩ := cycleNe_pos_and_spec (M := M) (k := k) hm hM hT
  exact ⟨hpos, hspec, by rw [h, hspec]⟩

private theorem inbreeding_moran_varying_with_replacement_core {M k : ℕ → ℕ} {m T : ℕ}
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hT : T ≠ 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) T ∧
      (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
      cycleE M k m (nonidRepl (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidRepl (M 0) g := by
  have h := cycle_nonidRepl (k := k) hM m g
  obtain ⟨hpos, hspec⟩ := cycleNe_pos_and_spec (M := M) (k := k) hm hM hT
  exact ⟨hpos, hspec, by rw [h, hspec]⟩

/-! ## Exact two-cycle harmonic-mean non-determination witness -/

/-- Periodic census schedule `M_A = (2, 3)` repeating with period 2. -/
def harmonicWitnessM1 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 3

/-- Stage Moran-event counts `k_A = (1, 2)` repeating with period 2. -/
def harmonicWitnessK1 : ℕ → ℕ := fun j => if j % 2 = 0 then 1 else 2

/-- Periodic census schedule `M_B = (2, 4)` repeating with period 2. -/
def harmonicWitnessM2 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 4

/-- Stage Moran-event counts `k_B = (2, 1)` repeating with period 2. -/
def harmonicWitnessK2 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 1

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55).
Two periodically resized Moran/Cannings cycles with identical stage count `m = 2`,
identical elementary step count `T = 5`, and identical census harmonic mean `5/2`
(both before-step and after-step) have strictly different exact cycle multipliers
(`49/486 ≠ 21/256`) and strictly different equivalent effective sizes `cycleNe L T`
for every `T ≠ 0`. -/
theorem inbreeding_cycle_harmonic_mean_not_sufficient :
    cycleSteps harmonicWitnessK1 2 = 5 ∧
    cycleSteps harmonicWitnessK2 2 = 5 ∧
    harmonicSize (![2, 2, 3, 3, 3] : Fin 5 → ℝ) = 5 / 2 ∧
    harmonicSize (![2, 2, 2, 4, 4] : Fin 5 → ℝ) = 5 / 2 ∧
    cycleMult harmonicWitnessM1 harmonicWitnessK1 2 = 49 / 486 ∧
    cycleMult harmonicWitnessM2 harmonicWitnessK2 2 = 21 / 256 ∧
    cycleMult harmonicWitnessM1 harmonicWitnessK1 2 ≠
      cycleMult harmonicWitnessM2 harmonicWitnessK2 2 ∧
    ∀ T : ℕ, T ≠ 0 →
      cycleNe (cycleMult harmonicWitnessM1 harmonicWitnessK1 2) T ≠
        cycleNe (cycleMult harmonicWitnessM2 harmonicWitnessK2 2) T := by
  have hs1 : cycleSteps harmonicWitnessK1 2 = 5 := by
    simp [cycleSteps, harmonicWitnessK1, Finset.sum_range_succ]
  have hs2 : cycleSteps harmonicWitnessK2 2 = 5 := by
    simp [cycleSteps, harmonicWitnessK2, Finset.sum_range_succ]
  have hh1 : harmonicSize (![2, 2, 3, 3, 3] : Fin 5 → ℝ) = 5 / 2 := by
    unfold harmonicSize
    simp [Fin.sum_univ_succ]
    norm_num
  have hh2 : harmonicSize (![2, 2, 2, 4, 4] : Fin 5 → ℝ) = 5 / 2 := by
    unfold harmonicSize
    simp [Fin.sum_univ_succ]
    norm_num
  have hl1 : cycleMult harmonicWitnessM1 harmonicWitnessK1 2 = 49 / 486 := by
    simp [cycleMult, harmonicWitnessM1, harmonicWitnessK1, Finset.prod_range_succ]
    norm_num
  have hl2 : cycleMult harmonicWitnessM2 harmonicWitnessK2 2 = 21 / 256 := by
    simp [cycleMult, harmonicWitnessM2, harmonicWitnessK2, Finset.prod_range_succ]
    norm_num
  refine ⟨hs1, hs2, hh1, hh2, hl1, hl2, by rw [hl1, hl2]; norm_num, ?_⟩
  intro T hT heq
  have h1 := cycleNe_spec (L := cycleMult harmonicWitnessM1 harmonicWitnessK1 2)
    (by rw [hl1]; norm_num) hT
  have h2 := cycleNe_spec (L := cycleMult harmonicWitnessM2 harmonicWitnessK2 2)
    (by rw [hl2]; norm_num) hT
  rw [heq] at h1
  have hEqL : cycleMult harmonicWitnessM1 harmonicWitnessK1 2 =
      cycleMult harmonicWitnessM2 harmonicWitnessK2 2 := h1.symm.trans h2
  rw [hl1, hl2] at hEqL
  norm_num at hEqL

/-! ## Moran model of varying size -/

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55).
Distinct-pair convention (nonidentity `1 - F`):
refutes the offspring-indexed per-step WF redraw clause, proves the parent-size
WF factor `1 - 1/a`, Moran factor `1 - 2/a^2`, periodic full-cycle multiplier
`cycleMult M k m`, positive `cycleNe` matching for every `T ≠ 0`, and harmonic-mean
non-determination. -/
theorem effective_size_inbreeding_moran_varying_n_distinct_pair (a0 a1 : A) (h01 : a0 ≠ a1)
    (M k : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) :
    (¬ ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidDistinct b) g = (1 - 1 / (b : ℝ)) * nonidDistinct a g) ∧
      (∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidDistinct b) g = (1 - 1 / (a : ℝ)) * nonidDistinct a g) ∧
      (∀ a : ℕ, 2 ≤ a → ∀ g : Fin a → A,
        moranOpE a (nonidDistinct a) g = (1 - 2 / (a : ℝ) ^ 2) * nonidDistinct a g) ∧
      (∀ g : Fin (M 0) → A,
        cycleE M k m (nonidDistinct (M m)) g = cycleMult M k m * nonidDistinct (M 0) g) ∧
      (∀ T : ℕ, T ≠ 0 → ∀ g : Fin (M 0) → A,
        0 < cycleNe (cycleMult M k m) T ∧
          (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
          cycleE M k m (nonidDistinct (M m)) g =
            (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidDistinct (M 0) g) := by
  refine ⟨?_, fun a b ha hb g => wf_nonidDistinct ha hb g,
    fun a ha g => moran_nonidDistinct ha g, fun g => cycle_nonidDistinct_mult hM m hper g,
    fun T hT g => inbreeding_moran_varying_distinct_pair_core hm hM hper hT g⟩
  intro h
  have := h 2 3 (le_refl 2) (by norm_num) ![a0, a1]
  have w := inbreeding_redraw_two_three_distinct_witness a0 a1 h01
  rw [w.1, w.2.1] at this
  norm_num at this

/-- Distinct-pair specialization to `T = cycleSteps k m = ∑ j < m, (k j + 1)` steps. -/
theorem effective_size_inbreeding_moran_varying_n_distinct_pair_steps (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) (cycleSteps k m) ∧
      (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m = cycleMult M k m ∧
      cycleE M k m (nonidDistinct (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m *
          nonidDistinct (M 0) g :=
  inbreeding_moran_varying_distinct_pair_core hm hM hper (cycleSteps_pos k hm) g

/-- Distinct-pair specialization to `T = m` stages. -/
theorem effective_size_inbreeding_moran_varying_n_distinct_pair_stages (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) m ∧
      (1 - 1 / cycleNe (cycleMult M k m) m) ^ m = cycleMult M k m ∧
      cycleE M k m (nonidDistinct (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) m) ^ m * nonidDistinct (M 0) g :=
  inbreeding_moran_varying_distinct_pair_core hm hM hper hm.ne' g

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55).
With-replacement convention (nonidentity `1 - hom`):
proves the offspring-size WF factor `1 - 1/b`, Moran factor `1 - 2/a^2`, exact
cycle multiplier `cycleMult M k m` (without periodicity), and positive `cycleNe`
matching for every `T ≠ 0`. -/
theorem effective_size_inbreeding_moran_varying_n_with_replacement (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) :
    (∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidRepl b) g = (1 - 1 / (b : ℝ)) * nonidRepl a g) ∧
      (∀ a : ℕ, 2 ≤ a → ∀ g : Fin a → A,
        moranOpE a (nonidRepl a) g = (1 - 2 / (a : ℝ) ^ 2) * nonidRepl a g) ∧
      (∀ g : Fin (M 0) → A,
        cycleE M k m (nonidRepl (M m)) g = cycleMult M k m * nonidRepl (M 0) g) ∧
      (∀ T : ℕ, T ≠ 0 → ∀ g : Fin (M 0) → A,
        0 < cycleNe (cycleMult M k m) T ∧
          (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
          cycleE M k m (nonidRepl (M m)) g =
            (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidRepl (M 0) g) :=
  ⟨fun _ _ ha hb g => wf_nonidRepl ha hb g, fun _ ha g => moran_nonidRepl ha g,
    fun g => cycle_nonidRepl hM m g,
    fun _ hT g => inbreeding_moran_varying_with_replacement_core hm hM hT g⟩

/-- With-replacement specialization to `T = cycleSteps k m = ∑ j < m, (k j + 1)` steps. -/
theorem effective_size_inbreeding_moran_varying_n_with_replacement_steps (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) (cycleSteps k m) ∧
      (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m = cycleMult M k m ∧
      cycleE M k m (nonidRepl (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m *
          nonidRepl (M 0) g :=
  inbreeding_moran_varying_with_replacement_core hm hM (cycleSteps_pos k hm) g

/-- With-replacement specialization to `T = m` stages. -/
theorem effective_size_inbreeding_moran_varying_n_with_replacement_stages (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) m ∧
      (1 - 1 / cycleNe (cycleMult M k m) m) ^ m = cycleMult M k m ∧
      cycleE M k m (nonidRepl (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) m) ^ m * nonidRepl (M 0) g :=
  inbreeding_moran_varying_with_replacement_core hm hM hm.ne' g

/-! ## Cannings model of varying size -/

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55); cannings1974, sec. 3.2, p. 269.
Cannings exchangeable specialization of the distinct-pair convention: includes the explicit
`CanningsModel` kernel identification `(moranModel (M j) h).countKernel = moran (M j) 1`
together with all distinct-pair per-step, cycle, and `cycleNe` identities. -/
theorem effective_size_inbreeding_cannings_varying_n_distinct_pair (a0 a1 : A) (h01 : a0 ≠ a1)
    (M k : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) :
    (∀ j (h : 0 < M j), (moranModel (M j) h).countKernel = moran (M j) 1) ∧
      (¬ ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidDistinct b) g = (1 - 1 / (b : ℝ)) * nonidDistinct a g) ∧
      (∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidDistinct b) g = (1 - 1 / (a : ℝ)) * nonidDistinct a g) ∧
      (∀ a : ℕ, 2 ≤ a → ∀ g : Fin a → A,
        moranOpE a (nonidDistinct a) g = (1 - 2 / (a : ℝ) ^ 2) * nonidDistinct a g) ∧
      (∀ g : Fin (M 0) → A,
        cycleE M k m (nonidDistinct (M m)) g = cycleMult M k m * nonidDistinct (M 0) g) ∧
      (∀ T : ℕ, T ≠ 0 → ∀ g : Fin (M 0) → A,
        0 < cycleNe (cycleMult M k m) T ∧
          (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
          cycleE M k m (nonidDistinct (M m)) g =
            (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidDistinct (M 0) g) :=
  ⟨fun j h => moranModel_countKernel (M j) h,
    effective_size_inbreeding_moran_varying_n_distinct_pair a0 a1 h01 M k m hm hM hper⟩

theorem effective_size_inbreeding_cannings_varying_n_distinct_pair_steps (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) (cycleSteps k m) ∧
      (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m = cycleMult M k m ∧
      cycleE M k m (nonidDistinct (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m *
          nonidDistinct (M 0) g :=
  effective_size_inbreeding_moran_varying_n_distinct_pair_steps M k m hm hM hper g

theorem effective_size_inbreeding_cannings_varying_n_distinct_pair_stages (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (hper : M m = M 0) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) m ∧
      (1 - 1 / cycleNe (cycleMult M k m) m) ^ m = cycleMult M k m ∧
      cycleE M k m (nonidDistinct (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) m) ^ m * nonidDistinct (M 0) g :=
  effective_size_inbreeding_moran_varying_n_distinct_pair_stages M k m hm hM hper g

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eqs. (VI-39)–(VI-44);
sec. VI.8, p. 273, eq. (VI-55); cannings1974, sec. 3.2, p. 269.
Cannings exchangeable specialization of the with-replacement convention. -/
theorem effective_size_inbreeding_cannings_varying_n_with_replacement (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) :
    (∀ j (h : 0 < M j), (moranModel (M j) h).countKernel = moran (M j) 1) ∧
      (∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ g : Fin a → A,
        wfOpE a b (nonidRepl b) g = (1 - 1 / (b : ℝ)) * nonidRepl a g) ∧
      (∀ a : ℕ, 2 ≤ a → ∀ g : Fin a → A,
        moranOpE a (nonidRepl a) g = (1 - 2 / (a : ℝ) ^ 2) * nonidRepl a g) ∧
      (∀ g : Fin (M 0) → A,
        cycleE M k m (nonidRepl (M m)) g = cycleMult M k m * nonidRepl (M 0) g) ∧
      (∀ T : ℕ, T ≠ 0 → ∀ g : Fin (M 0) → A,
        0 < cycleNe (cycleMult M k m) T ∧
          (1 - 1 / cycleNe (cycleMult M k m) T) ^ T = cycleMult M k m ∧
          cycleE M k m (nonidRepl (M m)) g =
            (1 - 1 / cycleNe (cycleMult M k m) T) ^ T * nonidRepl (M 0) g) :=
  ⟨fun j h => moranModel_countKernel (M j) h,
    effective_size_inbreeding_moran_varying_n_with_replacement M k m hm hM⟩

theorem effective_size_inbreeding_cannings_varying_n_with_replacement_steps (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) (cycleSteps k m) ∧
      (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m = cycleMult M k m ∧
      cycleE M k m (nonidRepl (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ cycleSteps k m *
          nonidRepl (M 0) g :=
  effective_size_inbreeding_moran_varying_n_with_replacement_steps M k m hm hM g

theorem effective_size_inbreeding_cannings_varying_n_with_replacement_stages (M k : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hM : ∀ j, 2 ≤ M j) (g : Fin (M 0) → A) :
    0 < cycleNe (cycleMult M k m) m ∧
      (1 - 1 / cycleNe (cycleMult M k m) m) ^ m = cycleMult M k m ∧
      cycleE M k m (nonidRepl (M m)) g =
        (1 - 1 / cycleNe (cycleMult M k m) m) ^ m * nonidRepl (M 0) g :=
  effective_size_inbreeding_moran_varying_n_with_replacement_stages M k m hm hM g

end Rhone.Coalescent.PeriodicMoranVaryingInbreeding
