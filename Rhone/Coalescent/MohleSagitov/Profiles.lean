/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.MomentLimits
public import Mathlib.Data.Finsupp.BigOperators

/-! # Exact finitely supported Cannings parent profiles -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

def finiteProfileVector (k : ℕ →₀ ℕ) (N : ℕ) : Fin N → ℕ := fun p => k p.val

def finiteProfileSupport (k : ℕ →₀ ℕ) (N : ℕ) : Finset (Fin N) :=
  univ.filter (fun p => k p.val ≠ 0)

def profileSupportEquiv (k : ℕ →₀ ℕ) {N : ℕ} (hfit : ∀ i ∈ k.support, i < N) :
    k.support ≃ finiteProfileSupport k N where
  toFun i := ⟨⟨i.val, hfit i.val i.property⟩,
    mem_filter.mpr ⟨mem_univ _, Finsupp.mem_support_iff.mp i.property⟩⟩
  invFun p := ⟨p.val.val, Finsupp.mem_support_iff.mpr (mem_filter.mp p.property).2⟩
  left_inv i := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; apply Fin.ext; rfl

theorem sum_finiteProfileVector (k : ℕ →₀ ℕ) {N : ℕ}
    (hfit : ∀ i ∈ k.support, i < N) :
    ∑ p, finiteProfileVector k N p = k.sum (fun _ v => v) := by
  have hs : ∑ p ∈ finiteProfileSupport k N, finiteProfileVector k N p =
      ∑ i ∈ k.support, k i := by
    rw [← sum_coe_sort (finiteProfileSupport k N) (finiteProfileVector k N),
      ← sum_coe_sort k.support (fun i => k i)]
    exact Fintype.sum_equiv (profileSupportEquiv k hfit).symm
      (fun p => finiteProfileVector k N p) (fun i => k i) (fun _ => rfl)
  have hz : ∑ p ∈ finiteProfileSupport k N, finiteProfileVector k N p =
      ∑ p : Fin N, finiteProfileVector k N p := by
    apply sum_subset (subset_univ _)
    intro p _ hp
    exact not_not.mp (fun hn => hp (mem_filter.mpr ⟨mem_univ p, hn⟩))
  exact hz.symm.trans hs

theorem finiteProfileVector_add_single (k : ℕ →₀ ℕ) {N i : ℕ} (hi : i < N) :
    finiteProfileVector (k + Finsupp.single i 1) N =
      Function.update (finiteProfileVector k N) ⟨i, hi⟩ (k i + 1) := by
  funext p
  by_cases hp : p.val = i
  · have he : p = ⟨i, hi⟩ := Fin.ext hp
    subst p
    simp [finiteProfileVector]
  · have he : p ≠ ⟨i, hi⟩ := fun h => hp (congrArg Fin.val h)
    simp [finiteProfileVector, hp, he]

theorem finiteProfileSupport_add_single (k : ℕ →₀ ℕ) {N i : ℕ} (hi : i < N) :
    finiteProfileSupport (k + Finsupp.single i 1) N =
      insert ⟨i, hi⟩ (finiteProfileSupport k N) := by
  ext p
  by_cases hp : p.val = i
  · have he : p = ⟨i, hi⟩ := Fin.ext hp
    subst p
    simp [finiteProfileSupport]
  · have he : p ≠ ⟨i, hi⟩ := fun h => hp (congrArg Fin.val h)
    have hpi : i ≠ p.val := Ne.symm hp
    simp [finiteProfileSupport, Finsupp.single_apply, hpi, he]

theorem card_finiteProfileSupport (k : ℕ →₀ ℕ) {N : ℕ}
    (hfit : ∀ i ∈ k.support, i < N) : (finiteProfileSupport k N).card = k.support.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (profileSupportEquiv k hfit)).symm

theorem profileSupport_card_le_sum (k : ℕ →₀ ℕ) :
    k.support.card ≤ k.sum (fun _ v => v) := by
  have hs : (∑ _i ∈ k.support, (1 : ℕ)) ≤ ∑ i ∈ k.support, k i := by
    apply sum_le_sum
    intro i hi
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  simpa only [sum_const, smul_eq_mul, mul_one, Finsupp.sum] using hs

theorem eventually_profile_fits (k : ℕ →₀ ℕ) :
    ∀ᶠ N in atTop, ∀ i ∈ k.support, i < N := by
  filter_upwards [eventually_gt_atTop (k.support.sup id)] with N hN i hi
  exact (Finset.le_sup (f := id) hi).trans_lt hN

theorem profileSupport_card_le_population (k : ℕ →₀ ℕ) {N : ℕ}
    (hfit : ∀ i ∈ k.support, i < N) : k.support.card ≤ N := by
  have hc := Finset.card_le_univ (s := finiteProfileSupport k N)
  simpa only [card_finiteProfileSupport k hfit, Fintype.card_fin] using hc

noncomputable def profileSizes (k : ℕ →₀ ℕ) : Fin k.support.card → ℕ :=
  fun i => k ((k.support.equivFin).symm i)

theorem sum_profileSizes (k : ℕ →₀ ℕ) :
    ∑ i, profileSizes k i = k.sum (fun _ v => v) := by
  have hs := Fintype.sum_equiv k.support.equivFin.symm
    (profileSizes k) (fun i => k i) (fun _ => rfl)
  rw [sum_coe_sort] at hs
  exact hs

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem profileSizes_ge_two_of_central (k : ℕ →₀ ℕ) (hk : ∀ i, k i ≠ 1) :
    ∀ i, 2 ≤ profileSizes k i := by
  intro i
  have hp := Finsupp.mem_support_iff.mp ((k.support.equivFin).symm i).property
  have hn := hk ((k.support.equivFin).symm i)
  unfold profileSizes
  omega

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def profileSamplingWeight (k : ℕ →₀ ℕ) : ℝ :=
  M.shapeSamplingWeight (finiteProfileSupport k N) (finiteProfileVector k N)

theorem profileSamplingWeight_add_single_of_mem (k : ℕ →₀ ℕ) {i : ℕ}
    (hi : i ∈ k.support) (hiN : i < N) :
    M.profileSamplingWeight (k + Finsupp.single i 1) =
      M.shapeSamplingWeight (finiteProfileSupport k N)
        (Function.update (finiteProfileVector k N) ⟨i, hiN⟩ (k i + 1)) := by
  have hp : (⟨i, hiN⟩ : Fin N) ∈ finiteProfileSupport k N :=
    mem_filter.mpr ⟨mem_univ _, Finsupp.mem_support_iff.mp hi⟩
  unfold profileSamplingWeight
  rw [finiteProfileSupport_add_single k hiN, insert_eq_of_mem hp,
    finiteProfileVector_add_single k hiN]

theorem profileSamplingWeight_recursion (k : ℕ →₀ ℕ) (a : ℕ) (ha : k a = 0)
    (hfit : ∀ i ∈ k.support, i < N) (haN : a < N)
    (hsize : k.sum (fun _ v => v) < N) :
    M.profileSamplingWeight k =
      (∑ i ∈ k.support, M.profileSamplingWeight (k + Finsupp.single i 1)) +
        M.profileSamplingWeight (k + Finsupp.single a 1) := by
  have hz (p : Fin N) (hp : p ∉ finiteProfileSupport k N) :
      finiteProfileVector k N p = 0 := by
    exact not_not.mp (fun hn => hp (mem_filter.mpr ⟨mem_univ p, hn⟩))
  have hq : (⟨a, haN⟩ : Fin N) ∉ finiteProfileSupport k N := by
    simp [finiteProfileSupport, ha]
  have hs : (∑ i ∈ k.support, M.profileSamplingWeight (k + Finsupp.single i 1)) =
      ∑ p ∈ finiteProfileSupport k N, M.shapeSamplingWeight (finiteProfileSupport k N)
        (Function.update (finiteProfileVector k N) p (finiteProfileVector k N p + 1)) := by
    rw [← sum_coe_sort k.support (fun i => M.profileSamplingWeight (k + Finsupp.single i 1)),
      ← sum_coe_sort (finiteProfileSupport k N) (fun p =>
        M.shapeSamplingWeight (finiteProfileSupport k N)
          (Function.update (finiteProfileVector k N) p (finiteProfileVector k N p + 1)))]
    exact Fintype.sum_equiv (profileSupportEquiv k hfit)
      (fun i => M.profileSamplingWeight (k + Finsupp.single i.val 1))
      (fun p => M.shapeSamplingWeight (finiteProfileSupport k N)
        (Function.update (finiteProfileVector k N) p.val (finiteProfileVector k N p.val + 1)))
      (fun i => M.profileSamplingWeight_add_single_of_mem k i.property (hfit i.val i.property))
  rw [hs]
  have hk : ∑ p, finiteProfileVector k N p < N := by
    rw [sum_finiteProfileVector k hfit]
    exact hsize
  have ht := M.shapeSamplingWeight_recursion
    (finiteProfileSupport k N) (finiteProfileVector k N) hk ⟨a, haN⟩ hq hz
  simpa only [profileSamplingWeight, finiteProfileSupport_add_single k haN,
    finiteProfileVector_add_single k haN, finiteProfileVector] using ht

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem profileFactorialMoment_eq_injection (k : ℕ →₀ ℕ)
    (hfit : ∀ i ∈ k.support, i < N) (e : k.support ↪ Fin N) :
    M.labelledFactorialMoment (finiteProfileVector k N) =
      ∑ ω, M.w ω * ∏ i : k.support, ((M.ν ω (e i)).descFactorial (k i) : ℝ) := by
  have hz (p : Fin N) (hp : p ∉ finiteProfileSupport k N) :
      finiteProfileVector k N p = 0 := by
    exact not_not.mp (fun hn => hp (mem_filter.mpr ⟨mem_univ p, hn⟩))
  rw [M.labelledFactorialMoment_eq_injection (finiteProfileSupport k N)
    (finiteProfileVector k N) hz ((profileSupportEquiv k hfit).symm.toEmbedding.trans e)]
  apply sum_congr rfl
  intro ω _
  apply congrArg (fun t => M.w ω * t)
  exact Fintype.prod_equiv (profileSupportEquiv k hfit).symm
    (fun p => ((M.ν ω (e ((profileSupportEquiv k hfit).symm p))).descFactorial
      (finiteProfileVector k N p) : ℝ))
    (fun i => ((M.ν ω (e i)).descFactorial (k i) : ℝ)) (fun _ => rfl)

theorem eventually_profileSamplingWeight_recursion
    {Ξ : ℕ → Type*} [∀ n, Fintype (Ξ n)] (A : ∀ n, CanningsModel n (Ξ n))
    (k : ℕ →₀ ℕ) (a : ℕ) (ha : k a = 0) :
    ∀ᶠ n in atTop, (A n).profileSamplingWeight k =
      (∑ i ∈ k.support, (A n).profileSamplingWeight (k + Finsupp.single i 1)) +
        (A n).profileSamplingWeight (k + Finsupp.single a 1) := by
  filter_upwards [eventually_profile_fits k, eventually_gt_atTop a,
    eventually_gt_atTop (k.sum (fun _ v => v))] with n hfit haN hsize
  exact (A n).profileSamplingWeight_recursion k a ha hfit haN hsize

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_profileSamplingWeight_div_of_normalizedMoment
    {Ξ : ℕ → Type*} [∀ n, Fintype (Ξ n)] (A : ∀ n, CanningsModel n (Ξ n))
    (k : ℕ →₀ ℕ) (c : ℕ → ℝ) (L : ℝ)
    (hE : Tendsto (fun n => (A n).labelledFactorialMoment (finiteProfileVector k n) /
      (c n * (n : ℝ) ^ (k.sum (fun _ v => v) - k.support.card))) atTop (𝓝 L)) :
    Tendsto (fun n => (A n).profileSamplingWeight k / c n) atTop (𝓝 L) := by
  apply tendsto_transition_div_of_normalizedFactorialMoment (profileSupport_card_le_sum k)
    (fun n => (A n).profileSamplingWeight k)
    (fun n => (A n).labelledFactorialMoment (finiteProfileVector k n)) c L _ hE
  filter_upwards [eventually_profile_fits k] with n hfit
  simp only [profileSamplingWeight, shapeSamplingWeight, labelledSamplingWeight,
    sum_finiteProfileVector k hfit, card_finiteProfileSupport k hfit, mul_div_assoc]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
noncomputable def canonicalFactorialMoment {r : ℕ} (b : Fin r → ℕ) : ℝ :=
  if h : r ≤ N then
    ∑ ω, M.w ω * ∏ i : Fin r, ((M.ν ω (Fin.castLE h i)).descFactorial (b i) : ℝ)
  else 0

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem profileFactorialMoment_eq_canonical (k : ℕ →₀ ℕ)
    (hfit : ∀ i ∈ k.support, i < N) :
    M.labelledFactorialMoment (finiteProfileVector k N) =
      M.canonicalFactorialMoment (profileSizes k) := by
  have hr := profileSupport_card_le_population k hfit
  rw [canonicalFactorialMoment, dite_eq_left hr]
  rw [M.profileFactorialMoment_eq_injection k hfit
    (k.support.equivFin.toEmbedding.trans (Fin.castLEEmb hr))]
  apply sum_congr rfl
  intro ω _
  apply congrArg (fun t => M.w ω * t)
  exact Fintype.prod_equiv k.support.equivFin
    (fun i => ((M.ν ω (Fin.castLE hr (k.support.equivFin i))).descFactorial (k i) : ℝ))
    (fun i => ((M.ν ω (Fin.castLE hr i)).descFactorial (profileSizes k i) : ℝ))
    (fun i => by simp only [profileSizes, Equiv.symm_apply_apply])

end Rhone.MarkovChain.CanningsModel
