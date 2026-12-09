/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyLimit
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim
public import Rhone.LinearAlgebra.MatrixPowerLimitSequence

/-! # Finite-dimensional distributions of the genealogy of the Wright–Fisher model -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology Rhone.MarkovChain

section Sequence

variable {Ω : ℕ → Type*} [∀ m, Fintype (Ω m)] (N : ℕ → ℕ) (M : ∀ m, CanningsModel (N m) (Ω m))
variable (α : Type*) [Fintype α] [DecidableEq α]

/-- Source: mohle_sagitov2001, pp. 1549–1551, eq. (5)–(9), Thm 2.1. -/
theorem mohle_limit_sequence (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop)
    (hd : Tendsto (fun m => (M m).tripleCoalProb / (M m).pairCoalProb) atTop (𝓝 0))
    (hc : ∀ᶠ m in atTop, 0 < (M m).pairCoalProb) {n : ℕ → ℕ} {t : ℝ}
    (hn : Tendsto (fun m => (n m : ℝ) * (M m).pairCoalProb) atTop (𝓝 t))
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m => ((M m).ancestralMatrix α ^ n m) π σ) atTop
      (𝓝 ((partitionChain α).semigroup t π σ)) :=
  Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto_matrix_apply
    (A := fun m => (M m).ancestralMatrix α)
    (c := fun m => (M m).pairCoalProb) (Q := partitionQ) hc
    (pairCoalProb_tendsto_zero N M hN hd) (fun x y => mohle_expansion N M α hN hd x y) hn π σ

end Sequence

private theorem tendsto_floor_mul_div {K : ℕ → ℕ} (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => (⌊t * K m⌋₊ : ℝ) / K m) atTop (𝓝 t) := by
  have hinv : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) :=
    hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hlow : Tendsto (fun m => t - 1 / (K m : ℝ)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hK.eventually_gt_atTop 0] with m hm
    have h := Nat.lt_floor_add_one (t * K m)
    have hm' : (K m : ℝ) ≠ 0 := hm.ne'
    rw [show t - 1 / (K m : ℝ) = (t * K m - 1) / K m by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · filter_upwards [hK.eventually_gt_atTop 0] with m hm
    rw [div_le_iff₀ hm]
    exact Nat.floor_le (mul_nonneg ht hm.le)

theorem wfModel_genealogy_fdd (K : ℕ → ℕ) (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finpartition (univ : Finset α))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset α))]
    (hKc : ∀ m, Fintype.card α ≤ K m) {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t)
    (h0 : ∀ i, 0 ≤ t i) (π : Finpartition (univ : Finset α))
    (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun m : ℕ => ((((wfModel (K m)).ancestralChain α (hKc m)).pathLaw π).map
        fun (ω : ℕ → Finpartition (univ : Finset α)) (i : Fin k) => ω ⌊t i * (K m : ℝ)⌋₊) {y})
      atTop (𝓝 ((partitionChain α).fdd π t {y})) := by
  classical
  have hev : ∀ᶠ m in atTop, (3 : ℝ) ≤ K m := hK.eventually_ge_atTop 3
  have hpair : ∀ᶠ m in atTop, (wfModel (K m)).pairCoalProb = 1 / (K m : ℝ) := by
    filter_upwards [hev] with m hm
    have h3 : 3 ≤ K m := by exact_mod_cast hm
    exact wfModel_pairCoalProb (K m) (by omega)
  have hd : Tendsto (fun m => (wfModel (K m)).tripleCoalProb / (wfModel (K m)).pairCoalProb)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) :=
      hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
    refine hinv.congr' ?_
    filter_upwards [hev, hpair] with m hm hp
    rw [hp, wfModel_tripleCoalProb (K m) (by exact_mod_cast hm)]
    have : (K m : ℝ) ≠ 0 := by linarith
    field_simp
  have hc : ∀ᶠ m in atTop, 0 < (wfModel (K m)).pairCoalProb := by
    filter_upwards [hev, hpair] with m hm hp
    rw [hp]
    have : (0 : ℝ) < K m := by linarith
    positivity
  set n : ℕ → Fin k → ℕ := fun m i => ⌊t i * (K m : ℝ)⌋₊ with hn
  have hmono : ∀ m, Monotone (n m) := fun m i j hij =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (ht hij) (Nat.cast_nonneg _))
  have hcons : ∀ m, (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) =
      fun j => ⌊(Fin.cons 0 t : Fin (k + 1) → ℝ) j * (K m : ℝ)⌋₊ := by
    intro m
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [hn]
  have hcons0 : ∀ j : Fin (k + 1), 0 ≤ (Fin.cons 0 t : Fin (k + 1) → ℝ) j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simpa using h0 i
  have hreal : Tendsto (fun m : ℕ => chainProd (fun i => ((wfModel (K m)).ancestralChain α
      (hKc m)).stepN (n m i - (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) i.castSucc)) π y)
      atTop (𝓝 ((partitionChain α).fddMass π t y)) := by
    unfold chainProd RateChain.fddMass
    refine tendsto_finsetProd _ fun i _ => ?_
    set s : ℝ := (Fin.cons 0 t : Fin (k + 1) → ℝ) i.castSucc with hs
    have hsle : 0 ≤ t i - s := RateChain.fdd_increment_nonneg ht h0 i
    have hs0 : 0 ≤ s := hcons0 _
    have hnum : ∀ m, ((n m i - (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) i.castSucc : ℕ) : ℝ) =
        (⌊t i * K m⌋₊ : ℝ) - ⌊s * K m⌋₊ := by
      intro m
      have h1 : (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) i.castSucc = ⌊s * K m⌋₊ := by
        rw [hcons m]
      rw [h1, Nat.cast_sub]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hlim := mohle_limit_sequence (fun m => K m) (fun m => wfModel (K m)) α hK hd hc
      (n := fun m => n m i - (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) i.castSucc) (t := t i - s)
      (by
        refine ((tendsto_floor_mul_div hK (h0 i)).sub (tendsto_floor_mul_div hK hs0)).congr' ?_
        filter_upwards [hpair, hK.eventually_gt_atTop 0] with m hp hm
        rw [hp, hnum m]
        have : (K m : ℝ) ≠ 0 := hm.ne'
        field_simp)
      ((Fin.cons π y : Fin (k + 1) → Finpartition (univ : Finset α)) i.castSucc) (y i)
    exact hlim
  have hmeas : ∀ m, (((wfModel (K m)).ancestralChain α (hKc m)).pathLaw π).map
      (fun (ω : ℕ → Finpartition (univ : Finset α)) (i : Fin k) => ω (n m i)) {y} =
      ENNReal.ofReal (chainProd (fun i => ((wfModel (K m)).ancestralChain α
        (hKc m)).stepN (n m i - (Fin.cons 0 (n m) : Fin (k + 1) → ℕ) i.castSucc)) π y) :=
    fun m => FinChain.pathLaw_map_fdd_singleton _ (n m) (hmono m) π y
  rw [RateChain.fdd_apply_singleton]
  exact (ENNReal.tendsto_ofReal hreal).congr fun m => (hmeas m).symm

/-- Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48. -/
theorem wf_haploid_neutral_genealogy_fdd (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finpartition (univ : Finset α))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset α))] {k : ℕ} (t : Fin k → ℝ)
    (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) (π : Finpartition (univ : Finset α))
    (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun m : ℕ => ((((wfModel (m + Fintype.card α)).ancestralChain α
        (Nat.le_add_left _ _)).pathLaw π).map
        fun (ω : ℕ → Finpartition (univ : Finset α)) (i : Fin k) =>
          ω ⌊t i * ((m + Fintype.card α : ℕ) : ℝ)⌋₊) {y})
      atTop (𝓝 ((partitionChain α).fdd π t {y})) :=
  wfModel_genealogy_fdd (fun m => m + Fintype.card α)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)) α
    (fun _ => Nat.le_add_left _ _) t ht h0 π y

/-- Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48; ewens2004, sec. 3.2. -/
theorem wf_diploid_neutral_genealogy_fdd (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finpartition (univ : Finset α))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset α))] {k : ℕ} (t : Fin k → ℝ)
    (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) (π : Finpartition (univ : Finset α))
    (y : Fin k → Finpartition (univ : Finset α)) :
    (∀ N : ℕ, (wfModel (2 * N)).countKernel = wfDiploid N) ∧
    Tendsto (fun m : ℕ => ((((wfModel (2 * (m + Fintype.card α))).ancestralChain α
        (by omega)).pathLaw π).map
        fun (ω : ℕ → Finpartition (univ : Finset α)) (i : Fin k) =>
          ω ⌊t i * ((2 * (m + Fintype.card α) : ℕ) : ℝ)⌋₊) {y})
      atTop (𝓝 ((partitionChain α).fdd π t {y})) :=
  ⟨fun N => wfModel_countKernel (2 * N),
    wfModel_genealogy_fdd (fun m => 2 * (m + Fintype.card α))
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id))
      α (fun m => by omega) t ht h0 π y⟩

end Rhone.Coalescent
