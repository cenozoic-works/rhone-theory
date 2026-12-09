/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteBolthausenSznitman
public import Rhone.Coalescent.Lambda.InfiniteLambdaRepeatedTimes

/-! # Coarsening and finite-dimensional laws of the infinite Lambda process -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem finiteChain_semigroup_eq_zero_of_not_le {S : Type*} [Fintype S] [DecidableEq S]
    [PartialOrder S] (R : RateChain S)
    (hR : ∀ x y, ¬x ≤ y → R.Q x y = 0) (t : ℝ) (x y : S) (hxy : ¬x ≤ y) :
    R.semigroup t x y = 0 := by
  classical
  let b : S → ℕ := fun z => if x ≤ z then 1 else 0
  have hb : Matrix.BlockTriangular (t • R.Q) b := by
    intro i j hji
    by_cases hi : x ≤ i <;> by_cases hj : x ≤ j <;> simp only [b, hi, hj, ↓reduceIte] at hji
    · exact (Nat.lt_irrefl _ hji).elim
    · rw [Matrix.smul_apply, smul_eq_mul, hR i j (fun hij => hj (hi.trans hij)), mul_zero]
    · exact (Nat.not_lt_zero _ hji).elim
    · exact (Nat.lt_irrefl _ hji).elim
  exact hb.exp (show b y < b x by simp [b, hxy])

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem lambdaPartitionQ_eq_zero_of_not_le {α : Type*} [Fintype α] [DecidableEq α]
    (Λ : Measure ℝ) (π σ : Finpartition (univ : Finset α)) (hπσ : ¬π ≤ σ) :
    lambdaPartitionQ Λ π σ = 0 := by
  have hne : σ ≠ π := fun h => hπσ (h ▸ le_rfl)
  rw [lambdaPartitionQ, ite_eq_right hne, sub_zero]
  apply Finset.sum_eq_zero
  intro s _
  have hs : mergeBlocks π s ≠ σ := fun h => hπσ (h ▸ le_mergeBlocks π s)
  simp only [ite_eq_right hs]

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem lambdaPartitionChain_semigroup_eq_zero_of_not_le {α : Type*}
    [Fintype α] [DecidableEq α] (Λ : Measure ℝ) (t : ℝ)
    (π σ : Finpartition (univ : Finset α)) (hπσ : ¬π ≤ σ) :
    (lambdaPartitionChain α Λ).semigroup t π σ = 0 :=
  finiteChain_semigroup_eq_zero_of_not_le (lambdaPartitionChain α Λ)
    (lambdaPartitionQ_eq_zero_of_not_le Λ) t π σ hπσ

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_hasFDD {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (n : ℕ) :
    (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (infiniteLambdaProcessLaw hΛ)
      (fun t p => finitePartitionOfSetoid (restrictInf n (p t))) := by
  apply finiteChain_hasFDD_of_fddFinset
  · intro t
    exact (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  · exact fun T => infiniteLambdaProcessLaw_finiteTimeSample hΛ T n

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_hasFDD_sampling {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) {n : ℕ} (e : Fin n ↪ ℕ) :
    (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (infiniteLambdaProcessLaw hΛ)
      (fun t p => finitePartitionOfSetoid (Setoid.comap e (p t))) := by
  obtain ⟨N, f, hf⟩ : ∃ (N : ℕ) (f : Fin n ↪ Fin N), ∀ i, (f i).val = e i := by
    let N := Finset.univ.sup fun i : Fin n => e i + 1
    have hN (i : Fin n) : e i < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun i : Fin n => e i + 1) (Finset.mem_univ i))
    exact ⟨N, ⟨fun i => ⟨e i, hN i⟩, fun i j h => e.injective (congrArg Fin.val h)⟩,
      fun _ => rfl⟩
  have h := lambdaPartitionChain_hasFDD_restrictAlong hΛ f
    (infiniteLambdaProcessLaw_hasFDD hΛ N)
  rw [restrictAlong_bot f.injective] at h
  convert h using 1
  funext t p
  rw [finitePartitionOfSetoid_restrictAlong]
  congr 1
  apply Setoid.ext
  intro i j
  change (p t).r (e i) (e j) ↔ (p t).r (f i).val (f j).val
  rw [hf, hf]

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_hasFDD (n : ℕ) :
    (bolthausenSznitmanChain (Fin n)).HasFDD ⊥ infiniteBolthausenSznitmanLaw
      (fun t p => finitePartitionOfSetoid (restrictInf n (p t))) :=
  infiniteLambdaProcessLaw_hasFDD volume_restrict_Icc_ne_top n

theorem finiteChain_hasFDD_map_eval {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω]
    {R : RateChain S} {x : S} {P : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hX : R.HasFDD x P X) (t : ℝ≥0) :
    P.map (X t) = (R.semigroupChain t t.coe_nonneg).kernel x := by
  have heval : (R.fdd x (fun _ : Fin 1 => (t : ℝ))).map (fun y => y 0) =
      (R.semigroupChain t t.coe_nonneg).kernel x := by
    apply Measure.ext_of_singleton
    intro z
    have he : (fun y : Fin 1 → S => y 0) ⁻¹' {z} = {fun _ : Fin 1 => z} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => funext fun i => by simpa only [Fin.fin_one_eq_zero i] using h,
        fun h => congrFun h 0⟩
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton z), he,
      RateChain.fdd_apply_singleton, FinChain.kernel_apply_singleton, RateChain.fddMass_one]
    rfl
  have h := congrArg (fun ν : Measure (Fin 1 → S) => ν.map (fun y => y 0))
    (hX.map_fdd 1 (fun _ => t) (fun _ _ _ => le_rfl))
  rw [Measure.map_map (measurable_pi_apply 0)
    (measurable_pi_iff.2 fun _ => hX.measurable t), heval] at h
  exact h

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_finiteKernel {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) (n : ℕ) :
    (infiniteLambdaProcessLaw hΛ).map
      (fun p => finitePartitionOfSetoid (restrictInf n (p t))) =
      ((lambdaPartitionChain (Fin n) Λ).semigroupChain t t.coe_nonneg).kernel ⊥ :=
  finiteChain_hasFDD_map_eval (infiniteLambdaProcessLaw_hasFDD hΛ n) t

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteKingmanProcessLaw_blockCount (t : ℝ≥0) (n : ℕ) :
    (infiniteLambdaProcessLaw (Λ := Measure.dirac 0) (measure_ne_top _ _)).map
      (fun p => (blockCount (finitePartitionOfSetoid (restrictInf n (p t))) : ℕ)) =
      (((blockChain n).semigroupChain t t.coe_nonneg).kernel (Fin.last n)).map Fin.val := by
  have hchain : lambdaPartitionChain (Fin n) (Measure.dirac 0) = partitionChain (Fin n) := by
    have hQ := lambdaPartitionChain_dirac_zero (α := Fin n)
    cases hR : lambdaPartitionChain (Fin n) (Measure.dirac 0)
    cases hD : partitionChain (Fin n)
    congr
    simpa only [hR, hD] using hQ
  have h := congrArg (fun ν => ν.map blockCount)
    (infiniteLambdaProcessLaw_finiteKernel (Λ := Measure.dirac 0) (measure_ne_top _ _) t n)
  have hm : Measurable (fun p : ℝ≥0 → EInf =>
      finitePartitionOfSetoid (restrictInf n (p t))) :=
    (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  rw [Measure.map_map (Measurable.of_discrete (f := blockCount)) hm, hchain,
    (partitionChain_lumps (α := Fin n)).map_semigroupChain_kernel,
    blockCount_bot] at h
  have h' := congrArg (fun ν : Measure (Fin (Fintype.card (Fin n) + 1)) => ν.map Fin.val) h
  rw [Measure.map_map (Measurable.of_discrete (f := Fin.val))
    ((Measurable.of_discrete (f := blockCount)).comp hm)] at h'
  convert h' using 1
  · rfl
  · exact congrArg (fun k : ℕ =>
      (((blockChain k).semigroupChain t t.coe_nonneg).kernel (Fin.last k)).map Fin.val)
      (Fintype.card_fin n).symm

theorem finiteChain_hasFDD_ae_le {S Ω : Type*} [Fintype S] [DecidableEq S]
    [PartialOrder S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω]
    {R : RateChain S} {x : S} {P : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hR : ∀ a b, ¬a ≤ b → R.Q a b = 0) (hX : R.HasFDD x P X)
    (s t : ℝ≥0) (hst : s ≤ t) : ∀ᵐ ω ∂P, X s ω ≤ X t ω := by
  let times : Fin 2 → ℝ≥0 := Fin.cons s (fun _ => t)
  have ht : Monotone times := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    exact hst
  have hfd : ∀ᵐ y ∂R.fdd x (fun i => (times i : ℝ)), y 0 ≤ y 1 := by
    apply ae_iff_of_countable.mpr
    intro y hy
    by_contra hnot
    apply hy
    rw [RateChain.fdd_apply_singleton]
    have hm : R.fddMass x (fun i => (times i : ℝ)) y = 0 := by
      rw [RateChain.fddMass_succ, RateChain.fddMass_one]
      change R.semigroup s x (y 0) * R.semigroup ((t : ℝ) - s) (y 0) (y 1) = 0
      rw [finiteChain_semigroup_eq_zero_of_not_le R hR _ _ _ hnot, mul_zero]
    rw [hm, ENNReal.ofReal_zero]
  rw [← hX.map_fdd 2 times ht] at hfd
  have hm : Measurable (fun ω i => X (times i) ω) :=
    measurable_pi_iff.2 fun i => hX.measurable _
  have hs : MeasurableSet {y : Fin 2 → S | y 0 ≤ y 1} := MeasurableSet.of_discrete
  exact (ae_map_iff hm.aemeasurable hs).mp hfd

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_finite_ae_le {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂infiniteLambdaProcessLaw hΛ,
      finitePartitionOfSetoid (restrictInf n (p s)) ≤
        finitePartitionOfSetoid (restrictInf n (p t)) :=
  finiteChain_hasFDD_ae_le (lambdaPartitionQ_eq_zero_of_not_le Λ)
    (infiniteLambdaProcessLaw_hasFDD hΛ n) s t hst

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_ae_le {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂infiniteLambdaProcessLaw hΛ, p s ≤ p t := by
  have h : ∀ᵐ p ∂infiniteLambdaProcessLaw hΛ,
      ∀ n, finitePartitionOfSetoid (restrictInf n (p s)) ≤
        finitePartitionOfSetoid (restrictInf n (p t)) :=
    ae_all_iff.mpr fun n => infiniteLambdaProcessLaw_finite_ae_le hΛ n s t hst
  filter_upwards [h] with p hp
  intro i j hij
  let n := max i j + 1
  let a : Fin n := ⟨i, by dsimp [n]; omega⟩
  let b : Fin n := ⟨j, by dsimp [n]; omega⟩
  have hpart : b ∈ (finitePartitionOfSetoid (restrictInf n (p s))).part a :=
    (finitePartitionOfSetoid_mem_part _ a b).mpr hij
  have htpart : b ∈ (finitePartitionOfSetoid (restrictInf n (p t))).part a := by
    have hblock := hp n
    obtain ⟨B, hB, hsub⟩ := hblock
      ((finitePartitionOfSetoid (restrictInf n (p s))).part_mem.mpr (Finset.mem_univ a))
    have haB : a ∈ B := hsub
      ((finitePartitionOfSetoid (restrictInf n (p s))).mem_part (Finset.mem_univ a))
    have hBa : (finitePartitionOfSetoid (restrictInf n (p t))).part a = B :=
      (finitePartitionOfSetoid (restrictInf n (p t))).part_eq_of_mem hB haB
    rw [hBa]
    exact hsub hpart
  exact (finitePartitionOfSetoid_mem_part _ a b).mp htpart

end Rhone.Coalescent
