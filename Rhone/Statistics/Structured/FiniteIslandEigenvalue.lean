/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.FiniteIslandPairSpectrum
public import Rhone.Coalescent.IdentityByDescent.WrightFisherIslandFounderIbd
public import Rhone.Coalescent.Structured.StructuredMoranIbd
public import Rhone.Coalescent.Structured.IslandTaggedParentNonidentifiability

/-! # Eigenvalue effective size of finite symmetric-island models

Eigenvalue effective size for four finite island models:

1. Haploid Wright–Fisher island: backward migration
   `m = M / (2 C)`, local coalescent unit `C` generations.
2. Diploid Wright–Fisher island: `C = 2 N` gene
   copies per deme, `m = M / (4 N)`, diploid eigenvalue effective size
   `1 / (2 (1 - ρ))` divided by `N`.
3. Moran island: one birth-death event per step,
   `m = M / C`, local coalescent unit `n C² / 2` events.
4. Exchangeable Cannings island: activated
   permutation/Wright–Fisher mixture with activation probability `p ∈ (0, 1]`,
   local coalescent unit `C / p` generations, together with the general and
   concrete `n = 2, C = 2` census-scaling obstruction showing why the local
   coalescent clock must be fixed alongside census size.
-/

@[expose] public section

namespace Rhone.Statistics.FiniteIslandEigenvalue

open Filter Finset Matrix Rhone.MarkovChain Rhone.MarkovChain.EffectiveSpectrum
open Rhone.MarkovChain.StructuredIbd Rhone.Statistics.IslandSourceNormalizedEffectiveSize
open Rhone.Statistics.FiniteIslandPairSpectrum Rhone.Coalescent
open scoped Topology

/-- Constant deme-size profile with `C` copies in each of `k + 2` demes. -/
abbrev ConstSizes (k C : ℕ) : Fin (k + 2) → ℕ := fun _ => C

/-- Two-class deme relation: `0` for same deme, `1` for different demes. -/
def slotClass {k C : ℕ} (x y : Slot (ConstSizes k C)) : Fin 2 :=
  if x.1 = y.1 then 0 else 1

/-- The killed transition matrix restricted to ordered pairs of distinct copies. -/
def killedPairMatrix {D : Type} [Fintype D] [DecidableEq D] {n : D → ℕ}
    (B : FinChain (Slot n × Slot n)) : Matrix (DistinctPair n) (DistinctPair n) ℝ :=
  fun x y => B.P x.val y.val

private theorem killedPairMatrix_nonneg {D : Type} [Fintype D] [DecidableEq D] {n : D → ℕ}
    (B : FinChain (Slot n × Slot n)) (x y : DistinctPair n) :
    0 ≤ killedPairMatrix B x y :=
  B.nonneg x.val y.val

private theorem sum_distinctPair {D : Type} [Fintype D] [DecidableEq D] {n : D → ℕ}
    (f : Slot n × Slot n → ℝ) :
    ∑ y : DistinctPair n, f y.val =
      ∑ p : Slot n, ∑ q : Slot n, if p ≠ q then f (p, q) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun z : Slot n × Slot n => z.1 ≠ z.2)
    (fun _ => by simp) f, Finset.sum_filter, Fintype.sum_prod_type]

private theorem tendsto_const_div_nat (a : ℝ) :
    Tendsto (fun C : ℕ => a / (C : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_nhds_zero_nat).const_mul a

private theorem tendsto_const_div_nat_sq (a : ℝ) :
    Tendsto (fun C : ℕ => a / (C : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := ((tendsto_inv_atTop_nhds_zero_nat).pow 2).const_mul a
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
  exact h.congr fun C => by simp only [div_eq_mul_inv, inv_pow]

/-! ## Symmetric Wright–Fisher island (haploid and diploid) -/

/-- Probability that two same-deme copies draw parents from a common deme. -/
noncomputable def wfCommonSame (n m : ℝ) : ℝ :=
  (1 - m) ^ 2 + m ^ 2 / (n - 1)

/-- Probability that two different-deme copies draw parents from a common deme. -/
noncomputable def wfCommonDiff (n m : ℝ) : ℝ :=
  2 * m * (1 - m) / (n - 1) + (n - 2) * m ^ 2 / (n - 1) ^ 2

/-- Lumped `2 × 2` killed pair kernel of the symmetric Wright–Fisher island. -/
noncomputable def wfKilledKernel (n C m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![wfCommonSame n m * (1 - 1 / C), 1 - wfCommonSame n m],
    ![wfCommonDiff n m * (1 - 1 / C), 1 - wfCommonDiff n m]]

private theorem card_fin_sub_one (k : ℕ) :
    ((Fintype.card (Fin (k + 2)) - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
  rw [Fintype.card_fin]
  have h : k + 2 - 1 = k + 1 := by omega
  rw [h]
  push_cast
  ring

private theorem sum_symMig_sq (k : ℕ) (m : ℝ) (i j : Fin (k + 2)) :
    ∑ u : Fin (k + 2), symmetricMigration m i u * symmetricMigration m j u =
      if i = j then wfCommonSame ((k : ℝ) + 2) m else wfCommonDiff ((k : ℝ) + 2) m := by
  let r : ℝ := (k : ℝ) + 1
  have hr : r ≠ 0 := by positivity
  have hcard : ((Fintype.card (Fin (k + 2)) - 1 : ℕ) : ℝ) = r := card_fin_sub_one k
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : symmetricMigration m i i * symmetricMigration m i i = (1 - m) ^ 2 := by
      simp only [symmetricMigration, ite_true]
      ring
    have hoff :
        (∑ u ∈ Finset.univ.erase i,
            symmetricMigration m i u * symmetricMigration m i u) =
          r * ((m / r) * (m / r)) := by
      calc
        _ = ∑ _u ∈ Finset.univ.erase i, (m / r) * (m / r) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : i ≠ u := Ne.symm (Finset.ne_of_mem_erase hu)
          simp only [symmetricMigration, ite_eq_right hne, hcard]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hc : k + 2 - 1 = k + 1 := by omega
          rw [hc]
          push_cast
          rfl
    rw [hdiag, hoff]
    unfold wfCommonSame
    have hn : ((k : ℝ) + 2) - 1 = r := by dsimp [r]; ring
    rw [hn]
    field_simp [hr]
  · rw [ite_eq_right hij, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
    have hi_term :
        symmetricMigration m i i * symmetricMigration m j i = (1 - m) * (m / r) := by
      simp only [symmetricMigration, ite_true, ite_eq_right (Ne.symm hij), hcard]
    have hj_term :
        symmetricMigration m i j * symmetricMigration m j j = (m / r) * (1 - m) := by
      simp only [symmetricMigration, ite_true, ite_eq_right hij, hcard]
    have hrest :
        (∑ u ∈ (Finset.univ.erase i).erase j,
            symmetricMigration m i u * symmetricMigration m j u) =
          (k : ℝ) * ((m / r) * (m / r)) := by
      calc
        _ = ∑ _u ∈ (Finset.univ.erase i).erase j, (m / r) * (m / r) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huj : j ≠ u := Ne.symm (Finset.ne_of_mem_erase hu)
          have hui : i ≠ u :=
            Ne.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu))
          simp only [symmetricMigration, ite_eq_right hui, ite_eq_right huj, hcard]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj_mem,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hc : k + 2 - 1 - 1 = k := by omega
          rw [hc]
    rw [hi_term, hj_term, hrest]
    unfold wfCommonDiff
    have hn1 : ((k : ℝ) + 2) - 1 = r := by dsimp [r]; ring
    have hn2 : ((k : ℝ) + 2) - 2 = (k : ℝ) := by ring
    rw [hn1, hn2]
    field_simp [hr]
    ring

theorem constSizes_pos {k C : ℕ} (hC : 2 ≤ C) (u : Fin (k + 2)) :
    0 < ConstSizes k C u := by
  dsimp only [ConstSizes]
  omega

theorem constSizes_two_mul_pos {k N : ℕ} (hN : 1 ≤ N) (u : Fin (k + 2)) :
    0 < ConstSizes k (2 * N) u := by
  dsimp only [ConstSizes]
  omega

theorem two_le_card_fin (k : ℕ) : 2 ≤ Fintype.card (Fin (k + 2)) := by
  simp

theorem div_two_mul_le_one {M : ℝ} {C : ℕ} (hC : 2 ≤ C) (hMC : M < 2 * (C : ℝ)) :
    M / (2 * (C : ℝ)) ≤ 1 := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  exact (div_le_one (by linarith)).2 hMC.le

theorem div_four_mul_le_one {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (hMN : M < 4 * (N : ℝ)) :
    M / (4 * (N : ℝ)) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact (div_le_one (by linarith)).2 hMN.le

theorem div_nat_le_one {M : ℝ} {C : ℕ} (hC : 2 ≤ C) (hMC : M < (C : ℝ)) :
    M / (C : ℝ) ≤ 1 := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  exact (div_le_one hCpos).2 hMC.le

/-- The physical backward Wright–Fisher island pair chain lumps exactly onto
`wfKilledKernel` on the two deme-relation classes. -/
theorem wf_island_killed_lumping (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x : DistinctPair (ConstSizes k C)) (j : Fin 2) :
    let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
    (∑ y : DistinctPair (ConstSizes k C),
        if slotClass y.val.1 y.val.2 = j then
          killedPairMatrix (WrightFisherIslandIbd.backwardChain K) x y
        else 0) =
      wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m (slotClass x.val.1 x.val.2) j := by
  dsimp only
  let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
    (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hrow :
      (∑ y : DistinctPair (ConstSizes k C),
          if slotClass y.val.1 y.val.2 = j then
            killedPairMatrix (WrightFisherIslandIbd.backwardChain K) x y
          else 0) =
        ∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
          if p ≠ q ∧ slotClass p q = j then K.mass x.val.1 p * K.mass x.val.2 q else 0 := by
    simp only [killedPairMatrix]
    rw [sum_distinctPair (fun z =>
      if slotClass z.1 z.2 = j then (WrightFisherIslandIbd.backwardChain K).P x.val z else 0)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p ≠ q
    · by_cases hj : slotClass p q = j
      · rw [ite_eq_left hpq, ite_eq_left hj, ite_eq_left ⟨hpq, hj⟩]
        exact WrightFisherIslandIbd.backward_distinct_row K x.property p q
      · rw [ite_eq_left hpq, ite_eq_right hj, ite_eq_right (fun h => hj h.2)]
    · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq h.1)]
  rw [hrow]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have hsame :
        (∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
            if p ≠ q ∧ slotClass p q = 0 then K.mass x.val.1 p * K.mass x.val.2 q else 0) =
          (∑ u : Fin (k + 2),
              symmetricMigration m x.val.1.1 u * symmetricMigration m x.val.2.1 u) *
            (1 - 1 / (C : ℝ)) := by
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hinner (a : Fin C) :
          (∑ v : Fin (k + 2), ∑ b : Fin C,
              if (⟨u, a⟩ : Slot (ConstSizes k C)) ≠ ⟨v, b⟩ ∧
                  slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨v, b⟩ = 0 then
                K.mass x.val.1 ⟨u, a⟩ * K.mass x.val.2 ⟨v, b⟩
              else 0) =
            ((C : ℝ) - 1) *
              (symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                (symmetricMigration m x.val.2.1 u * (1 / (C : ℝ)))) := by
        rw [Finset.sum_eq_single u]
        · have hterm (b : Fin C) :
              (if (⟨u, a⟩ : Slot (ConstSizes k C)) ≠ ⟨u, b⟩ ∧
                  slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨u, b⟩ = 0 then
                K.mass x.val.1 ⟨u, a⟩ * K.mass x.val.2 ⟨u, b⟩
              else 0) =
                if a ≠ b then
                  symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                    (symmetricMigration m x.val.2.1 u * (1 / (C : ℝ)))
                else 0 := by
            have hcls : slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨u, b⟩ = 0 := by
              simp [slotClass]
            have hne : (⟨u, a⟩ : Slot (ConstSizes k C)) ≠ ⟨u, b⟩ ↔ a ≠ b := by
              simp
            by_cases hab : a ≠ b
            · rw [ite_eq_left ⟨hne.mpr hab, hcls⟩, ite_eq_left hab]
              rfl
            · rw [ite_eq_right (fun h => hab (hne.mp h.1)), ite_eq_right hab]
          simp_rw [hterm]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
            ite_eq_right (not_not.mpr rfl), zero_add]
          calc
            _ = ∑ _b ∈ Finset.univ.erase a,
                  symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                    (symmetricMigration m x.val.2.1 u * (1 / (C : ℝ))) :=
              Finset.sum_congr rfl fun b hb =>
                ite_eq_left (Ne.symm (Finset.ne_of_mem_erase hb))
            _ = _ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
        · intro v _ hvu
          refine Finset.sum_eq_zero fun b _ => ?_
          have hcls : slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨v, b⟩ = 1 := by
            simp [slotClass, Ne.symm hvu]
          simp [hcls]
        · intro hu
          exact absurd (Finset.mem_univ u) hu
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hC0]
    rw [hsame, sum_symMig_sq]
    unfold slotClass wfKilledKernel
    by_cases h : x.val.1.1 = x.val.2.1
    · simp only [ite_eq_left h, Matrix.cons_val_zero]
    · simp only [ite_eq_right h, Matrix.cons_val_one, Matrix.cons_val_zero]
  · have hdiff :
        (∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
            if p ≠ q ∧ slotClass p q = 1 then K.mass x.val.1 p * K.mass x.val.2 q else 0) =
          1 - ∑ u : Fin (k + 2),
            symmetricMigration m x.val.1.1 u * symmetricMigration m x.val.2.1 u := by
      simp_rw [Fintype.sum_sigma]
      have hterm (u v : Fin (k + 2)) (a b : Fin C) :
          (if (⟨u, a⟩ : Slot (ConstSizes k C)) ≠ ⟨v, b⟩ ∧
              slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨v, b⟩ = 1 then
            K.mass x.val.1 ⟨u, a⟩ * K.mass x.val.2 ⟨v, b⟩
          else 0) =
            if u ≠ v then
              symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                (symmetricMigration m x.val.2.1 v * (1 / (C : ℝ)))
            else 0 := by
        by_cases huv : u = v
        · subst v
          have hcls : slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨u, b⟩ = 0 := by
            simp [slotClass]
          simp [hcls]
        · have hcls : slotClass (⟨u, a⟩ : Slot (ConstSizes k C)) ⟨v, b⟩ = 1 := by
            simp [slotClass, huv]
          have hne : (⟨u, a⟩ : Slot (ConstSizes k C)) ≠ ⟨v, b⟩ :=
            fun h => huv (congrArg Sigma.fst h)
          rw [ite_eq_left ⟨hne, hcls⟩, ite_eq_left huv]
          rfl
      simp_rw [hterm]
      have hsum_u (u : Fin (k + 2)) :
          (∑ _a : Fin C, ∑ v : Fin (k + 2), ∑ _b : Fin C,
              if u ≠ v then
                symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                  (symmetricMigration m x.val.2.1 v * (1 / (C : ℝ)))
              else 0) =
            symmetricMigration m x.val.1.1 u -
              symmetricMigration m x.val.1.1 u * symmetricMigration m x.val.2.1 u := by
        have hvb (v : Fin (k + 2)) :
            (∑ _b : Fin C,
                if u ≠ v then
                  symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                    (symmetricMigration m x.val.2.1 v * (1 / (C : ℝ)))
                else 0) =
              if u ≠ v then
                symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                  symmetricMigration m x.val.2.1 v
              else 0 := by
          by_cases huv : u ≠ v
          · simp only [ite_eq_left huv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hC0]
          · simp [huv]
        simp_rw [hvb]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ite_eq_right (not_not.mpr rfl), zero_add]
        have herase :
            (∑ v ∈ Finset.univ.erase u,
                if u ≠ v then
                  symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                    symmetricMigration m x.val.2.1 v
                else 0) =
              symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                (1 - symmetricMigration m x.val.2.1 u) := by
          have hprob := (symmetric_migration_probability (D := Fin (k + 2))
            (two_le_card_fin k) hm0 hm1 x.val.2.1).2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hprob
          calc
            _ = ∑ v ∈ Finset.univ.erase u,
                  symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                    symmetricMigration m x.val.2.1 v :=
              Finset.sum_congr rfl fun v hv =>
                ite_eq_left (Ne.symm (Finset.ne_of_mem_erase hv))
            _ = symmetricMigration m x.val.1.1 u * (1 / (C : ℝ)) *
                  ∑ v ∈ Finset.univ.erase u, symmetricMigration m x.val.2.1 v := by
              rw [← Finset.mul_sum]
            _ = _ := by
              congr 1
              linarith
        rw [herase]
        field_simp [hC0]
      simp_rw [hsum_u, Finset.sum_sub_distrib]
      rw [(symmetric_migration_probability (D := Fin (k + 2)) (two_le_card_fin k) hm0 hm1
        x.val.1.1).2]
    rw [hdiff, sum_symMig_sq]
    unfold slotClass wfKilledKernel
    by_cases h : x.val.1.1 = x.val.2.1
    · simp only [ite_eq_left h, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [ite_eq_right h, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem wfKilledKernel_nonneg_offdiag_pos {n C m : ℝ}
    (hn : 2 ≤ n) (hC : 2 ≤ C) (hm0 : 0 < m) (hm1 : m < 1) :
    0 ≤ wfKilledKernel n C m 0 0 ∧ 0 ≤ wfKilledKernel n C m 1 1 ∧
      0 < wfKilledKernel n C m 0 1 ∧ 0 < wfKilledKernel n C m 1 0 := by
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 ≤ n - 2 := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hC0 : 0 < C := by linarith
  have hsurv : 0 < 1 - 1 / C := by
    rw [sub_pos, div_lt_one hC0]
    linarith
  have haS0 : 0 ≤ wfCommonSame n m := by
    unfold wfCommonSame
    positivity
  have h1aS : 0 < 1 - wfCommonSame n m := by
    have heq : 1 - wfCommonSame n m =
        m * (2 * (1 - m) + m * (n - 2) / (n - 1)) := by
      unfold wfCommonSame
      field_simp [hn1.ne']
      ring
    rw [heq]
    positivity
  have haD0 : 0 < wfCommonDiff n m := by
    unfold wfCommonDiff
    positivity
  have h1aD : 0 ≤ 1 - wfCommonDiff n m := by
    have heq : 1 - wfCommonDiff n m =
        (((n - 1) - m) ^ 2 + (n - 1) * m ^ 2) / (n - 1) ^ 2 := by
      unfold wfCommonDiff
      field_simp [hn1.ne']
      ring
    rw [heq]
    positivity
  unfold wfKilledKernel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨mul_nonneg haS0 hsurv.le, h1aD, h1aS, mul_pos haD0 hsurv⟩

/-- Full physical distinct-pair Perron root identification for the Wright–Fisher island. -/
theorem wf_island_perronRoot (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0.le hm1.le
    IsPerronRoot (killedPairMatrix (WrightFisherIslandIbd.backwardChain K))
      (perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m)) ∧
    IsPerronRoot (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m)
      (perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m)) := by
  intro K
  have hn : (2 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨h00, h11, h01, h10⟩ := wfKilledKernel_nonneg_offdiag_pos hn hCr hm0 hm1
  refine ⟨?_, perronRoot2_isPerronRoot h00 h11 h01 h10⟩
  exact isPerronRoot_of_lumping
    (killedPairMatrix (WrightFisherIslandIbd.backwardChain K))
    (killedPairMatrix_nonneg (WrightFisherIslandIbd.backwardChain K))
    (fun x => slotClass x.val.1 x.val.2)
    (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m)
    (wf_island_killed_lumping k C hC m hm0.le hm1.le) h01 h10

private theorem wf_scaled_entries_tendsto (k : ℕ) (M : ℝ) :
    let n : ℝ := (k : ℝ) + 2
    let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun C => wfKilledKernel n (C : ℝ) (M / (2 * (C : ℝ)))
    Tendsto (fun C : ℕ => (K C 0 0 - 1) / (1 / (C : ℝ))) atTop (𝓝 (-(1 + M))) ∧
    Tendsto (fun C : ℕ => K C 0 1 / (1 / (C : ℝ))) atTop (𝓝 M) ∧
    Tendsto (fun C : ℕ => K C 1 0 / (1 / (C : ℝ))) atTop (𝓝 (rejoiningRate k M)) ∧
    Tendsto (fun C : ℕ => (K C 1 1 - 1) / (1 / (C : ℝ))) atTop
      (𝓝 (-rejoiningRate k M)) := by
  dsimp only
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk21 : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
  have hk22 : ((k : ℝ) + 2) - 2 = (k : ℝ) := by ring
  let sErr : ℝ := M ^ 2 * ((k : ℝ) + 2) / (4 * ((k : ℝ) + 1))
  let dErr : ℝ := M ^ 2 * ((k : ℝ) + 2) / (4 * ((k : ℝ) + 1) ^ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim :
        Tendsto (fun C : ℕ => -(1 + M) + (sErr + M) / (C : ℝ) - sErr / (C : ℝ) ^ 2)
          atTop (𝓝 (-(1 + M))) := by
      have h := ((tendsto_const_nhds (x := -(1 + M))).add
        (tendsto_const_div_nat (sErr + M))).sub (tendsto_const_div_nat_sq sErr)
      simpa only [add_zero, sub_zero] using h
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold wfKilledKernel wfCommonSame
    simp only [Matrix.cons_val_zero]
    rw [hk21]
    dsimp only [sErr]
    field_simp [hC0, hk1]
    ring
  · have hlim :
        Tendsto (fun C : ℕ => M - sErr / (C : ℝ)) atTop (𝓝 M) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := M)).sub (tendsto_const_div_nat sErr)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold wfKilledKernel wfCommonSame
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk21]
    dsimp only [sErr]
    field_simp [hC0, hk1]
    ring
  · have hlim :
        Tendsto (fun C : ℕ => (rejoiningRate k M - dErr / (C : ℝ)) * (1 - 1 / (C : ℝ)))
          atTop (𝓝 (rejoiningRate k M)) := by
      have h1 :
          Tendsto (fun C : ℕ => rejoiningRate k M - dErr / (C : ℝ))
            atTop (𝓝 (rejoiningRate k M)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := rejoiningRate k M)).sub (tendsto_const_div_nat dErr)
      have h2 : Tendsto (fun C : ℕ => (1 : ℝ) - 1 / (C : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_nat 1)
      simpa only [mul_one] using h1.mul h2
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold wfKilledKernel wfCommonDiff rejoiningRate
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk21, hk22]
    dsimp only [dErr]
    field_simp [hC0, hk1]
    ring
  · have hlim :
        Tendsto (fun C : ℕ => -rejoiningRate k M + dErr / (C : ℝ))
          atTop (𝓝 (-rejoiningRate k M)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := -rejoiningRate k M)).add (tendsto_const_div_nat dErr)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold wfKilledKernel wfCommonDiff rejoiningRate
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk21, hk22]
    dsimp only [dErr]
    field_simp [hC0, hk1]
    ring

/-- Eigenvalue effective size of the haploid Wright–Fisher island.
Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151. -/
theorem effective_size_eigenvalue_wf_haploid_structure (k : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < slowDecay k M ∧
    (∀ (C : ℕ) (hC : 2 ≤ C) (hMC : M < 2 * (C : ℝ)),
      let m := M / (2 * (C : ℝ))
      let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
        (constSizes_pos hC) (two_le_card_fin k) m (by positivity) (div_two_mul_le_one hC hMC)
      IsPerronRoot (killedPairMatrix (WrightFisherIslandIbd.backwardChain K))
        (perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) m))) ∧
    Tendsto (fun C : ℕ =>
        (C : ℝ) * (1 - perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ))))))
      atTop (𝓝 (slowDecay k M)) ∧
    Tendsto (fun C : ℕ =>
        (1 / (1 - perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ)))))) /
          (C : ℝ))
      atTop (𝓝 (slowDecay k M)⁻¹) := by
  obtain ⟨h00, h01, h10, h11⟩ := wf_scaled_entries_tendsto k M
  have hc : ∀ᶠ C : ℕ in atTop, 0 < 1 / (C : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    exact div_pos one_pos hCpos
  obtain ⟨hgap, hrat⟩ := tendsto_scaled_gap_and_ratio k hM
    (fun C => wfKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ))))
    (fun C => 1 / (C : ℝ)) hc h00 h01 h10 h11
  refine ⟨slowDecay_pos k hM, ?_, ?_, ?_⟩
  · intro C hC hMC
    have h2C : 0 < 2 * (C : ℝ) := by
      have : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
      linarith
    have hm0 : 0 < M / (2 * (C : ℝ)) := div_pos hM h2C
    have hm1 : M / (2 * (C : ℝ)) < 1 := (div_lt_one h2C).2 hMC
    exact (wf_island_perronRoot k C hC (M / (2 * (C : ℝ))) hm0 hm1).1
  · apply hgap.congr
    intro C
    simp only [div_eq_mul_inv, one_mul, inv_inv]
    ring
  · apply hrat.congr
    intro C
    simp only [div_eq_mul_inv]
    ring

/-- Finite separation witness `E1_wf_finite_n2_N2_M1`: at `n = 2, C = 2, M = 1`,
the finite Wright–Fisher effective-size ratio is strictly below the limit `1 / κ`. -/
theorem wf_haploid_finite_witness_n2_N2_M1 :
    wfKilledKernel 2 2 (1 / 4) = ![![5 / 16, 3 / 8], ![3 / 16, 5 / 8]] ∧
    perronRoot2 (wfKilledKernel 2 2 (1 / 4)) = (15 + Real.sqrt 97) / 32 ∧
    (1 / (1 - perronRoot2 (wfKilledKernel 2 2 (1 / 4)))) / 2 < (slowDecay 0 1)⁻¹ := by
  have hmat : wfKilledKernel 2 2 (1 / 4) = ![![5 / 16, 3 / 8], ![3 / 16, 5 / 8]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [wfKilledKernel, wfCommonSame, wfCommonDiff]
  have hroot : perronRoot2 (wfKilledKernel 2 2 (1 / 4)) = (15 + Real.sqrt 97) / 32 := by
    rw [hmat]
    unfold perronRoot2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdisc : ((5 / 16 : ℝ) - 5 / 8) ^ 2 + 4 * (3 / 8) * (3 / 16) =
        (1 / 16 : ℝ) ^ 2 * 97 := by norm_num
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have h97 := Real.sq_sqrt (show (0 : ℝ) ≤ 97 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h97_lt : Real.sqrt 97 < 53 / 5 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 53 / 5) hge 2
    nlinarith
  have h5_gt : (11 / 5 : ℝ) < Real.sqrt 5 := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 5) hle 2
    nlinarith
  have h5_lt : Real.sqrt 5 < 3 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 2
    nlinarith
  have hslow : slowDecay 0 1 = (3 - Real.sqrt 5) / 2 := by
    unfold slowDecay rejoiningRate
    norm_num
  refine ⟨hmat, hroot, ?_⟩
  rw [hroot, hslow]
  have hden1 : 0 < 17 - Real.sqrt 97 := by linarith
  have hden2 : 0 < 3 - Real.sqrt 5 := by linarith
  have hlt1 : (1 / (1 - (15 + Real.sqrt 97) / 32)) / 2 < 5 / 2 := by
    have hsub : 1 - (15 + Real.sqrt 97) / 32 = (17 - Real.sqrt 97) / 32 := by ring
    have heq : (1 / (1 - (15 + Real.sqrt 97) / 32)) / 2 = 16 / (17 - Real.sqrt 97) := by
      rw [hsub]
      field_simp [hden1.ne']
      ring
    rw [heq, div_lt_iff₀ hden1]
    linarith
  have hlt2 : (5 / 2 : ℝ) < ((3 - Real.sqrt 5) / 2)⁻¹ := by
    rw [inv_div, lt_div_iff₀ hden2]
    linarith
  exact hlt1.trans hlt2

/-- Eigenvalue effective size of the diploid Wright–Fisher island.
With `N` diploid individuals (`2 N` gene copies) per deme, `m = M / (4 N)`,
and diploid eigenvalue effective size `1 / (2 (1 - ρ))`.
Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151. -/
theorem effective_size_eigenvalue_wf_diploid_structure (k : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < slowDecay k M ∧
    (∀ (N : ℕ) (hN : 1 ≤ N) (hMN : M < 4 * (N : ℝ)),
      let m := M / (4 * (N : ℝ))
      let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k (2 * N))
        (constSizes_two_mul_pos hN) (two_le_card_fin k) m (by positivity)
        (div_four_mul_le_one hN hMN)
      IsPerronRoot (killedPairMatrix (WrightFisherIslandIbd.backwardChain K))
        (perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (2 * (N : ℝ)) m))) ∧
    Tendsto (fun N : ℕ =>
        (2 * (N : ℝ)) *
          (1 - perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (2 * (N : ℝ)) (M / (4 * (N : ℝ))))))
      atTop (𝓝 (slowDecay k M)) ∧
    Tendsto (fun N : ℕ =>
        (1 / (2 * (1 - perronRoot2
            (wfKilledKernel ((k : ℝ) + 2) (2 * (N : ℝ)) (M / (4 * (N : ℝ))))))) / (N : ℝ))
      atTop (𝓝 (slowDecay k M)⁻¹) := by
  obtain ⟨hpos, _, hgap, hrat⟩ := effective_size_eigenvalue_wf_haploid_structure k hM
  have htwo : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun N hN => by omega⟩
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro N hN hMN
    have h4N : 0 < 4 * (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have hm0 : 0 < M / (4 * (N : ℝ)) := div_pos hM h4N
    have hm1 : M / (4 * (N : ℝ)) < 1 := (div_lt_one h4N).2 hMN
    have h := (wf_island_perronRoot k (2 * N) (by omega) (M / (4 * (N : ℝ))) hm0 hm1).1
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  · apply (hgap.comp htwo).congr
    intro N
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hm : M / (2 * (2 * (N : ℝ))) = M / (4 * (N : ℝ)) := by ring
    rw [hm]
  · apply (hrat.comp htwo).congr
    intro N
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hm : M / (2 * (2 * (N : ℝ))) = M / (4 * (N : ℝ)) := by ring
    rw [hm]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring

/-! ## Symmetric Moran island -/

/-- Lumped `2 × 2` killed pair kernel of the symmetric Moran island per birth-death event. -/
noncomputable def moranKilledKernel (n C m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let hit := 2 / (n * C)
  let cross := hit * m / (n - 1)
  ![![1 - hit * ((1 - m) / C + m), hit * m],
    ![cross * (1 - 1 / C), 1 - cross]]

private theorem moran_same_sum (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u v : Slot (ConstSizes k C)) :
    let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
    (∑ p : Slot (ConstSizes k C),
        law.parentWeight u p * (if p ≠ v ∧ p.1 = v.1 then 1 else 0)) =
      StructuredMoranIbd.destinationWeight m u.1 v.1 * (1 - 1 / (C : ℝ)) := by
  dsimp only
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [Fintype.sum_sigma, Finset.sum_eq_single v.1]
  · have hsum :
        (∑ b : Fin (ConstSizes k C v.1),
            (StructuredMoranIbd.islandParentLaw (ConstSizes k C)
              (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1).parentWeight u ⟨v.1, b⟩ *
              (if (⟨v.1, b⟩ : Slot (ConstSizes k C)) ≠ v ∧
                  (⟨v.1, b⟩ : Slot (ConstSizes k C)).1 = v.1 then 1 else 0)) =
          ∑ b : Fin C,
            if b ≠ v.2 then
              StructuredMoranIbd.destinationWeight m u.1 v.1 / (C : ℝ)
            else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hne : (⟨v.1, b⟩ : Slot (ConstSizes k C)) ≠ v ↔ b ≠ v.2 := by
        rcases v with ⟨vd, vb⟩
        exact not_congr ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => by rw [h]⟩
      by_cases hb : b ≠ v.2
      · rw [ite_eq_left ⟨hne.mpr hb, rfl⟩, ite_eq_left hb, mul_one]
        rfl
      · rw [ite_eq_right (fun h => hb (hne.mp h.1)), ite_eq_right hb, mul_zero]
    rw [hsum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v.2),
      ite_eq_right (not_not.mpr rfl), zero_add]
    calc
      _ = ∑ _b ∈ Finset.univ.erase v.2,
            StructuredMoranIbd.destinationWeight m u.1 v.1 / (C : ℝ) :=
        Finset.sum_congr rfl fun b hb => ite_eq_left (Finset.ne_of_mem_erase hb)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v.2),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
        rw [show (1 : ℝ) - 1 / (C : ℝ) = ((C : ℝ) - 1) / (C : ℝ) by
          rw [sub_div, div_self hC0]]
        ring
  · intro d _ hdv
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hdv]
  · intro hv
    exact absurd (Finset.mem_univ v.1) hv

private theorem moran_diff_sum (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u v : Slot (ConstSizes k C)) :
    let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
    (∑ p : Slot (ConstSizes k C),
        law.parentWeight u p * (if p ≠ v ∧ p.1 ≠ v.1 then 1 else 0)) =
      1 - StructuredMoranIbd.destinationWeight m u.1 v.1 := by
  dsimp only
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [Fintype.sum_sigma]
  have hd_sum (d : Fin (k + 2)) :
      (∑ b : Fin C,
          (StructuredMoranIbd.islandParentLaw (ConstSizes k C)
            (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1).parentWeight u ⟨d, b⟩ *
            (if (⟨d, b⟩ : Slot (ConstSizes k C)) ≠ v ∧ d ≠ v.1 then 1 else 0)) =
        if d ≠ v.1 then StructuredMoranIbd.destinationWeight m u.1 d else 0 := by
    by_cases hdv : d ≠ v.1
    · have hterm (b : Fin C) :
          (StructuredMoranIbd.islandParentLaw (ConstSizes k C)
            (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1).parentWeight u ⟨d, b⟩ *
              (if (⟨d, b⟩ : Slot (ConstSizes k C)) ≠ v ∧ d ≠ v.1 then 1 else 0) =
            StructuredMoranIbd.destinationWeight m u.1 d / (C : ℝ) := by
        have hne : (⟨d, b⟩ : Slot (ConstSizes k C)) ≠ v :=
          fun h => hdv (congrArg Sigma.fst h)
        rw [ite_eq_left ⟨hne, hdv⟩, mul_one]
        rfl
      simp_rw [hterm]
      rw [ite_eq_left hdv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hC0]
    · simp [hdv]
  simp_rw [hd_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v.1),
    ite_eq_right (not_not.mpr rfl), zero_add]
  have htot := StructuredMoranIbd.sum_destinationWeight (D := Fin (k + 2))
    (two_le_card_fin k) m u.1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v.1)] at htot
  have herase :
      (∑ d ∈ Finset.univ.erase v.1,
          if d ≠ v.1 then StructuredMoranIbd.destinationWeight m u.1 d else 0) =
        ∑ d ∈ Finset.univ.erase v.1, StructuredMoranIbd.destinationWeight m u.1 d :=
    Finset.sum_congr rfl fun d hd => ite_eq_left (Finset.ne_of_mem_erase hd)
  rw [herase]
  linarith

/-- The physical backward Moran island pair chain lumps exactly onto
`moranKilledKernel` on the two deme-relation classes. -/
theorem moran_island_killed_lumping (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x : DistinctPair (ConstSizes k C)) (j : Fin 2) :
    let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
    (∑ y : DistinctPair (ConstSizes k C),
        if slotClass y.val.1 y.val.2 = j then
          killedPairMatrix (StructuredMoranIbd.ancestralChain law) x y
        else 0) =
      moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m (slotClass x.val.1 x.val.2) j := by
  dsimp only
  let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
    (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
  let f : Slot (ConstSizes k C) × Slot (ConstSizes k C) → ℝ :=
    fun z => if z.1 ≠ z.2 ∧ slotClass z.1 z.2 = j then 1 else 0
  have hexp :
      (∑ y : DistinctPair (ConstSizes k C),
          if slotClass y.val.1 y.val.2 = j then
            killedPairMatrix (StructuredMoranIbd.ancestralChain law) x y
          else 0) =
        (StructuredMoranIbd.ancestralChain law).expect f x.val := by
    simp only [killedPairMatrix]
    rw [FinChain.expect_apply, Fintype.sum_prod_type, sum_distinctPair (fun z =>
      if slotClass z.1 z.2 = j then (StructuredMoranIbd.ancestralChain law).P x.val z else 0)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p ≠ q <;> by_cases hj : slotClass p q = j <;>
      simp [f, hpq, hj]
  rw [hexp, StructuredMoranIbd.ancestral_expect_distinct law f x.val.1 x.val.2 x.property]
  have hcard : (Fintype.card (Slot (ConstSizes k C)) : ℝ) = ((k : ℝ) + 2) * (C : ℝ) := by
    rw [Fintype.card_sigma]
    simp only [ConstSizes, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hn0 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hr0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hDsub : (Fintype.card (Fin (k + 2)) : ℝ) - 1 = (k : ℝ) + 1 := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hcard]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have h1 : (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.1 p * f (p, x.val.2)) =
        StructuredMoranIbd.destinationWeight m x.val.1.1 x.val.2.1 * (1 - 1 / (C : ℝ)) := by
      have hcongr :
          (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.1 p * f (p, x.val.2)) =
            ∑ p : Slot (ConstSizes k C),
              law.parentWeight x.val.1 p * (if p ≠ x.val.2 ∧ p.1 = x.val.2.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = x.val.2.1 <;> simp [f, slotClass, hp]
      rw [hcongr]
      exact moran_same_sum k C hC m hm0 hm1 x.val.1 x.val.2
    have h2 : (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.2 p * f (x.val.1, p)) =
        StructuredMoranIbd.destinationWeight m x.val.2.1 x.val.1.1 * (1 - 1 / (C : ℝ)) := by
      have hcongr :
          (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.2 p * f (x.val.1, p)) =
            ∑ p : Slot (ConstSizes k C),
              law.parentWeight x.val.2 p * (if p ≠ x.val.1 ∧ p.1 = x.val.1.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        dsimp only [f]
        have hiff : (x.val.1 ≠ p ∧ slotClass x.val.1 p = 0) ↔
            (p ≠ x.val.1 ∧ p.1 = x.val.1.1) := by
          refine and_congr ne_comm ?_
          unfold slotClass
          by_cases hp : x.val.1.1 = p.1
          · rw [ite_eq_left hp]
            exact ⟨fun _ => hp.symm, fun _ => rfl⟩
          · rw [ite_eq_right hp]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h.symm hp⟩
        by_cases h : p ≠ x.val.1 ∧ p.1 = x.val.1.1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hcongr]
      exact moran_same_sum k C hC m hm0 hm1 x.val.2 x.val.1
    rw [h1, h2]
    unfold moranKilledKernel
    by_cases hcls : x.val.1.1 = x.val.2.1
    · have hf0 : f (x.val.1, x.val.2) = 1 := by
        simp [f, slotClass, x.property, hcls]
      rw [hf0]
      simp only [slotClass, ite_eq_left hcls, Matrix.cons_val_zero,
        StructuredMoranIbd.destinationWeight, ite_eq_left hcls.symm]
      field_simp [hC0, hn0]
      ring
    · have hf0 : f (x.val.1, x.val.2) = 0 := by
        simp [f, slotClass, hcls]
      rw [hf0]
      simp only [slotClass, ite_eq_right hcls, Matrix.cons_val_one, Matrix.cons_val_zero,
        StructuredMoranIbd.destinationWeight, ite_eq_right (Ne.symm hcls), hDsub]
      have hn1 : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
      rw [hn1]
      field_simp [hC0, hn0, hr0]
      ring
  · have h1 : (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.1 p * f (p, x.val.2)) =
        1 - StructuredMoranIbd.destinationWeight m x.val.1.1 x.val.2.1 := by
      have hcongr :
          (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.1 p * f (p, x.val.2)) =
            ∑ p : Slot (ConstSizes k C),
              law.parentWeight x.val.1 p * (if p ≠ x.val.2 ∧ p.1 ≠ x.val.2.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = x.val.2.1 <;> simp [f, slotClass, hp]
      rw [hcongr]
      exact moran_diff_sum k C hC m hm0 hm1 x.val.1 x.val.2
    have h2 : (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.2 p * f (x.val.1, p)) =
        1 - StructuredMoranIbd.destinationWeight m x.val.2.1 x.val.1.1 := by
      have hcongr :
          (∑ p : Slot (ConstSizes k C), law.parentWeight x.val.2 p * f (x.val.1, p)) =
            ∑ p : Slot (ConstSizes k C),
              law.parentWeight x.val.2 p * (if p ≠ x.val.1 ∧ p.1 ≠ x.val.1.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        dsimp only [f]
        have hiff : (x.val.1 ≠ p ∧ slotClass x.val.1 p = 1) ↔
            (p ≠ x.val.1 ∧ p.1 ≠ x.val.1.1) := by
          refine and_congr ne_comm ?_
          unfold slotClass
          by_cases hp : x.val.1.1 = p.1
          · rw [ite_eq_left hp]
            exact ⟨fun h => absurd h (by decide), fun h => absurd hp.symm h⟩
          · rw [ite_eq_right hp]
            exact ⟨fun _ => Ne.symm hp, fun _ => rfl⟩
        by_cases h : p ≠ x.val.1 ∧ p.1 ≠ x.val.1.1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hcongr]
      exact moran_diff_sum k C hC m hm0 hm1 x.val.2 x.val.1
    rw [h1, h2]
    unfold moranKilledKernel
    by_cases hcls : x.val.1.1 = x.val.2.1
    · have hf0 : f (x.val.1, x.val.2) = 0 := by
        simp [f, slotClass, hcls]
      rw [hf0]
      simp only [slotClass, ite_eq_left hcls, Matrix.cons_val_zero, Matrix.cons_val_one,
        StructuredMoranIbd.destinationWeight, ite_eq_left hcls.symm]
      field_simp [hC0, hn0]
      ring
    · have hf0 : f (x.val.1, x.val.2) = 1 := by
        simp [f, slotClass, x.property, hcls]
      rw [hf0]
      simp only [slotClass, ite_eq_right hcls, Matrix.cons_val_zero, Matrix.cons_val_one,
        StructuredMoranIbd.destinationWeight, ite_eq_right (Ne.symm hcls), hDsub]
      have hn1 : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
      rw [hn1]
      field_simp [hC0, hn0, hr0]
      ring

theorem moranKilledKernel_nonneg_offdiag_pos {n C m : ℝ}
    (hn : 2 ≤ n) (hC : 2 ≤ C) (hm0 : 0 < m) (hm1 : m < 1) :
    0 ≤ moranKilledKernel n C m 0 0 ∧ 0 ≤ moranKilledKernel n C m 1 1 ∧
      0 < moranKilledKernel n C m 0 1 ∧ 0 < moranKilledKernel n C m 1 0 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n - 1 := by linarith
  have hn1pos : 0 < n - 1 := by linarith
  have hC0 : 0 < C := by linarith
  have hsurv : 0 < 1 - 1 / C := by
    rw [sub_pos, div_lt_one hC0]
    linarith
  have hhit_le : 2 / (n * C) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos hn0 hC0) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hhit_pos : 0 < 2 / (n * C) := div_pos (by norm_num) (mul_pos hn0 hC0)
  have hbr_le : (1 - m) / C + m ≤ 1 := by
    have hdiv : (1 - m) / C ≤ 1 - m :=
      div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ C)
    linarith
  have h00 : 0 ≤ 1 - 2 / (n * C) * ((1 - m) / C + m) := by
    have hprod : 2 / (n * C) * ((1 - m) / C + m) ≤ 1 / 2 * 1 :=
      mul_le_mul hhit_le hbr_le (by positivity) (by norm_num)
    linarith
  have hcross_le : 2 / (n * C) * m / (n - 1) ≤ 1 / 2 := by
    have hnum : 2 / (n * C) * m ≤ 1 / 2 := by nlinarith
    exact (div_le_self (by positivity) hn1).trans hnum
  have h11 : 0 ≤ 1 - 2 / (n * C) * m / (n - 1) := by linarith
  unfold moranKilledKernel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨h00, h11, mul_pos hhit_pos hm0, mul_pos (div_pos (mul_pos hhit_pos hm0) hn1pos) hsurv⟩

/-- Full physical distinct-pair Perron root identification for the Moran island. -/
theorem moran_island_perronRoot (k C : ℕ) (hC : 2 ≤ C)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
      (constSizes_pos hC) (two_le_card_fin k) m hm0.le hm1.le
    IsPerronRoot (killedPairMatrix (StructuredMoranIbd.ancestralChain law))
      (perronRoot2 (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m)) ∧
    IsPerronRoot (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m)
      (perronRoot2 (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m)) := by
  intro law
  have hn : (2 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨h00, h11, h01, h10⟩ := moranKilledKernel_nonneg_offdiag_pos hn hCr hm0 hm1
  refine ⟨?_, perronRoot2_isPerronRoot h00 h11 h01 h10⟩
  exact isPerronRoot_of_lumping
    (killedPairMatrix (StructuredMoranIbd.ancestralChain law))
    (killedPairMatrix_nonneg (StructuredMoranIbd.ancestralChain law))
    (fun x => slotClass x.val.1 x.val.2)
    (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m)
    (moran_island_killed_lumping k C hC m hm0.le hm1.le) h01 h10

private theorem moran_scaled_entries_tendsto (k : ℕ) (M : ℝ) :
    let n : ℝ := (k : ℝ) + 2
    let c : ℕ → ℝ := fun C => 2 / (n * (C : ℝ) ^ 2)
    let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun C => moranKilledKernel n (C : ℝ) (M / (C : ℝ))
    Tendsto (fun C : ℕ => (K C 0 0 - 1) / c C) atTop (𝓝 (-(1 + M))) ∧
    Tendsto (fun C : ℕ => K C 0 1 / c C) atTop (𝓝 M) ∧
    Tendsto (fun C : ℕ => K C 1 0 / c C) atTop (𝓝 (rejoiningRate k M)) ∧
    Tendsto (fun C : ℕ => (K C 1 1 - 1) / c C) atTop (𝓝 (-rejoiningRate k M)) := by
  dsimp only
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk21 : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim :
        Tendsto (fun C : ℕ => -(1 + M) + M / (C : ℝ)) atTop (𝓝 (-(1 + M))) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := -(1 + M))).add (tendsto_const_div_nat M)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold moranKilledKernel
    simp only [Matrix.cons_val_zero]
    field_simp [hC0, hk2]
    ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold moranKilledKernel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hC0, hk2]
  · have hlim :
        Tendsto (fun C : ℕ => rejoiningRate k M - rejoiningRate k M / (C : ℝ))
          atTop (𝓝 (rejoiningRate k M)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := rejoiningRate k M)).sub
          (tendsto_const_div_nat (rejoiningRate k M))
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold moranKilledKernel rejoiningRate
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk21]
    field_simp [hC0, hk2, hk1]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    unfold moranKilledKernel rejoiningRate
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk21]
    field_simp [hC0, hk2, hk1]
    ring

/-- Eigenvalue effective size of the Moran island.
Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151. -/
theorem effective_size_eigenvalue_moran_structure (k : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < slowDecay k M ∧
    (∀ (C : ℕ) (hC : 2 ≤ C) (hMC : M < (C : ℝ)),
      let m := M / (C : ℝ)
      let law := StructuredMoranIbd.islandParentLaw (ConstSizes k C)
        (constSizes_pos hC) (two_le_card_fin k) m (by positivity) (div_nat_le_one hC hMC)
      IsPerronRoot (killedPairMatrix (StructuredMoranIbd.ancestralChain law))
        (perronRoot2 (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) m))) ∧
    Tendsto (fun C : ℕ =>
        (((k : ℝ) + 2) * (C : ℝ) ^ 2 / 2) *
          (1 - perronRoot2 (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (C : ℝ)))))
      atTop (𝓝 (slowDecay k M)) ∧
    Tendsto (fun C : ℕ =>
        (1 / (1 - perronRoot2 (moranKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (C : ℝ))))) /
          (((k : ℝ) + 2) * (C : ℝ) ^ 2 / 2))
      atTop (𝓝 (slowDecay k M)⁻¹) := by
  let n : ℝ := (k : ℝ) + 2
  let c : ℕ → ℝ := fun C => 2 / (n * (C : ℝ) ^ 2)
  obtain ⟨h00, h01, h10, h11⟩ := moran_scaled_entries_tendsto k M
  have hc : ∀ᶠ C : ℕ in atTop, 0 < c C := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    have hnpos : (0 : ℝ) < n := by positivity
    dsimp [c]
    positivity
  obtain ⟨hgap, hrat⟩ := tendsto_scaled_gap_and_ratio k hM
    (fun C => moranKilledKernel n (C : ℝ) (M / (C : ℝ))) c hc h00 h01 h10 h11
  refine ⟨slowDecay_pos k hM, ?_, ?_, ?_⟩
  · intro C hC hMC
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    have hm0 : 0 < M / (C : ℝ) := div_pos hM hCpos
    have hm1 : M / (C : ℝ) < 1 := (div_lt_one hCpos).2 hMC
    exact (moran_island_perronRoot k C hC (M / (C : ℝ)) hm0 hm1).1
  · apply hgap.congr
    intro C
    dsimp [c, n]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  · apply hrat.congr
    intro C
    dsimp [c, n]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring

/-! ## Symmetric exchangeable Cannings island and census-scaling obstruction -/

/-- Cyclic shift on `Fin C` with no modular-arithmetic typeclass dependency. -/
def shiftFin {C : ℕ} (r a : Fin C) : Fin C :=
  if h : a.val + r.val < C then ⟨a.val + r.val, h⟩ else ⟨a.val + r.val - C, by omega⟩

/-- The unique shift carrying `a` to `b` on `Fin C`. -/
def diffFin {C : ℕ} (a b : Fin C) : Fin C :=
  if h : a.val ≤ b.val then ⟨b.val - a.val, by omega⟩ else ⟨C + b.val - a.val, by omega⟩

private theorem shiftFin_injective {C : ℕ} (r : Fin C) : Function.Injective (shiftFin r) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold shiftFin at hv
  split_ifs at hv <;> (dsimp only at *; exact Fin.ext (by omega))

private theorem shiftFin_eq_iff {C : ℕ} (r a b : Fin C) :
    shiftFin r a = b ↔ r = diffFin a b := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    unfold shiftFin at hv
    apply Fin.ext
    unfold diffFin
    split_ifs at hv ⊢ <;> (dsimp only at *; omega)
  · rintro rfl
    apply Fin.ext
    unfold diffFin
    by_cases hab : a.val ≤ b.val
    · simp only [dite_eq_left hab, shiftFin]
      split_ifs <;> (dsimp only at *; omega)
    · simp only [dite_eq_right hab, shiftFin]
      split_ifs <;> (dsimp only at *; omega)

/-- Within-deme permutation shifting every deme cyclically by `r : Fin C`. -/
def shiftSlot {k C : ℕ} (r : Fin C) (x : Slot (ConstSizes k C)) : Slot (ConstSizes k C) :=
  ⟨x.1, shiftFin r x.2⟩

private theorem shiftSlot_injective {k C : ℕ} (r : Fin C) :
    Function.Injective (shiftSlot (k := k) r) := by
  intro x y h
  rcases x with ⟨dx, ax⟩
  rcases y with ⟨dy, ay⟩
  have hd : dx = dy := congrArg Sigma.fst h
  subst dy
  have ha : shiftFin r ax = shiftFin r ay := by
    simpa [shiftSlot] using h
  have := shiftFin_injective r ha
  subst this
  rfl

/-- Single-copy transition chain of the uniform within-deme permutation stage. -/
noncomputable def shiftSingleChain (k C : ℕ) (hC : 0 < C) :
    FinChain (Slot (ConstSizes k C)) where
  P x p := ∑ r : Fin C, if shiftSlot r x = p then (C : ℝ)⁻¹ else 0
  nonneg _ _ := Finset.sum_nonneg fun _ _ => by
    split_ifs
    · positivity
    · exact le_rfl
  row_sum x := by
    rw [Finset.sum_comm]
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hC0]

/-- Pair transition chain of the uniform within-deme permutation stage. -/
noncomputable def shiftPairChain (k C : ℕ) (hC : 0 < C) :
    FinChain (Slot (ConstSizes k C) × Slot (ConstSizes k C)) where
  P z w := ∑ r : Fin C, if (shiftSlot r z.1, shiftSlot r z.2) = w then (C : ℝ)⁻¹ else 0
  nonneg _ _ := Finset.sum_nonneg fun _ _ => by
    split_ifs
    · positivity
    · exact le_rfl
  row_sum z := by
    rw [Finset.sum_comm]
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hC0]

/-- Convex mixture `(1 - p) A + p B` of two finite Markov chains. -/
noncomputable def mixFinChain {S : Type*} [Fintype S] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : FinChain S) : FinChain S where
  P x y := (1 - p) * A.P x y + p * B.P x y
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (A.nonneg x y))
    (mul_nonneg hp0 (B.nonneg x y))
  row_sum x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.row_sum, B.row_sum]
    ring

/-- Lumped `2 × 2` killed pair kernel of the activated Cannings island mixture. -/
noncomputable def canningsKilledKernel (p n C m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p • wfKilledKernel n C m

/-- Physical backward pair chain of the activated Cannings island mixture. -/
noncomputable def canningsMixPairChain (k C : ℕ) (hC : 2 ≤ C)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FinChain (Slot (ConstSizes k C) × Slot (ConstSizes k C)) :=
  let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
    (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
  mixFinChain p hp0 hp1 (shiftPairChain k C (by omega))
    (WrightFisherIslandIbd.backwardChain K)

/-- Physical single-copy backward chain of the activated Cannings island mixture. -/
noncomputable def canningsMixSingleChain (k C : ℕ) (hC : 2 ≤ C)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FinChain (Slot (ConstSizes k C)) :=
  let K := WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
    (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1
  mixFinChain p hp0 hp1 (shiftSingleChain k C (by omega))
    (WrightFisherIslandIbd.assignmentChain K (fun e x => e x))

private theorem wf_single_entry {I : Type} [Fintype I] [DecidableEq I]
    (K : WrightFisherIslandIbd.ParentKernel I) (x p : I) :
    (WrightFisherIslandIbd.assignmentChain K (fun e i => e i)).P x p = K.mass x p := by
  let term (i j : I) := K.mass i j * (if i = x then (if j = p then 1 else 0) else 1)
  have he (e : I → I) :
      (if e x = p then WrightFisherIslandIbd.assignmentMass K e else 0) =
        ∏ i, term i (e i) := by
    simp only [term, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      WrightFisherIslandIbd.assignmentMass]
    split <;> simp_all
  change (∑ e : I → I, if e x = p then WrightFisherIslandIbd.assignmentMass K e else 0) = _
  rw [Finset.sum_congr rfl (fun e _ => he e), ← Fintype.prod_sum term,
    Finset.prod_eq_single x]
  · simp [term, mul_ite]
  · intro i _ hi
    simp [term, hi, K.normalized]
  · simp

/-- Matching unconditional migration `m = p * m_act` makes the single-copy transition
matrix of the Cannings mixture entrywise identical to Wright–Fisher at migration `m`. -/
theorem cannings_single_copy_match (k C : ℕ) (hC : 2 ≤ C)
    {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hm0 : 0 ≤ m) (hmp : m ≤ p)
    (x q : Slot (ConstSizes k C)) :
    (canningsMixSingleChain k C hC p hp0.le hp1 (m / p)
        (div_nonneg hm0 hp0.le) ((div_le_one hp0).2 hmp)).P x q =
      (WrightFisherIslandIbd.assignmentChain
        (WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
          (constSizes_pos hC) (two_le_card_fin k) m hm0 (hmp.trans hp1))
        (fun e i => e i)).P x q := by
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hshift :
      (shiftSingleChain k C (by omega)).P x q =
        if x.1 = q.1 then (C : ℝ)⁻¹ else 0 := by
    change (∑ r : Fin C, if shiftSlot r x = q then (C : ℝ)⁻¹ else 0) = _
    rcases x with ⟨dx, ax⟩
    rcases q with ⟨dq, aq⟩
    by_cases hd : dx = dq
    · subst dq
      rw [ite_eq_left rfl]
      have hiff (r : Fin C) :
          (shiftSlot (k := k) r ⟨dx, ax⟩ = ⟨dx, aq⟩) ↔ r = diffFin ax aq := by
        simpa [shiftSlot] using shiftFin_eq_iff r ax aq
      have hcongr :
          (∑ r : Fin C, if shiftSlot (k := k) r ⟨dx, ax⟩ = ⟨dx, aq⟩ then (C : ℝ)⁻¹ else 0) =
            ∑ r : Fin C, if r = diffFin ax aq then (C : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r = diffFin ax aq
        · rw [ite_eq_left ((hiff r).mpr hr), ite_eq_left hr]
        · rw [ite_eq_right (mt (hiff r).mp hr), ite_eq_right hr]
      rw [hcongr]
      simp
    · rw [ite_eq_right hd]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : shiftSlot (k := k) r ⟨dx, ax⟩ ≠ ⟨dq, aq⟩ :=
        fun h => hd (congrArg Sigma.fst h)
      simp [hne]
  change (1 - p) * (shiftSingleChain k C (by omega)).P x q +
      p * (WrightFisherIslandIbd.assignmentChain _ (fun e i => e i)).P x q = _
  rw [hshift, wf_single_entry, wf_single_entry]
  simp only [WrightFisherIslandIbd.islandParentKernel, parentMass, uniformWithin,
    symmetricMigration]
  by_cases hd : x.1 = q.1
  · simp only [ite_eq_left hd]
    field_simp [hp0.ne', hC0]
    ring
  · simp only [ite_eq_right hd, mul_zero, zero_add]
    field_simp [hp0.ne', hC0]

private theorem shiftPairChain_lumping (k C : ℕ) (hC : 2 ≤ C)
    (x : DistinctPair (ConstSizes k C)) (j : Fin 2) :
    (∑ y : DistinctPair (ConstSizes k C),
        if slotClass y.val.1 y.val.2 = j then
          killedPairMatrix (shiftPairChain k C (by omega)) x y
        else 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (slotClass x.val.1 x.val.2) j := by
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  simp only [killedPairMatrix]
  rw [sum_distinctPair (fun z =>
    if slotClass z.1 z.2 = j then (shiftPairChain k C (by omega)).P x.val z else 0)]
  change (∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
      if p ≠ q then
        if slotClass p q = j then
          ∑ r : Fin C, if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
            (C : ℝ)⁻¹ else 0
        else 0
      else 0) = _
  have hswap :
      (∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
          if p ≠ q then
            if slotClass p q = j then
              ∑ r : Fin C, if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
                (C : ℝ)⁻¹ else 0
            else 0
          else 0) =
        ∑ r : Fin C,
          if shiftSlot r x.val.1 ≠ shiftSlot r x.val.2 ∧
              slotClass (shiftSlot r x.val.1) (shiftSlot r x.val.2) = j then
            (C : ℝ)⁻¹
          else 0 := by
    have hinner (p q : Slot (ConstSizes k C)) :
        (if p ≠ q then
          if slotClass p q = j then
            ∑ r : Fin C, if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
              (C : ℝ)⁻¹ else 0
          else 0
        else 0) =
          ∑ r : Fin C,
            if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
              if p ≠ q ∧ slotClass p q = j then (C : ℝ)⁻¹ else 0
            else 0 := by
      by_cases hpq : p ≠ q <;> by_cases hj : slotClass p q = j <;> simp [hpq, hj]
    simp_rw [hinner]
    calc
      _ = ∑ p : Slot (ConstSizes k C), ∑ r : Fin C, ∑ q : Slot (ConstSizes k C),
            if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
              if p ≠ q ∧ slotClass p q = j then (C : ℝ)⁻¹ else 0
            else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin C, ∑ p : Slot (ConstSizes k C), ∑ q : Slot (ConstSizes k C),
            if (shiftSlot r x.val.1, shiftSlot r x.val.2) = (p, q) then
              if p ≠ q ∧ slotClass p q = j then (C : ℝ)⁻¹ else 0
            else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (shiftSlot r x.val.1)]
        · rw [Finset.sum_eq_single (shiftSlot r x.val.2)]
          · simp
          · intro q _ hq
            simp [Ne.symm hq]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [Ne.symm hp]
        · intro h
          exact absurd (Finset.mem_univ _) h
  rw [hswap]
  have hconst (r : Fin C) :
      (if shiftSlot r x.val.1 ≠ shiftSlot r x.val.2 ∧
          slotClass (shiftSlot r x.val.1) (shiftSlot r x.val.2) = j then
        (C : ℝ)⁻¹
      else 0) =
        if slotClass x.val.1 x.val.2 = j then (C : ℝ)⁻¹ else 0 := by
    have hne : shiftSlot r x.val.1 ≠ shiftSlot r x.val.2 :=
      fun h => x.property (shiftSlot_injective r h)
    have hcls : slotClass (shiftSlot r x.val.1) (shiftSlot r x.val.2) =
        slotClass x.val.1 x.val.2 := rfl
    simp [hne, hcls]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply]
  by_cases hj : slotClass x.val.1 x.val.2 = j
  · simp [hj, hC0]
  · simp [hj]

/-- The physical backward Cannings mixture pair chain lumps exactly onto
`canningsKilledKernel`. -/
theorem cannings_island_killed_lumping (k C : ℕ) (hC : 2 ≤ C)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x : DistinctPair (ConstSizes k C)) (j : Fin 2) :
    (∑ y : DistinctPair (ConstSizes k C),
        if slotClass y.val.1 y.val.2 = j then
          killedPairMatrix (canningsMixPairChain k C hC p hp0 hp1 m hm0 hm1) x y
        else 0) =
      canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m (slotClass x.val.1 x.val.2) j := by
  have hsplit :
      (∑ y : DistinctPair (ConstSizes k C),
          if slotClass y.val.1 y.val.2 = j then
            killedPairMatrix (canningsMixPairChain k C hC p hp0 hp1 m hm0 hm1) x y
          else 0) =
        (1 - p) * (∑ y : DistinctPair (ConstSizes k C),
            if slotClass y.val.1 y.val.2 = j then
              killedPairMatrix (shiftPairChain k C (by omega)) x y
            else 0) +
          p * (∑ y : DistinctPair (ConstSizes k C),
            if slotClass y.val.1 y.val.2 = j then
              killedPairMatrix
                (WrightFisherIslandIbd.backwardChain
                  (WrightFisherIslandIbd.islandParentKernel (ConstSizes k C)
                    (constSizes_pos hC) (two_le_card_fin k) m hm0 hm1)) x y
            else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hj : slotClass y.val.1 y.val.2 = j
    · simp only [ite_eq_left hj, killedPairMatrix, canningsMixPairChain, mixFinChain]
    · simp only [ite_eq_right hj, mul_zero, add_zero]
  rw [hsplit, shiftPairChain_lumping k C hC x j,
    wf_island_killed_lumping k C hC m hm0 hm1 x j]
  unfold canningsKilledKernel
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Full physical distinct-pair Perron root identification for the Cannings island mixture. -/
theorem cannings_island_perronRoot (k C : ℕ) (hC : 2 ≤ C)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    IsPerronRoot
      (killedPairMatrix (canningsMixPairChain k C hC p hp0.le hp1 m hm0.le hm1.le))
      (perronRoot2 (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m)) ∧
    IsPerronRoot (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m)
      (perronRoot2 (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m)) := by
  have hn : (2 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨h00, h11, h01, h10⟩ := wfKilledKernel_nonneg_offdiag_pos hn hCr hm0 hm1
  have h00' : 0 ≤ canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m 0 0 := by
    unfold canningsKilledKernel
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    nlinarith
  have h11' : 0 ≤ canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m 1 1 := by
    unfold canningsKilledKernel
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    nlinarith
  have h01' : 0 < canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m 0 1 := by
    unfold canningsKilledKernel
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, mul_zero, zero_add]
    exact mul_pos hp0 h01
  have h10' : 0 < canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m 1 0 := by
    unfold canningsKilledKernel
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_zero, zero_add]
    exact mul_pos hp0 h10
  refine ⟨?_, perronRoot2_isPerronRoot h00' h11' h01' h10'⟩
  let B := canningsMixPairChain k C hC p hp0.le hp1 m hm0.le hm1.le
  exact isPerronRoot_of_lumping (killedPairMatrix B) (killedPairMatrix_nonneg B)
    (fun x => slotClass x.val.1 x.val.2)
    (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m)
    (cannings_island_killed_lumping k C hC p hp0.le hp1 m hm0.le hm1.le) h01' h10'

/-- Eigenvalue effective size of the Cannings island (positive local-clock family).
For any activation probability `p ∈ (0, 1]` (including Wright–Fisher at `p = 1`),
scaling conditional migration as `m_act = M / (2 C)` (unconditional migration
`m = (M / 2) * (p / C)`) yields convergence in the local coalescent clock `C / p`.
Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151. -/
theorem effective_size_eigenvalue_cannings_structure (k : ℕ)
    {p M : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) :
    0 < slowDecay k M ∧
    (∀ (C : ℕ) (hC : 2 ≤ C) (hMC : M < 2 * (C : ℝ)),
      let m := M / (2 * (C : ℝ))
      IsPerronRoot
        (killedPairMatrix (canningsMixPairChain k C hC p hp0.le hp1 m (by positivity)
          (div_two_mul_le_one hC hMC)))
        (perronRoot2 (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) m))) ∧
    Tendsto (fun C : ℕ =>
        ((C : ℝ) / p) *
          (1 - perronRoot2
            (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ))))))
      atTop (𝓝 (slowDecay k M)) ∧
    Tendsto (fun C : ℕ =>
        (1 / (1 - perronRoot2
            (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ)))))) /
          ((C : ℝ) / p))
      atTop (𝓝 (slowDecay k M)⁻¹) := by
  obtain ⟨hpos, _, hgap, hrat⟩ := effective_size_eigenvalue_wf_haploid_structure k hM
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro C hC hMC
    have h2C : 0 < 2 * (C : ℝ) := by
      have : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
      linarith
    have hm0 : 0 < M / (2 * (C : ℝ)) := div_pos hM h2C
    have hm1 : M / (2 * (C : ℝ)) < 1 := (div_lt_one h2C).2 hMC
    exact (cannings_island_perronRoot k C hC p hp0 hp1 (M / (2 * (C : ℝ))) hm0 hm1).1
  · apply hgap.congr
    intro C
    unfold canningsKilledKernel
    rw [one_sub_perronRoot2_affine_mix hp0]
    generalize perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ)))) = ρ
    calc
      (C : ℝ) * (1 - ρ) = (C : ℝ) * (p⁻¹ * p) * (1 - ρ) := by
        rw [inv_mul_cancel₀ hp0.ne', mul_one]
      _ = ((C : ℝ) / p) * (p * (1 - ρ)) := by
        simp only [div_eq_mul_inv]
        ring
  · apply hrat.congr
    intro C
    unfold canningsKilledKernel
    rw [one_sub_perronRoot2_affine_mix hp0]
    generalize perronRoot2 (wfKilledKernel ((k : ℝ) + 2) (C : ℝ) (M / (2 * (C : ℝ)))) = ρ
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    calc
      (1 : ℝ) * (1 - ρ)⁻¹ * (C : ℝ)⁻¹ = (p⁻¹ * p) * ((1 - ρ)⁻¹ * (C : ℝ)⁻¹) := by
        rw [inv_mul_cancel₀ hp0.ne', one_mul, one_mul]
      _ = _ := by ring

/-- General Cannings census-scaling obstruction: keeping the Wright–Fisher census
scaling `m = M / (2 C)` fixed while lowering the activation probability `p ∈ (0, 1)`
preserves the single-copy transition matrix entrywise yet strictly lowers the
limiting local-deme-normalized spectral effective-size ratio to `(slowDecay k (M / p))⁻¹`. -/
theorem cannings_census_scaling_obstruction (k : ℕ)
    {p M : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 0 < M) :
    Tendsto (fun C : ℕ =>
        (1 / (1 - perronRoot2
            (canningsKilledKernel p ((k : ℝ) + 2) (C : ℝ) ((M / p) / (2 * (C : ℝ)))))) /
          ((C : ℝ) / p))
      atTop (𝓝 (slowDecay k (M / p))⁻¹) ∧
    (slowDecay k (M / p))⁻¹ < (slowDecay k M)⁻¹ := by
  have hMp : 0 < M / p := div_pos hM hp0
  have hMlt : M < M / p := (lt_div_iff₀ hp0).2 (by nlinarith)
  refine ⟨(effective_size_eigenvalue_cannings_structure k hp0 hp1.le hMp).2.2.2, ?_⟩
  exact inv_strictAnti₀ (slowDecay_pos k hM) (slowDecay_strictMono k hM hMlt)

/-- Concrete `n = 2, C = 2, M = 1/2, p = 1/2` Cannings obstruction witness:
identical complete single-copy path laws (`IslandTaggedParentNonidentifiability`),
distinct killed pair kernels, separated Perron roots, separated finite inverse gaps,
and separated limiting spectral effective-size ratios `2 + √2` vs `(3 + √5) / 2`. -/
theorem cannings_finite_obstruction_n2_C2 :
    (∀ x, IslandTaggedParentNonidentifiability.taggedMixture.pathLaw x =
      (IslandTaggedParentNonidentifiability.taggedWF
        IslandTaggedParentNonidentifiability.independentParent).pathLaw x) ∧
    wfKilledKernel 2 2 (1 / 8) = ![![25 / 64, 7 / 32], ![7 / 64, 25 / 32]] ∧
    canningsKilledKernel (1 / 2) 2 2 (1 / 4) = ![![21 / 32, 3 / 16], ![3 / 32, 13 / 16]] ∧
    perronRoot2 (wfKilledKernel 2 2 (1 / 8)) = (75 + Real.sqrt 1017) / 128 ∧
    perronRoot2 (canningsKilledKernel (1 / 2) 2 2 (1 / 4)) = (47 + Real.sqrt 97) / 64 ∧
    perronRoot2 (wfKilledKernel 2 2 (1 / 8)) < 7 / 8 ∧
    7 / 8 < perronRoot2 (canningsKilledKernel (1 / 2) 2 2 (1 / 4)) ∧
    (1 / (1 - perronRoot2 (canningsKilledKernel (1 / 2) 2 2 (1 / 4)))) / 4 <
      (1 / (1 - perronRoot2 (wfKilledKernel 2 2 (1 / 8)))) / 2 ∧
    (slowDecay 0 1)⁻¹ = (3 + Real.sqrt 5) / 2 ∧
    (slowDecay 0 (1 / 2))⁻¹ = 2 + Real.sqrt 2 ∧
    (slowDecay 0 1)⁻¹ < (slowDecay 0 (1 / 2))⁻¹ := by
  have hwf : wfKilledKernel 2 2 (1 / 8) = ![![25 / 64, 7 / 32], ![7 / 64, 25 / 32]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [wfKilledKernel, wfCommonSame, wfCommonDiff]
  have hmix :
      canningsKilledKernel (1 / 2) 2 2 (1 / 4) = ![![21 / 32, 3 / 16], ![3 / 32, 13 / 16]] := by
    rw [canningsKilledKernel, wf_haploid_finite_witness_n2_N2_M1.1]
    ext i j
    fin_cases i <;> fin_cases j
    · change (1 - 1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (5 / 16) = 21 / 32; norm_num
    · change (1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (3 / 8) = 3 / 16; norm_num
    · change (1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (3 / 16) = 3 / 32; norm_num
    · change (1 - 1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (5 / 8) = 13 / 16; norm_num
  have hrWF : perronRoot2 (wfKilledKernel 2 2 (1 / 8)) = (75 + Real.sqrt 1017) / 128 := by
    rw [hwf]
    unfold perronRoot2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdisc : ((25 / 64 : ℝ) - 25 / 32) ^ 2 + 4 * (7 / 32) * (7 / 64) =
        (1 / 64 : ℝ) ^ 2 * 1017 := by norm_num
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have hrMix :
      perronRoot2 (canningsKilledKernel (1 / 2) 2 2 (1 / 4)) = (47 + Real.sqrt 97) / 64 := by
    rw [hmix]
    unfold perronRoot2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdisc : ((21 / 32 : ℝ) - 13 / 16) ^ 2 + 4 * (3 / 16) * (3 / 32) =
        (1 / 32 : ℝ) ^ 2 * 97 := by norm_num
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have h1017 := Real.sq_sqrt (show (0 : ℝ) ≤ 1017 by norm_num)
  have h97 := Real.sq_sqrt (show (0 : ℝ) ≤ 97 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1017_lt : Real.sqrt 1017 < 37 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 37) hge 2
    nlinarith
  have h1017_gt : (95 / 3 : ℝ) < Real.sqrt 1017 := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 1017) hle 2
    nlinarith
  have h97_gt : (9 : ℝ) < Real.sqrt 97 := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 97) hle 2
    nlinarith
  have h97_lt : Real.sqrt 97 < 89 / 9 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89 / 9) hge 2
    nlinarith
  have h5_lt : Real.sqrt 5 < 3 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 2
    nlinarith
  have h2_gt : (1 : ℝ) < Real.sqrt 2 := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
    nlinarith
  have hlim1 : (slowDecay 0 1)⁻¹ = (3 + Real.sqrt 5) / 2 := by
    have hs : slowDecay 0 1 = (3 - Real.sqrt 5) / 2 := by
      unfold slowDecay rejoiningRate
      norm_num
    rw [hs, inv_div]
    have hne : 3 - Real.sqrt 5 ≠ 0 := by linarith
    field_simp [hne]
    nlinarith
  have hlim2 : (slowDecay 0 (1 / 2))⁻¹ = 2 + Real.sqrt 2 := by
    have hs : slowDecay 0 (1 / 2) = (2 - Real.sqrt 2) / 2 := by
      unfold slowDecay rejoiningRate
      norm_num
    rw [hs, inv_div]
    have h2_lt : Real.sqrt 2 < 2 := by
      by_contra! hge
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 2
      nlinarith
    have hne : 2 - Real.sqrt 2 ≠ 0 := by linarith
    field_simp [hne]
    nlinarith
  refine ⟨IslandTaggedParentNonidentifiability.tagged_path_eq, hwf, hmix, hrWF, hrMix,
    ?_, ?_, ?_, hlim1, hlim2, ?_⟩
  · rw [hrWF]; linarith
  · rw [hrMix]; linarith
  · rw [hrWF, hrMix]
    have hd1 : 0 < 17 - Real.sqrt 97 := by linarith
    have hd2 : 0 < 53 - Real.sqrt 1017 := by linarith
    have hleft : (1 / (1 - (47 + Real.sqrt 97) / 64)) / 4 < 9 / 4 := by
      have hsub : 1 - (47 + Real.sqrt 97) / 64 = (17 - Real.sqrt 97) / 64 := by ring
      have heq : (1 / (1 - (47 + Real.sqrt 97) / 64)) / 4 = 16 / (17 - Real.sqrt 97) := by
        rw [hsub]
        field_simp [hd1.ne']
        ring
      rw [heq, div_lt_iff₀ hd1]
      linarith
    have hright : (3 : ℝ) < (1 / (1 - (75 + Real.sqrt 1017) / 128)) / 2 := by
      have hsub : 1 - (75 + Real.sqrt 1017) / 128 = (53 - Real.sqrt 1017) / 128 := by ring
      have heq : (1 / (1 - (75 + Real.sqrt 1017) / 128)) / 2 = 64 / (53 - Real.sqrt 1017) := by
        rw [hsub]
        field_simp [hd2.ne']
        ring
      rw [heq, lt_div_iff₀ hd2]
      linarith
    linarith
  · rw [hlim1, hlim2]
    linarith

end Rhone.Statistics.FiniteIslandEigenvalue
