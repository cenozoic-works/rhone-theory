/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IdentityByDescent.WrightFisherIslandFounderIbd
public import Rhone.Coalescent.Structured.StructuredMoranIbd
public import Rhone.Statistics.Structured.IslandSourceNormalizedEffectiveSize
public import Rhone.MarkovChain.EffectiveSize
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite symmetric-island inbreeding effective size limits and witnesses

Inbreeding effective size of haploid and diploid Wright–Fisher, Moran, and Cannings islands,
computed on the finite pedigree chains in `WrightFisherIslandFounderIbd` and `StructuredMoranIbd`,
linked to the symmetric-island diffusion limit in
`IslandSourceNormalizedEffectiveSize`.

The pair separation/rejoining convention is `M`, `gamma = M/(n-1)`. The models are the
Wright–Fisher island (haploid `C = N`, diploid `C = 2N`), the Moran island (on
the local per-deme event clock), and the `p`-mixture Cannings island, showing
both convergence to `n` relative to local-deme inbreeding effective size
`N_e^{i,loc} = C/p` and the census-normalization separation `n/p ≠ n` for `p < 1`.

Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151;
sec. 4.6.3, eq. (4.17), pp. 153–154. -/

@[expose] public section

namespace Rhone.Coalescent.FiniteIslandInbreedingEffective

open Finset Filter Topology
open Rhone.MarkovChain Rhone.MarkovChain.EffectiveSize Rhone.MarkovChain.StructuredIbd
open Rhone.Coalescent.WrightFisherIslandIbd
open Rhone.Coalescent.StructuredMoranIbd
open Rhone.Statistics.IslandSourceNormalizedEffectiveSize

set_option linter.unusedSectionVars false

/-! ## Uniform distinct-pair counting across `n` demes of `C` copies -/

/-- Constant deme-size profile assigning `C` gene copies to each of `n` demes. -/
def uniformDemeSizes (n C : ℕ) : Fin n → ℕ := fun _ => C

private theorem sum_distinctPair_eq {D : Type} [Fintype D] [DecidableEq D]
    (sz : D → ℕ) (f : Slot sz × Slot sz → ℝ) :
    (∑ xy : DistinctPair sz, f xy.val) =
      ∑ x : Slot sz, ∑ y : Slot sz, if x ≠ y then f (x, y) else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun xy : Slot sz × Slot sz => xy.1 ≠ xy.2)
    (by intro xy; simp) f]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Exact sum of a deme-relation observable over all ordered distinct pairs in
`n` demes of `C` copies each. -/
theorem sum_island_distinct_pairs (n C : ℕ) (sameVal diffVal : ℝ) :
    (∑ x : Slot (uniformDemeSizes n C), ∑ y : Slot (uniformDemeSizes n C),
      if x ≠ y then (if x.1 = y.1 then sameVal else diffVal) else 0) =
      (n : ℝ) * (C : ℝ) * ((C : ℝ) - 1) * sameVal +
        (n : ℝ) * ((n : ℝ) - 1) * (C : ℝ) * (C : ℝ) * diffVal := by
  have hcardC (d : Fin n) : (Finset.univ : Finset (Fin (uniformDemeSizes n C d))).card = C := by
    rw [Finset.card_univ, Fintype.card_fin]
    rfl
  rw [Fintype.sum_sigma]
  have hinner (d1 : Fin n) (k1 : Fin (uniformDemeSizes n C d1)) :
      (∑ y : Slot (uniformDemeSizes n C),
        if (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ y then
          (if d1 = y.1 then sameVal else diffVal)
        else 0) =
        ((C : ℝ) - 1) * sameVal + ((n : ℝ) - 1) * (C : ℝ) * diffVal := by
    rw [Fintype.sum_sigma]
    have hd (d2 : Fin n) :
        (∑ k2 : Fin (uniformDemeSizes n C d2),
          if (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ ⟨d2, k2⟩ then
            (if d1 = d2 then sameVal else diffVal)
          else 0) =
          if d1 = d2 then ((C : ℝ) - 1) * sameVal else (C : ℝ) * diffVal := by
      by_cases h12 : d1 = d2
      · subst h12
        have hterm (k2 : Fin (uniformDemeSizes n C d1)) :
            (if (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ ⟨d1, k2⟩ then sameVal else 0) =
              sameVal - (if k1 = k2 then sameVal else 0) := by
          by_cases hk : k1 = k2
          · subst hk; simp
          · have hne : (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ ⟨d1, k2⟩ := by
              intro h; cases h; exact hk rfl
            simp [hne, hk]
        simp only [↓reduceIte]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcardC d1, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr (fun h => (h (Finset.mem_univ k1)).elim), nsmul_eq_mul]
        ring
      · have hne (k2 : Fin (uniformDemeSizes n C d2)) :
            (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ ⟨d2, k2⟩ := by
          intro h; exact h12 (congrArg Sigma.fst h)
        simp only [h12, ↓reduceIte]
        have hterm (k2 : Fin (uniformDemeSizes n C d2)) :
            (if (⟨d1, k1⟩ : Slot (uniformDemeSizes n C)) ≠ ⟨d2, k2⟩ then diffVal else 0) =
              diffVal := by simp [hne k2]
        simp_rw [hterm]
        rw [Finset.sum_const, hcardC d2, nsmul_eq_mul]
    simp_rw [hd]
    have hsplit (d2 : Fin n) :
        (if d1 = d2 then ((C : ℝ) - 1) * sameVal else (C : ℝ) * diffVal) =
          (C : ℝ) * diffVal +
            if d1 = d2 then ((C : ℝ) - 1) * sameVal - (C : ℝ) * diffVal else 0 := by
      by_cases h12 : d1 = d2 <;> simp [h12]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.sum_ite_eq, nsmul_eq_mul]
    ring
  simp_rw [hinner]
  have houter (d1 : Fin n) :
      (∑ _k1 : Fin (uniformDemeSizes n C d1),
        (((C : ℝ) - 1) * sameVal + ((n : ℝ) - 1) * (C : ℝ) * diffVal)) =
        (C : ℝ) * (((C : ℝ) - 1) * sameVal + ((n : ℝ) - 1) * (C : ℝ) * diffVal) := by
    rw [Finset.sum_const, hcardC d1, nsmul_eq_mul]
  simp_rw [houter]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem card_island_distinctPair (n C : ℕ) :
    (Fintype.card (DistinctPair (uniformDemeSizes n C)) : ℝ) =
      (n : ℝ) * (C : ℝ) * ((n : ℝ) * (C : ℝ) - 1) := by
  have h1 : (Fintype.card (DistinctPair (uniformDemeSizes n C)) : ℝ) =
      ∑ xy : DistinctPair (uniformDemeSizes n C), (fun _ => (1 : ℝ)) xy.val := by simp
  rw [h1, sum_distinctPair_eq (uniformDemeSizes n C) (fun _ => (1 : ℝ))]
  have h2 := sum_island_distinct_pairs n C 1 1
  simp only [ite_self] at h2
  rw [h2]
  ring

/-- Probability that a uniformly sampled ordered distinct pair lies in the same deme. -/
noncomputable def islandSameDemeProb (n C : ℕ) : ℝ :=
  (∑ xy : DistinctPair (uniformDemeSizes n C),
    if xy.val.1.1 = xy.val.2.1 then (1 : ℝ) else 0) /
    (Fintype.card (DistinctPair (uniformDemeSizes n C)) : ℝ)

theorem islandSameDemeProb_eq {n C : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ C) :
    islandSameDemeProb n C = ((C : ℝ) - 1) / ((n : ℝ) * (C : ℝ) - 1) := by
  unfold islandSameDemeProb
  rw [sum_distinctPair_eq (uniformDemeSizes n C)
      (fun p => if p.1.1 = p.2.1 then (1 : ℝ) else 0),
    sum_island_distinct_pairs n C 1 0, card_island_distinctPair]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  field_simp [hn0, hC0]
  ring

/-- Exact limit `P(same deme) = (C - 1) / (n C - 1) -> 1 / n` as `C -> ∞`. -/
theorem tendsto_islandSameDemeProb {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun C : ℕ => islandSameDemeProb n C) atTop (𝓝 (1 / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h0 : Tendsto (fun C : ℕ => (1 : ℝ) / (C : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun C : ℕ => (1 : ℝ) - 1 / (C : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h0
  have hden : Tendsto (fun C : ℕ => (n : ℝ) - 1 / (C : ℝ)) atTop (𝓝 (n : ℝ)) := by
    simpa using tendsto_const_nhds.sub h0
  have hlim : Tendsto (fun C : ℕ => ((1 : ℝ) - 1 / (C : ℝ)) / ((n : ℝ) - 1 / (C : ℝ)))
      atTop (𝓝 (1 / (n : ℝ))) := hnum.div hden hn0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with C hC
  rw [islandSameDemeProb_eq (by omega) hC]
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hden0 : (n : ℝ) * (C : ℝ) - 1 ≠ 0 := by nlinarith
  have hden1 : (n : ℝ) - 1 / (C : ℝ) ≠ 0 := by
    have : 1 / (C : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < C)]
      exact hCr
    linarith
  field_simp [hC0, hden0, hden1]

/-! ## Wright–Fisher symmetric island: haploid (`C = N`) and diploid (`C = 2N`) -/

/-- Probability that two lineages in the same deme share a parent deme under
symmetric migration `m` among `n` demes. -/
noncomputable def wfSameParentDemeProb (n : ℕ) (m : ℝ) : ℝ :=
  (1 - m) ^ 2 + m ^ 2 / ((n : ℝ) - 1)

/-- Probability that two lineages in different demes share a parent deme under
symmetric migration `m` among `n` demes. -/
noncomputable def wfDiffParentDemeProb (n : ℕ) (m : ℝ) : ℝ :=
  2 * m * (1 - m) / ((n : ℝ) - 1) + ((n : ℝ) - 2) * m ^ 2 / ((n : ℝ) - 1) ^ 2

theorem wfSameParentDemeProb_add_diff {n : ℕ} (hn : 2 ≤ n) (m : ℝ) :
    wfSameParentDemeProb n m + ((n : ℝ) - 1) * wfDiffParentDemeProb n m = 1 := by
  unfold wfSameParentDemeProb wfDiffParentDemeProb
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn1]
  ring

theorem wfSameParentDemeProb_sq_decomp {n : ℕ} (hn : 2 ≤ n) (m : ℝ) :
    wfSameParentDemeProb n m =
      1 / (n : ℝ) + ((n : ℝ) / ((n : ℝ) - 1)) * (m - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
  unfold wfSameParentDemeProb
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  ring

theorem wfSameParentDemeProb_le_one {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    wfSameParentDemeProb n m ≤ 1 := by
  unfold wfSameParentDemeProb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : m ^ 2 / ((n : ℝ) - 1) ≤ m ^ 2 := div_le_self (sq_nonneg m) hn1
  have h2 : (1 - m) ^ 2 + m ^ 2 ≤ 1 := by nlinarith
  linarith

private theorem sum_symmetricMigration_mul_self {n : ℕ} (hn : 2 ≤ n) (m : ℝ) (i : Fin n) :
    (∑ u : Fin n, symmetricMigration m i u * symmetricMigration m i u) =
      wfSameParentDemeProb n m := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne0 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : symmetricMigration m i i * symmetricMigration m i i = (1 - m) ^ 2 := by
    simp [symmetricMigration, sq]
  have hoff : (∑ u ∈ Finset.univ.erase i,
      symmetricMigration m i u * symmetricMigration m i u) =
      ((n : ℝ) - 1) * (m / ((n : ℝ) - 1)) ^ 2 := by
    calc
      _ = ∑ _u ∈ Finset.univ.erase i, (m / ((n : ℝ) - 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hiu : i ≠ u := (Finset.ne_of_mem_erase hu).symm
        simp [symmetricMigration, hiu, Fintype.card_fin, hn1, sq]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn1]
  rw [hdiag, hoff]
  unfold wfSameParentDemeProb
  field_simp [hne0]

private theorem sum_symmetricMigration_mul_ne {n : ℕ} (hn : 2 ≤ n) (m : ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ u : Fin n, symmetricMigration m i u * symmetricMigration m j u) =
      wfDiffParentDemeProb n m := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hne0 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hjmem]
  have hi_term : symmetricMigration m i i * symmetricMigration m j i =
      (1 - m) * (m / ((n : ℝ) - 1)) := by
    simp [symmetricMigration, hij.symm, Fintype.card_fin, hn1]
  have hj_term : symmetricMigration m i j * symmetricMigration m j j =
      (m / ((n : ℝ) - 1)) * (1 - m) := by
    simp [symmetricMigration, hij, Fintype.card_fin, hn1]
  have hrest : (∑ u ∈ (Finset.univ.erase i).erase j,
      symmetricMigration m i u * symmetricMigration m j u) =
      ((n : ℝ) - 2) * (m / ((n : ℝ) - 1)) ^ 2 := by
    calc
      _ = ∑ _u ∈ (Finset.univ.erase i).erase j, (m / ((n : ℝ) - 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have huj : u ≠ j := Finset.ne_of_mem_erase hu
        have hui : u ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        simp [symmetricMigration, hui.symm, huj.symm, Fintype.card_fin, hn1, sq]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hjmem,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show n - 1 - 1 = n - 2 by omega, hn2]
  rw [hi_term, hj_term, hrest]
  unfold wfDiffParentDemeProb
  field_simp [hne0]
  ring

/-- Uniform distinct-pair one-generation coalescence probability of the
Wright–Fisher symmetric-island pedigree (`WrightFisherIslandIbd.backwardChain`). -/
noncomputable def wfIslandUniformMergeProb (n C : ℕ) (m : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 2 ≤ C ∧ 0 ≤ m ∧ m ≤ 1 then
    let K := islandParentKernel (uniformDemeSizes n C)
      (fun _ => by have := h.2.1; dsimp only [uniformDemeSizes]; omega)
      (by simpa [Fintype.card_fin] using h.1) m h.2.2.1 h.2.2.2
    (∑ xy : DistinctPair (uniformDemeSizes n C),
      (WrightFisherIslandIbd.backwardChain K).expect
        (fun pq => if pq.1 = pq.2 then (1 : ℝ) else 0) xy.val) /
      (Fintype.card (DistinctPair (uniformDemeSizes n C)) : ℝ)
  else 0

/-- Exact closed form for the uniform distinct-pair coalescence probability on
the Wright–Fisher symmetric-island pedigree. -/
theorem wfIslandUniformMergeProb_eq {n C : ℕ} (hn : 2 ≤ n) (hC : 2 ≤ C)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    wfIslandUniformMergeProb n C m =
      ((C : ℝ) - wfSameParentDemeProb n m) /
        ((C : ℝ) * ((n : ℝ) * (C : ℝ) - 1)) := by
  have hcond : 2 ≤ n ∧ 2 ≤ C ∧ 0 ≤ m ∧ m ≤ 1 := ⟨hn, hC, hm0, hm1⟩
  unfold wfIslandUniformMergeProb
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  dsimp only
  have hpair (xy : DistinctPair (uniformDemeSizes n C)) :
      (WrightFisherIslandIbd.backwardChain
        (islandParentKernel (uniformDemeSizes n C)
          (fun _ => by dsimp only [uniformDemeSizes]; omega)
          (by simpa [Fintype.card_fin] using hn) m hm0 hm1)).expect
        (fun pq => if pq.1 = pq.2 then (1 : ℝ) else 0) xy.val =
        if xy.val.1.1 = xy.val.2.1 then wfSameParentDemeProb n m / (C : ℝ)
        else wfDiffParentDemeProb n m / (C : ℝ) := by
    rcases xy with ⟨⟨x, y⟩, hxy⟩
    rw [one_generation_merge_probability (fun _ => by dsimp only [uniformDemeSizes]; omega)
      (by simpa [Fintype.card_fin] using hn) m hm0 hm1 hxy]
    simp only [uniformDemeSizes, ← Finset.sum_div]
    by_cases hd : x.1 = y.1
    · simp only [hd, ↓reduceIte]
      rw [sum_symmetricMigration_mul_self hn m y.1]
    · simp only [hd, ↓reduceIte]
      rw [sum_symmetricMigration_mul_ne hn m hd]
  rw [Finset.sum_congr rfl fun xy _ => hpair xy,
    sum_distinctPair_eq (uniformDemeSizes n C)
      (fun pq => if pq.1.1 = pq.2.1 then wfSameParentDemeProb n m / (C : ℝ)
        else wfDiffParentDemeProb n m / (C : ℝ)),
    sum_island_distinct_pairs n C (wfSameParentDemeProb n m / (C : ℝ))
      (wfDiffParentDemeProb n m / (C : ℝ)),
    card_island_distinctPair]
  have hsum := wfSameParentDemeProb_add_diff hn m
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hden0 : (n : ℝ) * (C : ℝ) - 1 ≠ 0 := by
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    nlinarith
  have hnum : (n : ℝ) * (C : ℝ) * ((C : ℝ) - 1) * (wfSameParentDemeProb n m / (C : ℝ)) +
      (n : ℝ) * ((n : ℝ) - 1) * (C : ℝ) * (C : ℝ) * (wfDiffParentDemeProb n m / (C : ℝ)) =
      (n : ℝ) * ((C : ℝ) - wfSameParentDemeProb n m) := by
    have h1 : (n : ℝ) * (C : ℝ) * ((C : ℝ) - 1) * (wfSameParentDemeProb n m / (C : ℝ)) =
        (n : ℝ) * ((C : ℝ) - 1) * wfSameParentDemeProb n m := by
      field_simp [hC0]
    have h2 : (n : ℝ) * ((n : ℝ) - 1) * (C : ℝ) * (C : ℝ) *
        (wfDiffParentDemeProb n m / (C : ℝ)) =
        (n : ℝ) * (C : ℝ) * (((n : ℝ) - 1) * wfDiffParentDemeProb n m) := by
      field_simp [hC0]
    rw [h1, h2]
    linear_combination (n : ℝ) * (C : ℝ) * hsum
  rw [hnum]
  field_simp [hn0, hC0, hden0]

/-- Gene-copy inbreeding effective size ratio `N_e^i / C = (1 / c_WF) / C`
relative to local-deme size `C`. -/
noncomputable def wfHaploidInbreedingRatio (n C : ℕ) (m : ℝ) : ℝ :=
  (1 / wfIslandUniformMergeProb n C m) / (C : ℝ)

theorem wfHaploidInbreedingRatio_eq {n C : ℕ} (hn : 2 ≤ n) (hC : 2 ≤ C)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    wfHaploidInbreedingRatio n C m =
      ((n : ℝ) * (C : ℝ) - 1) / ((C : ℝ) - wfSameParentDemeProb n m) := by
  unfold wfHaploidInbreedingRatio
  rw [wfIslandUniformMergeProb_eq hn hC hm0 hm1]
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have has1 : wfSameParentDemeProb n m ≤ 1 := wfSameParentDemeProb_le_one hn hm0 hm1
  have hsub : (C : ℝ) - wfSameParentDemeProb n m ≠ 0 := by linarith
  have hden : (n : ℝ) * (C : ℝ) - 1 ≠ 0 := by nlinarith
  field_simp [hC0, hsub, hden]

/-- For every finite symmetric WF island, `N_e^i / C ≥ n`, with strict
inequality whenever `m ≠ (n - 1) / n`. -/
theorem wfHaploidInbreedingRatio_gt_of_ne {n C : ℕ} (hn : 2 ≤ n) (hC : 2 ≤ C)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hm : m ≠ ((n : ℝ) - 1) / (n : ℝ)) :
    (n : ℝ) < wfHaploidInbreedingRatio n C m := by
  rw [wfHaploidInbreedingRatio_eq hn hC hm0 hm1]
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have has1 : wfSameParentDemeProb n m ≤ 1 := wfSameParentDemeProb_le_one hn hm0 hm1
  have hpos : 0 < (C : ℝ) - wfSameParentDemeProb n m := by linarith
  rw [lt_div_iff₀ hpos]
  have hsq : wfSameParentDemeProb n m =
      1 / (n : ℝ) + ((n : ℝ) / ((n : ℝ) - 1)) * (m - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 :=
    wfSameParentDemeProb_sq_decomp hn m
  have hdiff_pos : 0 < (m - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
  have hcoef_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have has_gt : 1 / (n : ℝ) < wfSameParentDemeProb n m := by
    rw [hsq]
    linarith [mul_pos hcoef_pos hdiff_pos]
  have hmul : 1 < (n : ℝ) * wfSameParentDemeProb n m := by
    have := mul_lt_mul_of_pos_left has_gt (by linarith : (0 : ℝ) < (n : ℝ))
    rwa [mul_one_div_cancel (by linarith : (n : ℝ) ≠ 0)] at this
  linarith

private theorem tendsto_wfSameParentDemeProb_zero {n : ℕ} (_hn : 2 ≤ n)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => wfSameParentDemeProb n (u N)) atTop (𝓝 1) := by
  unfold wfSameParentDemeProb
  have h1 : Tendsto (fun N : ℕ => (1 - u N) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).pow 2
  have h2 : Tendsto (fun N : ℕ => (u N) ^ 2 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using (hu.pow 2).div_const ((n : ℝ) - 1)
  simpa using h1.add h2

/-- Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151;
sec. 4.6.3, eq. (4.17), pp. 153–154.
Haploid WF symmetric `n`-island (`m = M / (2 N)`):
the finite inbreeding effective-size ratio converges to `n`, matching the
diffusion limit in `source_island_inbreeding_effective_size`, while differing
strictly from `n` at finite `N` (witness `n = 2, N = 2, M = 1`: `24 / 11 ≠ 2`). -/
theorem effective_size_inbreeding_wf_haploid_structure {n : ℕ} (hn : 2 ≤ n)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => wfHaploidInbreedingRatio n N (M / (2 * (N : ℝ))))
      atTop (𝓝 (n : ℝ)) ∧
    wfHaploidInbreedingRatio 2 2 (1 / 4) = 24 / 11 ∧
    wfHaploidInbreedingRatio 2 2 (1 / 4) ≠ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hm : Tendsto (fun N : ℕ => M / (2 * (N : ℝ))) atTop (𝓝 0) := by
      have h' : Tendsto (fun N : ℕ => (M / 2) * (1 / (N : ℝ))) atTop (𝓝 0) := by
        simpa using hinv.const_mul (M / 2)
      refine h'.congr fun N => by ring
    have has : Tendsto (fun N : ℕ => wfSameParentDemeProb n (M / (2 * (N : ℝ)))) atTop (𝓝 1) :=
      tendsto_wfSameParentDemeProb_zero hn hm
    have has_div : Tendsto (fun N : ℕ => wfSameParentDemeProb n (M / (2 * (N : ℝ))) / (N : ℝ))
        atTop (𝓝 0) := by
      have h' : Tendsto (fun N : ℕ => wfSameParentDemeProb n (M / (2 * (N : ℝ))) *
          (1 / (N : ℝ))) atTop (𝓝 0) := by
        simpa using has.mul hinv
      refine h'.congr fun N => by ring
    have hnum : Tendsto (fun N : ℕ => (n : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (n : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv
    have hden : Tendsto (fun N : ℕ => 1 - wfSameParentDemeProb n (M / (2 * (N : ℝ))) / (N : ℝ))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub has_div
    have hlim := hnum.div hden one_ne_zero
    rw [div_one] at hlim
    obtain ⟨N0, hN0⟩ := exists_nat_gt (M / 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 N0)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left 2 N0) hN
    have hNN0 : N0 ≤ N := le_trans (le_max_right 2 N0) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN0r : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN0
    have hm0 : 0 ≤ M / (2 * (N : ℝ)) := by positivity
    have hm1 : M / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 2 * (N : ℝ))]
      linarith
    rw [wfHaploidInbreedingRatio_eq hn hN2 hm0 hm1]
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have has1 : wfSameParentDemeProb n (M / (2 * (N : ℝ))) ≤ 1 :=
      wfSameParentDemeProb_le_one hn hm0 hm1
    have hsub : (N : ℝ) - wfSameParentDemeProb n (M / (2 * (N : ℝ))) ≠ 0 := by linarith
    have hsub' : 1 - wfSameParentDemeProb n (M / (2 * (N : ℝ))) / (N : ℝ) ≠ 0 := by
      have : wfSameParentDemeProb n (M / (2 * (N : ℝ))) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    dsimp only [Pi.div_apply]
    field_simp [hNpos.ne', hsub, hsub']
  · rw [wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num
  · rw [wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num

/-- Diploid-individual inbreeding effective size ratio
`N_e^{i,dip} / N = coalescenceEffective (c_WF(n, 2N, m)) / N` on `2N` gene copies per deme. -/
noncomputable def wfDiploidInbreedingRatio (n N : ℕ) (m : ℝ) : ℝ :=
  coalescenceEffective (wfIslandUniformMergeProb n (2 * N) m) / (N : ℝ)

theorem wfDiploidInbreedingRatio_eq {n N : ℕ} (_hn : 2 ≤ n) (_hN : 1 ≤ N)
    {m : ℝ} (_hm0 : 0 ≤ m) (_hm1 : m ≤ 1) :
    wfDiploidInbreedingRatio n N m = wfHaploidInbreedingRatio n (2 * N) m := by
  unfold wfDiploidInbreedingRatio wfHaploidInbreedingRatio coalescenceEffective
  push_cast
  ring

/-- Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151;
sec. 4.6.3, eq. (4.17), pp. 153–154.
Diploid WF symmetric `n`-island (`C = 2N` gene copies per deme, `m = M / (4N)`):
the diploid-individual inbreeding effective-size ratio converges to `n`, while
differing strictly from `n` at finite `N` (witnesses `N = 1`: `24 / 11 ≠ 2`,
`N = 2`: `224 / 103 ≠ 2`). -/
theorem effective_size_inbreeding_wf_diploid_structure {n : ℕ} (hn : 2 ≤ n)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => wfDiploidInbreedingRatio n N (M / (4 * (N : ℝ))))
      atTop (𝓝 (n : ℝ)) ∧
    wfDiploidInbreedingRatio 2 1 (1 / 4) = 24 / 11 ∧
    wfDiploidInbreedingRatio 2 2 (1 / 8) = 224 / 103 ∧
    wfDiploidInbreedingRatio 2 2 (1 / 8) ≠ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
    have hbase := (effective_size_inbreeding_wf_haploid_structure hn hM).1.comp h2
    obtain ⟨N0, hN0⟩ := exists_nat_gt (M / 4)
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 N0)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 N0) hN
    have hNN0 : N0 ≤ N := le_trans (le_max_right 1 N0) hN
    have hN0r : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN0
    have hm0 : 0 ≤ M / (4 * (N : ℝ)) := by positivity
    have hm1 : M / (4 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 4 * (N : ℝ))]
      linarith
    dsimp [Function.comp]
    rw [wfDiploidInbreedingRatio_eq hn hN1 hm0 hm1]
    congr 1
    push_cast
    ring
  · rw [wfDiploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num),
      wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num
  · rw [wfDiploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num),
      wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num
  · rw [wfDiploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num),
      wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num

/-! ## Moran symmetric island: the `StructuredMoranIbd` event chain -/

/-- Uniform distinct-pair one-event coalescence probability of the
finite Moran symmetric-island chain (`StructuredMoranIbd.ancestralChain`). -/
noncomputable def moranIslandUniformMergeProb (n N : ℕ) (m : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 2 ≤ N ∧ 0 ≤ m ∧ m ≤ 1 then
    let law := islandParentLaw (uniformDemeSizes n N)
      (fun _ => by have := h.2.1; dsimp only [uniformDemeSizes]; omega)
      (by simpa [Fintype.card_fin] using h.1) m h.2.2.1 h.2.2.2
    distinctPairMean ((ancestralChain law).expect coincidence)
  else 0

/-- Isolated-deme reference pair coalescence probability per global event on the
same per-deme event clock (`1 / n` chance that the event hits the deme, times `2 / N^2`). -/
noncomputable def moranLocalMergeProb (n N : ℕ) : ℝ :=
  2 / ((n : ℝ) * (N : ℝ) ^ 2)

/-- Exact closed form for the uniform distinct-pair one-event coalescence
probability on the Moran island chain. -/
theorem moranIslandUniformMergeProb_eq {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    moranIslandUniformMergeProb n N m =
      2 * ((N : ℝ) - 1 + m) /
        ((n : ℝ) * (N : ℝ) ^ 2 * ((n : ℝ) * (N : ℝ) - 1)) := by
  have hcond : 2 ≤ n ∧ 2 ≤ N ∧ 0 ≤ m ∧ m ≤ 1 := ⟨hn, hN, hm0, hm1⟩
  unfold moranIslandUniformMergeProb
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  let law := islandParentLaw (uniformDemeSizes n N)
    (fun _ => by dsimp only [uniformDemeSizes]; omega)
    (by simpa [Fintype.card_fin] using hn) m hm0 hm1
  have hcard : (Fintype.card (Copy (uniformDemeSizes n N)) : ℝ) = (n : ℝ) * (N : ℝ) := by
    change (Fintype.card ((d : Fin n) × Fin (uniformDemeSizes n N d)) : ℝ) = (n : ℝ) * (N : ℝ)
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp_rw [Fintype.card_fin, uniformDemeSizes]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hden0 : (n : ℝ) * (N : ℝ) - 1 ≠ 0 := by nlinarith
  have hterm (x y : Copy (uniformDemeSizes n N)) :
      distinctPairWeight (x, y) * (ancestralChain law).expect coincidence (x, y) =
        (((n : ℝ) * (N : ℝ) * ((n : ℝ) * (N : ℝ) - 1))⁻¹) *
          (if x ≠ y then
            (if x.1 = y.1 then 2 * (1 - m) / ((n : ℝ) * (N : ℝ) ^ 2)
             else 2 * m / ((n : ℝ) * ((n : ℝ) - 1) * (N : ℝ) ^ 2))
          else 0) := by
    by_cases hxy : x = y
    · subst hxy
      simp [distinctPairWeight]
    · simp only [distinctPairWeight, hxy, ne_eq, not_false_eq_true, ↓reduceIte, hcard]
      rw [immediate_coalescence law x y hxy, hcard]
      by_cases hd : x.1 = y.1
      · simp only [hd, ↓reduceIte, law, islandParentLaw, islandParentWeight,
          destinationWeight, uniformDemeSizes]
        field_simp [hn0, hN0]
        ring
      · simp only [hd, Ne.symm hd, ↓reduceIte, law, islandParentLaw, islandParentWeight,
          destinationWeight, uniformDemeSizes, Fintype.card_fin]
        field_simp [hn0, hN0, hn1]
        ring
  unfold distinctPairMean
  rw [Fintype.sum_prod_type]
  change (∑ x : Copy (uniformDemeSizes n N), ∑ y : Copy (uniformDemeSizes n N),
    distinctPairWeight (x, y) * (ancestralChain law).expect coincidence (x, y)) = _
  simp_rw [hterm, ← Finset.mul_sum]
  change (((n : ℝ) * (N : ℝ) * ((n : ℝ) * (N : ℝ) - 1))⁻¹) *
    (∑ x : Slot (uniformDemeSizes n N), ∑ y : Slot (uniformDemeSizes n N),
      if x ≠ y then
        (if x.1 = y.1 then 2 * (1 - m) / ((n : ℝ) * (N : ℝ) ^ 2)
         else 2 * m / ((n : ℝ) * ((n : ℝ) - 1) * (N : ℝ) ^ 2))
      else 0) = _
  rw [sum_island_distinct_pairs]
  field_simp [hn0, hN0, hn1, hden0]
  ring

/-- Source-normalized Moran island inbreeding effective-size ratio
`N_e^i / N_e^{i,loc} = c_loc / c_MO` (the global event clock cancels). -/
noncomputable def moranIslandInbreedingRatio (n N : ℕ) (m : ℝ) : ℝ :=
  moranLocalMergeProb n N / moranIslandUniformMergeProb n N m

theorem moranIslandInbreedingRatio_eq {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    moranIslandInbreedingRatio n N m =
      ((n : ℝ) * (N : ℝ) - 1) / ((N : ℝ) - 1 + m) := by
  unfold moranIslandInbreedingRatio moranLocalMergeProb
  rw [moranIslandUniformMergeProb_eq hn hN hm0 hm1]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden0 : (n : ℝ) * (N : ℝ) - 1 ≠ 0 := by nlinarith
  have hsub : (N : ℝ) - 1 + m ≠ 0 := by linarith
  field_simp [hn0, hN0, hden0, hsub]

/-- Exact characterization of when the finite Moran island ratio equals `n`:
precisely at complete mixing `m = (n - 1) / n`. -/
theorem moranIslandInbreedingRatio_eq_iff {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    moranIslandInbreedingRatio n N m = (n : ℝ) ↔ m = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [moranIslandInbreedingRatio_eq hn hN hm0 hm1]
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsub : (N : ℝ) - 1 + m ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [div_eq_iff hsub]
  constructor
  · intro h
    rw [eq_div_iff hn0]
    linarith
  · intro h
    rw [eq_div_iff hn0] at h
    linarith

/-- Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151;
sec. 4.6.3, eq. (4.17), pp. 153–154.
Moran symmetric `n`-island (`m = M / N`, local isolated-deme
reference on the same per-deme event clock): the ratio converges to `n`, while
differing strictly from `n` at finite `N` outside complete mixing
(witnesses `n = 2, N = 3, M = 1`: `15 / 7 ≠ 2`; `n = 2, N = 2, M = 1/2`: `12 / 5 ≠ 2`). -/
theorem effective_size_inbreeding_moran_structure {n : ℕ} (hn : 2 ≤ n)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => moranIslandInbreedingRatio n N (M / (N : ℝ)))
      atTop (𝓝 (n : ℝ)) ∧
    moranIslandInbreedingRatio 2 3 (1 / 3) = 15 / 7 ∧
    moranIslandInbreedingRatio 2 3 (1 / 3) ≠ 2 ∧
    moranIslandInbreedingRatio 2 2 (1 / 4) = 12 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun N : ℕ => (n : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (n : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv
    have hM2 : Tendsto (fun N : ℕ => M * (1 / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv.pow 2).const_mul M
    have hden : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ) + M * (1 / (N : ℝ)) ^ 2)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hinv).add hM2
    have hlim := hnum.div hden one_ne_zero
    rw [div_one] at hlim
    obtain ⟨N0, hN0⟩ := exists_nat_gt M
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 N0)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left 2 N0) hN
    have hNN0 : N0 ≤ N := le_trans (le_max_right 2 N0) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN0r : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN0
    have hm0 : 0 ≤ M / (N : ℝ) := by positivity
    have hm1 : M / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      linarith
    rw [moranIslandInbreedingRatio_eq hn hN2 hm0 hm1]
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hsub : (N : ℝ) - 1 + M / (N : ℝ) ≠ 0 := by linarith
    have hsub' : 1 - 1 / (N : ℝ) + M * (1 / (N : ℝ)) ^ 2 ≠ 0 := by
      have : 1 / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have : 0 ≤ M * (1 / (N : ℝ)) ^ 2 := by positivity
      linarith
    dsimp only [Pi.div_apply]
    field_simp [hNpos.ne', hsub, hsub']
  · rw [moranIslandInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    norm_num
  · rw [moranIslandInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    norm_num
  · rw [moranIslandInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    norm_num

/-! ## Cannings symmetric island: WF/Moran subclasses and `p`-mixture normalization -/

/-- One-generation pair coalescence probability of the exchangeable-within-deme
`p`-mixture Cannings island: with probability `1 - p` each deme applies a
within-deme permutation (no coalescence), and with probability `p` it runs the
symmetric WF island with conditional migration `m_cond`. -/
noncomputable def canningsMixtureMergeProb (n C : ℕ) (p m_cond : ℝ) : ℝ :=
  p * wfIslandUniformMergeProb n C m_cond

/-- Isolated-deme pair coalescence probability `p / C` of the `p`-mixture Cannings law. -/
noncomputable def canningsMixtureLocalMergeProb (C : ℕ) (p : ℝ) : ℝ :=
  p / (C : ℝ)

/-- Ratio relative to the local-deme inbreeding effective size `N_e^{i,loc} = C / p`. -/
noncomputable def canningsMixtureLocalNormalizedRatio (n C : ℕ) (p m_cond : ℝ) : ℝ :=
  canningsMixtureLocalMergeProb C p / canningsMixtureMergeProb n C p m_cond

/-- Ratio relative to raw local census size `C` (omitting local Cannings variance `p`). -/
noncomputable def canningsMixtureCensusRatio (n C : ℕ) (p m_cond : ℝ) : ℝ :=
  (1 / canningsMixtureMergeProb n C p m_cond) / (C : ℝ)

theorem canningsMixtureLocalNormalizedRatio_eq {n C : ℕ} (hn : 2 ≤ n) (hC : 2 ≤ C)
    {p m_cond : ℝ} (hp : p ≠ 0) (hm0 : 0 ≤ m_cond) (hm1 : m_cond ≤ 1) :
    canningsMixtureLocalNormalizedRatio n C p m_cond =
      wfHaploidInbreedingRatio n C m_cond := by
  unfold canningsMixtureLocalNormalizedRatio canningsMixtureLocalMergeProb
    canningsMixtureMergeProb wfHaploidInbreedingRatio
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hwf_ne : wfIslandUniformMergeProb n C m_cond ≠ 0 := by
    rw [wfIslandUniformMergeProb_eq hn hC hm0 hm1]
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have has1 : wfSameParentDemeProb n m_cond ≤ 1 := wfSameParentDemeProb_le_one hn hm0 hm1
    have hnum : (C : ℝ) - wfSameParentDemeProb n m_cond ≠ 0 := by linarith
    have hden : (C : ℝ) * ((n : ℝ) * (C : ℝ) - 1) ≠ 0 := mul_ne_zero hC0 (by nlinarith)
    exact div_ne_zero hnum hden
  field_simp [hp, hC0, hwf_ne]

theorem canningsMixtureCensusRatio_eq {n C : ℕ} (hn : 2 ≤ n) (hC : 2 ≤ C)
    {p m_cond : ℝ} (hp : p ≠ 0) (hm0 : 0 ≤ m_cond) (hm1 : m_cond ≤ 1) :
    canningsMixtureCensusRatio n C p m_cond =
      wfHaploidInbreedingRatio n C m_cond / p := by
  unfold canningsMixtureCensusRatio canningsMixtureMergeProb wfHaploidInbreedingRatio
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hwf_ne : wfIslandUniformMergeProb n C m_cond ≠ 0 := by
    rw [wfIslandUniformMergeProb_eq hn hC hm0 hm1]
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCr : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have has1 : wfSameParentDemeProb n m_cond ≤ 1 := wfSameParentDemeProb_le_one hn hm0 hm1
    have hnum : (C : ℝ) - wfSameParentDemeProb n m_cond ≠ 0 := by linarith
    have hden : (C : ℝ) * ((n : ℝ) * (C : ℝ) - 1) ≠ 0 := mul_ne_zero hC0 (by nlinarith)
    exact div_ne_zero hnum hden
  field_simp [hp, hC0, hwf_ne]

/-- Source: durrett2008, sec. 4.6, Thm. 4.12, eqs. (4.10)–(4.11), pp. 150–151;
sec. 4.6.3, eq. (4.17), pp. 153–154.
Cannings symmetric `n`-island:
1. Under the WF subclass (`p = 1`) and the Moran island, the ratio tends to `n`.
2. For any `p`-mixture Cannings island (`0 < p ≤ 1`) with unconditional migration
   `m = M / (2 C)` (conditional `m_cond = M / (2 p C)`), the ratio relative to the
   local-deme inbreeding effective size `N_e^{i,loc} = C / p` still tends to `n`.
3. Normalizing instead by raw census `C` yields limit `n / p`, which strictly
   separates from `n` whenever `p < 1` (finite witness `n = 2, C = 2, p = 1/2,
   M = 1/2`: local-effective-size-normalized `24 / 11` vs census-normalized `48 / 11`). -/
theorem effective_size_inbreeding_cannings_structure {n : ℕ} (hn : 2 ≤ n)
    {M p : ℝ} (hM : 0 < M) (hp0 : 0 < p) :
    Tendsto (fun C : ℕ =>
      canningsMixtureLocalNormalizedRatio n C p (M / (2 * p * (C : ℝ))))
      atTop (𝓝 (n : ℝ)) ∧
    Tendsto (fun C : ℕ =>
      canningsMixtureCensusRatio n C p (M / (2 * p * (C : ℝ))))
      atTop (𝓝 ((n : ℝ) / p)) ∧
    canningsMixtureLocalNormalizedRatio 2 2 (1 / 2) (1 / 4) = 24 / 11 ∧
    canningsMixtureCensusRatio 2 2 (1 / 2) (1 / 4) = 48 / 11 := by
  have hMp : 0 < M / p := div_pos hM hp0
  have hbase := (effective_size_inbreeding_wf_haploid_structure hn hMp).1
  obtain ⟨C0, hC0⟩ := exists_nat_gt (M / (2 * p))
  have hstep : ∀ᶠ C : ℕ in atTop,
      2 ≤ C ∧ 0 ≤ M / (2 * p * (C : ℝ)) ∧ M / (2 * p * (C : ℝ)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 2 C0)] with C hC
    have hC2 : 2 ≤ C := le_trans (le_max_left 2 C0) hC
    have hCC0 : C0 ≤ C := le_trans (le_max_right 2 C0) hC
    have hC0r : (C0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCC0
    refine ⟨hC2, by positivity, ?_⟩
    rw [div_le_one (by positivity : 0 < 2 * p * (C : ℝ))]
    have hlt : M / (2 * p) < (C : ℝ) := lt_of_lt_of_le hC0 hC0r
    have := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * p)
    rw [div_mul_cancel₀ M (by positivity : 2 * p ≠ 0)] at this
    linarith
  have harg (C : ℕ) : M / p / (2 * (C : ℝ)) = M / (2 * p * (C : ℝ)) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hbase.congr' ?_
    filter_upwards [hstep] with C ⟨hC2, hm0, hm1⟩
    rw [harg C, canningsMixtureLocalNormalizedRatio_eq hn hC2 hp0.ne' hm0 hm1]
  · refine (hbase.div_const p).congr' ?_
    filter_upwards [hstep] with C ⟨hC2, hm0, hm1⟩
    rw [harg C, canningsMixtureCensusRatio_eq hn hC2 hp0.ne' hm0 hm1]
  · rw [canningsMixtureLocalNormalizedRatio_eq (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num),
      wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num
  · rw [canningsMixtureCensusRatio_eq (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num),
      wfHaploidInbreedingRatio_eq (by omega) (by omega) (by norm_num) (by norm_num)]
    unfold wfSameParentDemeProb
    norm_num

/-- Unified link between the four finite-model island limits and the diffusion-limit
inbreeding effective size `k + 2` proved in `IslandSourceNormalizedEffectiveSize`. -/
theorem finite_island_limits_match_diffusion (k : ℕ) {M p : ℝ} (hM : 0 < M) (hp0 : 0 < p) :
    let n := k + 2
    let limitRatio := (-(deriv (labeledPairSurvival k M) 0) / labeledPairSurvival k M 0)⁻¹
    limitRatio = (n : ℝ) ∧
    Tendsto (fun N : ℕ => wfHaploidInbreedingRatio n N (M / (2 * (N : ℝ))))
      atTop (𝓝 limitRatio) ∧
    Tendsto (fun N : ℕ => wfDiploidInbreedingRatio n N (M / (4 * (N : ℝ))))
      atTop (𝓝 limitRatio) ∧
    Tendsto (fun N : ℕ => moranIslandInbreedingRatio n N (M / (N : ℝ)))
      atTop (𝓝 limitRatio) ∧
    Tendsto (fun C : ℕ =>
      canningsMixtureLocalNormalizedRatio n C p (M / (2 * p * (C : ℝ))))
      atTop (𝓝 limitRatio) := by
  dsimp only
  have hlim : (-(deriv (labeledPairSurvival k M) 0) / labeledPairSurvival k M 0)⁻¹ =
      ((k + 2 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      (source_island_inbreeding_effective_size k M).2.2
  rw [hlim]
  have hn : 2 ≤ k + 2 := by omega
  exact ⟨rfl,
    (effective_size_inbreeding_wf_haploid_structure hn hM).1,
    (effective_size_inbreeding_wf_diploid_structure hn hM).1,
    (effective_size_inbreeding_moran_structure hn hM).1,
    (effective_size_inbreeding_cannings_structure hn hM hp0).1⟩

end Rhone.Coalescent.FiniteIslandInbreedingEffective
