/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.ProfileIntegralExpansion
public import Rhone.Coalescent.MohleSagitov.IntegralRatePolynomials

/-! # Actual Cannings rates equal the Möhle--Sagitov source integrals -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def heavyExponent {g : ℕ} (b : Fin g → ℕ) (r : ℕ) : Fin r → ℕ :=
  fun m => if h : m.val < g then b ⟨m.val, h⟩ - 2 else 0

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def sourceIntegrand {g : ℕ} (b : Fin g → ℕ) (s r : ℕ) (x : FiniteCoalescentSimplex r) : ℝ :=
  simplexMonomial (heavyExponent b r) x * sourceT r g s x

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def sourceRateSum (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (s R : ℕ) : ℝ :=
  ∑ r ∈ range R, ∫ x, sourceIntegrand b s r x ∂(F r : Measure (FiniteCoalescentSimplex r))

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def sourceRate (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (s : ℕ) : ℝ :=
  sourceRateSum F b s (g + s / 2 + 1)

theorem heavyExponent_castAdd {g : ℕ} (b : Fin g → ℕ) (j : ℕ) (l : Fin g) :
    heavyExponent b (g + j) (Fin.castAdd j l) = b l - 2 := by
  simp [heavyExponent]

theorem heavyExponent_natAdd {g : ℕ} (b : Fin g → ℕ) (j : ℕ) (i : Fin j) :
    heavyExponent b (g + j) (Fin.natAdd g i) = 0 := by
  simp [heavyExponent]

theorem simplexMonomial_heavy {g : ℕ} (b : Fin g → ℕ) (j : ℕ)
    (x : FiniteCoalescentSimplex (g + j)) :
    simplexMonomial (heavyExponent b (g + j)) x =
      ∏ l : Fin g, ((x.val (Fin.castAdd j l) : ℝ)) ^ (b l - 2) := by
  unfold simplexMonomial
  rw [Fin.prod_univ_add]
  simp [simplexCoordinate, heavyExponent_castAdd, heavyExponent_natAdd]

theorem heavyExponent_snoc_two {g : ℕ} (b : Fin g → ℕ) (r : ℕ) :
    heavyExponent (Fin.snoc (α := fun _ => ℕ) b 2) r = heavyExponent b r := by
  funext m
  unfold heavyExponent
  by_cases h : m.val < g
  · have h' : m.val < g + 1 := by omega
    have : (⟨m.val, h'⟩ : Fin (g + 1)) = Fin.castSucc ⟨m.val, h⟩ := rfl
    simp only [h, h', dite_true, this, Fin.snoc_castSucc]
  · by_cases h' : m.val < g + 1
    · have : (⟨m.val, h'⟩ : Fin (g + 1)) = Fin.last g := by
        ext; simp; omega
      simp [h, h', this]
    · simp [h, h']

theorem prefixResidue_eq {g j : ℕ} (x : FiniteCoalescentSimplex (g + j)) :
    prefixResidue g x = 1 - ∑ l : Fin g, ((x.val (Fin.castAdd j l) : ℝ)) := by
  unfold prefixResidue
  rw [Fin.sum_univ_add]
  simp

theorem prod_update_pow {g : ℕ} (y : Fin g → ℝ) (b : Fin g → ℕ) (l : Fin g) (hl : 2 ≤ b l) :
    ∏ i, y i ^ (Function.update b l (b l + 1) i - 2) = y l * ∏ i, y i ^ (b i - 2) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ l),
    ← Finset.mul_prod_erase univ (fun i => y i ^ (b i - 2)) (mem_univ l)]
  have h1 : y l ^ (Function.update b l (b l + 1) l - 2) = y l * y l ^ (b l - 2) := by
    rw [Function.update_self, show b l + 1 - 2 = (b l - 2) + 1 by omega, pow_succ]
    ring
  have h2 : ∏ i ∈ univ.erase l, y i ^ (Function.update b l (b l + 1) i - 2) =
      ∏ i ∈ univ.erase l, y i ^ (b i - 2) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [h1, h2]
  ring

theorem continuous_sourceIntegrand {g : ℕ} (b : Fin g → ℕ) (s r : ℕ) :
    Continuous (sourceIntegrand b s r : FiniteCoalescentSimplex r → ℝ) :=
  (continuous_simplexMonomial _).mul (continuous_sourceT r g s)

/-- Source: mohle_sagitov1999_preprint, eq. (13)--(14), p. 4. -/
theorem sourceIntegrand_succ {g : ℕ} (b : Fin g → ℕ) (hb : ∀ l, 2 ≤ b l) (s r : ℕ)
    (x : FiniteCoalescentSimplex r) :
    sourceIntegrand b (s + 1) r x = sourceIntegrand b s r x -
      ∑ l : Fin g, sourceIntegrand (Function.update b l (b l + 1)) s r x -
      (s : ℝ) * sourceIntegrand (Fin.snoc (α := fun _ => ℕ) b 2) (s - 1) r x := by
  by_cases hgr : g ≤ r
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hgr
    unfold sourceIntegrand
    rw [sourceT_succ _ _ _ x hgr, heavyExponent_snoc_two, simplexMonomial_heavy,
      prefixResidue_eq]
    have hu : ∀ l : Fin g, simplexMonomial (heavyExponent (Function.update b l (b l + 1)) (g + j)) x
        = ((x.val (Fin.castAdd j l) : ℝ)) *
          ∏ i : Fin g, ((x.val (Fin.castAdd j i) : ℝ)) ^ (b i - 2) := by
      intro l
      rw [simplexMonomial_heavy]
      exact prod_update_pow (fun i => ((x.val (Fin.castAdd j i) : ℝ))) b l (hb l)
    simp only [hu]
    have hs : ∑ l : Fin g, (((x.val (Fin.castAdd j l) : ℝ)) *
        ∏ i : Fin g, ((x.val (Fin.castAdd j i) : ℝ)) ^ (b i - 2)) * sourceT (g + j) g s x =
        (∑ l : Fin g, ((x.val (Fin.castAdd j l) : ℝ))) *
          (∏ i : Fin g, ((x.val (Fin.castAdd j i) : ℝ)) ^ (b i - 2)) * sourceT (g + j) g s x := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hs]
    ring
  · have h1 : sourceT r g (s + 1) x = 0 := sourceT_above _ _ _ _ (by omega)
    have h2 : sourceT r g s x = 0 := sourceT_above _ _ _ _ (by omega)
    have h3 : sourceT r (g + 1) (s - 1) x = 0 := sourceT_above _ _ _ _ (by omega)
    have h4 : ∀ l : Fin g, sourceT r g s x = 0 := fun _ => h2
    simp [sourceIntegrand, h1, h2, h3]

theorem integrable_sourceIntegrand {g : ℕ} (b : Fin g → ℕ) (s r : ℕ)
    (μ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] :
    Integrable (sourceIntegrand b s r) μ :=
  (BoundedContinuousFunction.mkOfCompact
    ⟨sourceIntegrand b s r, continuous_sourceIntegrand b s r⟩).integrable μ

theorem sourceRateSum_succ (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (hb : ∀ l, 2 ≤ b l) (s R : ℕ) :
    sourceRateSum F b (s + 1) R = sourceRateSum F b s R -
      ∑ l : Fin g, sourceRateSum F (Function.update b l (b l + 1)) s R -
      (s : ℝ) * sourceRateSum F (Fin.snoc (α := fun _ => ℕ) b 2) (s - 1) R := by
  have hr : ∀ r : ℕ, ∫ x, sourceIntegrand b (s + 1) r x
        ∂(F r : Measure (FiniteCoalescentSimplex r)) =
      ∫ x, sourceIntegrand b s r x ∂(F r : Measure (FiniteCoalescentSimplex r)) -
      ∑ l : Fin g, ∫ x, sourceIntegrand (Function.update b l (b l + 1)) s r x
        ∂(F r : Measure (FiniteCoalescentSimplex r)) -
      (s : ℝ) * ∫ x, sourceIntegrand (Fin.snoc (α := fun _ => ℕ) b 2) (s - 1) r x
        ∂(F r : Measure (FiniteCoalescentSimplex r)) := by
    intro r
    simp_rw [sourceIntegrand_succ b hb s r]
    rw [integral_sub, integral_sub, integral_finsetSum, integral_const_mul]
    · intro l _; exact integrable_sourceIntegrand _ _ _ _
    · exact integrable_sourceIntegrand _ _ _ _
    · exact integrable_finsetSum _ fun l _ => integrable_sourceIntegrand _ _ _ _
    · exact (integrable_sourceIntegrand _ _ _ _).sub
        (integrable_finsetSum _ fun l _ => integrable_sourceIntegrand _ _ _ _)
    · exact (integrable_sourceIntegrand _ _ _ _).const_mul _
  unfold sourceRateSum
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]

theorem sourceRateSum_stable (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (s R : ℕ) (hR : g + s / 2 + 1 ≤ R) :
    sourceRateSum F b s R = sourceRate F b s := by
  unfold sourceRate
  induction R, hR using Nat.le_induction with
  | base => rfl
  | succ R hR ih =>
    rw [← ih, sourceRateSum, sum_range_succ]
    have h0 : ∀ x : FiniteCoalescentSimplex R, sourceIntegrand b s R x = 0 := by
      intro x
      simp [sourceIntegrand, sourceT_vanish R g s x (by omega)]
    simp [h0, sourceRateSum]

/-- Source: mohle_sagitov1999_preprint, eq. (13)--(14), p. 4. -/
theorem sourceRate_succ (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (hb : ∀ l, 2 ≤ b l) (s : ℕ) :
    sourceRate F b (s + 1) = sourceRate F b s -
      ∑ l : Fin g, sourceRate F (Function.update b l (b l + 1)) s -
      (s : ℝ) * sourceRate F (Fin.snoc (α := fun _ => ℕ) b 2) (s - 1) := by
  rw [← sourceRateSum_stable F b (s + 1) (g + s + 2) (by omega), sourceRateSum_succ F b hb,
    sourceRateSum_stable F b s _ (by omega),
    sourceRateSum_stable F (Fin.snoc (α := fun _ => ℕ) b 2) (s - 1) _ (by omega)]
  simp_rw [sourceRateSum_stable F (Function.update b _ _) s (g + s + 2) (by omega)]

theorem sourceRate_zero (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) :
    sourceRate F b 0 =
      ∫ x, simplexMonomial (fun l : Fin g => b l - 2) x
        ∂(F g : Measure (FiniteCoalescentSimplex g)) := by
  unfold sourceRate sourceRateSum
  rw [show g + 0 / 2 + 1 = g + 1 by omega, sum_range_succ]
  have h0 : ∀ r < g, ∀ x : FiniteCoalescentSimplex r, sourceIntegrand b 0 r x = 0 := by
    intro r hr x
    simp [sourceIntegrand, sourceT_zero, show g ≠ r by omega]
  rw [sum_eq_zero, zero_add]
  · congr 1
    funext x
    simp only [sourceIntegrand, sourceT_zero, ite_true, mul_one]
    congr 1
    funext l
    simp [heavyExponent]
  · intro r hr
    simp [h0 r (mem_range.mp hr)]

theorem centralProfileIntegral_eq_of_enum
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hsym : ∀ r, 0 < r → SymmetricSimplexMeasure (F r : Measure (FiniteCoalescentSimplex r)))
    (k : ℕ →₀ ℕ) {g : ℕ} (hg : 0 < g) (e : Fin g → ℕ) (he : Function.Injective e)
    (hs : ∀ i, i ∈ k.support ↔ ∃ l, e l = i) :
    centralProfileIntegral F k =
      ∫ x, simplexMonomial (fun l : Fin g => k (e l) - 2) x
        ∂(F g : Measure (FiniteCoalescentSimplex g)) := by
  have hsup : k.support = univ.image e := by
    ext i
    simp [hs]
  have hcard : k.support.card = g := by
    rw [hsup, card_image_of_injective _ he]
    simp
  subst hcard
  have hmem : ∀ l, e l ∈ k.support := fun l => (hs _).mpr ⟨l, rfl⟩
  let f : Fin k.support.card → Fin k.support.card :=
    fun l => k.support.equivFin ⟨e l, hmem l⟩
  have hf : Function.Injective f := by
    intro l l' h
    have := k.support.equivFin.injective h
    exact he (congrArg Subtype.val this)
  let τ : Equiv.Perm (Fin k.support.card) := Equiv.ofBijective f hf.bijective_of_finite
  have hτ : ∀ l, profileSizes k (τ l) = k (e l) := by
    intro l
    simp only [profileSizes, τ, Equiv.ofBijective_apply, f, Equiv.symm_apply_apply]
  unfold centralProfileIntegral
  rw [← integral_simplexMonomial_perm (F k.support.card : Measure _) (hsym _ hg)
    (fun i => profileSizes k i - 2) τ]
  congr 1
  funext x
  simp only [hτ]

theorem profileSingletons_add_single_of_heavy (q : ℕ →₀ ℕ) (i : ℕ) (hi : 2 ≤ q i) :
    profileSingletons (q + Finsupp.single i 1) = profileSingletons q := by
  ext j
  simp only [mem_profileSingletons, Finsupp.add_apply]
  by_cases hji : j = i
  · subst j
    simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hji]

theorem profileSingletons_add_single_of_singleton (q : ℕ →₀ ℕ) (i : ℕ) (hi : q i = 1) :
    profileSingletons (q + Finsupp.single i 1) = (profileSingletons q).erase i := by
  ext j
  simp only [mem_profileSingletons, Finsupp.add_apply, mem_erase]
  by_cases hji : j = i
  · subst j
    simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hji, hji]

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem profileIntegralExpansion_eq_sourceRate
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hsym : ∀ r, 0 < r → SymmetricSimplexMeasure (F r : Measure (FiniteCoalescentSimplex r))) :
    ∀ (s n : ℕ) (k : ℕ →₀ ℕ), (profileSingletons k).card = s → s ≤ n →
      (∃ i, 2 ≤ k i) → ∀ {g : ℕ} (e : Fin g → ℕ), Function.Injective e →
      (∀ i, 2 ≤ k i ↔ ∃ l, e l = i) →
      profileIntegralExpansion F n k = sourceRate F (fun l => k (e l)) s := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro n k hs hn hk g e he her
  cases s with
  | zero =>
    have hno : ¬ (profileSingletons k).Nonempty := by
      intro h
      have := card_pos.mpr h
      omega
    have hc : profileIntegralExpansion F n k = centralProfileIntegral F k := by
      cases n with
      | zero => rw [profileIntegralExpansion]
      | succ n => rw [profileIntegralExpansion]; simp only [hno, ↓reduceDIte]
    rw [hc, sourceRate_zero]
    obtain ⟨i0, hi0⟩ := hk
    obtain ⟨l0, _⟩ := (her i0).mp hi0
    apply centralProfileIntegral_eq_of_enum F hsym k (Fin.pos l0) e he
    intro i
    rw [Finsupp.mem_support_iff, ← her]
    have hk1 : k i ≠ 1 := fun h1 => hno ⟨i, (mem_profileSingletons k i).mpr h1⟩
    omega
  | succ s =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hne : (profileSingletons k).Nonempty := card_pos.mp (by omega)
    rw [profileIntegralExpansion]; simp only [hne, ↓reduceDIte]
    have ha := min'_mem (profileSingletons k) hne
    generalize (profileSingletons k).min' hne = a at ha ⊢
    have hka : k a = 1 := (mem_profileSingletons k a).mp ha
    obtain ⟨q, hq⟩ : ∃ q, q = k.erase a := ⟨_, rfl⟩
    rw [← hq]
    have hqa : q a = 0 := by rw [hq]; simp
    have hqne : ∀ i, i ≠ a → q i = k i := by
      intro i hi; rw [hq]; exact Finsupp.erase_ne hi
    have hsq : (profileSingletons q).card = s := by
      have h := Finset.card_erase_add_one ha
      rw [← profileSingletons_erase, ← hq] at h
      omega
    have hb : ∀ l, 2 ≤ k (e l) := fun l => (her _).mpr ⟨l, rfl⟩
    have hea : ∀ l, e l ≠ a := by
      intro l h
      have := hb l
      rw [h] at this
      omega
    have hqe : ∀ l, q (e l) = k (e l) := fun l => hqne _ (hea l)
    have hqheavy : ∃ i, 2 ≤ q i := by
      obtain ⟨i, hi⟩ := hk
      have hia : i ≠ a := by intro h; subst h; omega
      exact ⟨i, by rw [hqne i hia]; exact hi⟩
    have herq : ∀ i, 2 ≤ q i ↔ ∃ l, e l = i := by
      intro i
      by_cases hia : i = a
      · subst hia
        constructor
        · intro h; omega
        · rintro ⟨l, hl⟩; exact absurd hl (hea l)
      · rw [hqne i hia]; exact her i
    have h1 := ih s (by omega) n q hsq (by omega) hqheavy e he herq
    have hbq : (fun l => q (e l)) = (fun l => k (e l)) := funext hqe
    rw [hbq] at h1
    rw [h1, sourceRate_succ F (fun l => k (e l)) hb s]
    have hsplit := Finset.sum_filter_add_sum_filter_not q.support (fun i => 2 ≤ q i)
      (fun i => profileIntegralExpansion F n (q + Finsupp.single i 1))
    have hheavySet : q.support.filter (fun i => 2 ≤ q i) = univ.image e := by
      ext i
      simp only [mem_filter, Finsupp.mem_support_iff, mem_image, mem_univ, true_and]
      constructor
      · intro h; exact (herq i).mp h.2
      · intro h; have := (herq i).mpr h; exact ⟨by omega, this⟩
    have hlightSet : q.support.filter (fun i => ¬ 2 ≤ q i) = profileSingletons q := by
      ext i
      simp only [mem_filter, Finsupp.mem_support_iff, mem_profileSingletons]
      omega
    have hH : ∑ i ∈ q.support.filter (fun i => 2 ≤ q i),
        profileIntegralExpansion F n (q + Finsupp.single i 1) =
        ∑ l : Fin g, sourceRate F (Function.update (fun l => k (e l)) l (k (e l) + 1)) s := by
      rw [hheavySet, sum_image (fun l _ l' _ h => he h)]
      apply sum_congr rfl
      intro l _
      have hql : 2 ≤ q (e l) := (herq _).mpr ⟨l, rfl⟩
      have hIH := ih s (by omega) n (q + Finsupp.single (e l) 1)
        (by rw [profileSingletons_add_single_of_heavy q _ hql]; exact hsq) (by omega)
        ⟨e l, by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩ e he (by
          intro i
          by_cases hi : i = e l
          · subst hi
            simp only [Finsupp.add_apply, Finsupp.single_eq_same]
            exact ⟨fun _ => ⟨l, rfl⟩, fun _ => by omega⟩
          · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero]
            exact herq i)
      rw [hIH]
      congr 1
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp [hqe]
      · have hne' : e l' ≠ e l := fun h => hl (he h)
        simp [Function.update_of_ne hl, hqe, Finsupp.single_eq_of_ne hne']
    have hL : ∑ i ∈ q.support.filter (fun i => ¬ 2 ≤ q i),
        profileIntegralExpansion F n (q + Finsupp.single i 1) =
        (s : ℝ) * sourceRate F (Fin.snoc (α := fun _ => ℕ) (fun l => k (e l)) 2) (s - 1) := by
      rw [hlightSet]
      have hterm : ∀ i ∈ profileSingletons q,
          profileIntegralExpansion F n (q + Finsupp.single i 1) =
          sourceRate F (Fin.snoc (α := fun _ => ℕ) (fun l => k (e l)) 2) (s - 1) := by
        intro i hi
        have hqi : q i = 1 := (mem_profileSingletons q i).mp hi
        have hcard : (profileSingletons (q + Finsupp.single i 1)).card = s - 1 := by
          rw [profileSingletons_add_single_of_singleton q i hqi, card_erase_of_mem hi, hsq]
        have hpos := card_pos.mpr ⟨i, hi⟩
        have hnei : ∀ l, e l ≠ i := by
          intro l h
          have := (herq (e l)).mpr ⟨l, rfl⟩
          rw [h] at this
          omega
        have hinj : Function.Injective (Fin.snoc (α := fun _ => ℕ) e i) := by
          intro l l' h
          induction l using Fin.lastCases with
          | last =>
            induction l' using Fin.lastCases with
            | last => rfl
            | cast l' =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd h.symm (hnei l')
          | cast l =>
            induction l' using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd h (hnei l)
            | cast l' =>
              simp only [Fin.snoc_castSucc] at h
              rw [he h]
        have hIH := ih (s - 1) (by omega) n (q + Finsupp.single i 1) hcard (by omega)
          ⟨i, by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩
          (Fin.snoc (α := fun _ => ℕ) e i) hinj (by
            intro j
            by_cases hji : j = i
            · subst hji
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              exact ⟨fun _ => ⟨Fin.last g, by simp⟩, fun _ => by omega⟩
            · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
              rw [herq j]
              constructor
              · rintro ⟨l, hl⟩; exact ⟨Fin.castSucc l, by simpa using hl⟩
              · rintro ⟨l', hl'⟩
                induction l' using Fin.lastCases with
                | last => simp at hl'; exact absurd hl'.symm hji
                | cast l => exact ⟨l, by simpa using hl'⟩)
        rw [hIH]
        congr 1
        funext l'
        induction l' using Fin.lastCases with
        | last => simp [hqi]
        | cast l => simp [hqe, Finsupp.single_eq_of_ne (hnei l)]
      rw [sum_congr rfl hterm, sum_const, hsq, nsmul_eq_mul]
    rw [← hsplit, hH, hL]
    ring

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
theorem sourceRate_eq_sum (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {g : ℕ} (b : Fin g → ℕ) (s : ℕ) :
    sourceRate F b s = ∑ j ∈ range (s / 2 + 1),
      ∫ x, (∏ l : Fin g, ((x.val (Fin.castAdd j l) : ℝ)) ^ (b l - 2)) * sourceT (g + j) g s x
        ∂(F (g + j) : Measure (FiniteCoalescentSimplex (g + j))) := by
  unfold sourceRate sourceRateSum
  rw [show g + s / 2 + 1 = g + (s / 2 + 1) by omega, Finset.sum_range_add]
  have h0 : ∀ r ∈ range g, ∫ x, sourceIntegrand b s r x
      ∂(F r : Measure (FiniteCoalescentSimplex r)) = 0 := by
    intro r hr
    have : ∀ x : FiniteCoalescentSimplex r, sourceIntegrand b s r x = 0 := by
      intro x
      simp [sourceIntegrand, sourceT_above r g s x (mem_range.mp hr)]
    simp [this]
  rw [sum_eq_zero h0, zero_add]
  apply sum_congr rfl
  intro j _
  congr 1
  funext x
  simp only [sourceIntegrand, simplexMonomial_heavy]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2; mohle_sagitov1999_preprint, eq. (11), p. 3;
mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem tendsto_profileSamplingWeight_sourceRate
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    (k : ℕ →₀ ℕ) (hk : ∃ i, 2 ≤ k i) {g : ℕ} (e : Fin g → ℕ) (he : Function.Injective e)
    (her : ∀ i, 2 ≤ k i ↔ ∃ l, e l = i) :
    Tendsto (fun N => (M N).profileSamplingWeight k / c N) atTop
      (𝓝 (sourceRate F (fun l => k (e l)) (profileSingletons k).card)) := by
  rw [← profileIntegralExpansion_eq_sourceRate F (fun r hr => (hF r hr).1)
    (profileSingletons k).card (profileSingletons k).card k rfl le_rfl hk e he her]
  exact tendsto_profileIntegralExpansion M c F hF _ k le_rfl hk

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2; mohle_sagitov1999_preprint, eq. (11), p. 3;
mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem rateChain_entry_eq_sourceRate
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ)
    {g : ℕ} (e : Fin g → ℕ) (he : Function.Injective e)
    (her : ∀ i, 2 ≤ ancestralMergerProfile hπσ i ↔ ∃ l, e l = i) :
    R.Q π σ = sourceRate F (fun l => ancestralMergerProfile hπσ (e l))
      (profileSingletons (ancestralMergerProfile hπσ)).card := by
  have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR π) σ
  simp only [hne, ↓reduceIte, sub_zero] at h1
  have h2 := tendsto_profileSamplingWeight_sourceRate M c F hF (ancestralMergerProfile hπσ)
    (ancestralMergerProfile_nontrivial hπσ hne) e he her
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop σ.parts.card] with N hN
  rw [(M N).ancestralMatrix_eq_profileSamplingWeight hπσ hN]

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
theorem rateChain_entry_eq_sum_integrals
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ)
    {g : ℕ} (e : Fin g → ℕ) (he : Function.Injective e)
    (her : ∀ i, 2 ≤ ancestralMergerProfile hπσ i ↔ ∃ l, e l = i) :
    R.Q π σ = ∑ j ∈ range ((profileSingletons (ancestralMergerProfile hπσ)).card / 2 + 1),
      ∫ x, (∏ l : Fin g, ((x.val (Fin.castAdd j l) : ℝ)) ^ (ancestralMergerProfile hπσ (e l) - 2)) *
          sourceT (g + j) g (profileSingletons (ancestralMergerProfile hπσ)).card x
        ∂(F (g + j) : Measure (FiniteCoalescentSimplex (g + j))) := by
  rw [rateChain_entry_eq_sourceRate M c F hF R hR hπσ hne e he her, sourceRate_eq_sum]

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def heavySet (k : ℕ →₀ ℕ) : Finset ℕ := k.support.filter (fun i => 2 ≤ k i)

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def heavyCount (k : ℕ →₀ ℕ) : ℕ := (heavySet k).card

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def heavyEnum (k : ℕ →₀ ℕ) : Fin (heavyCount k) → ℕ :=
  fun l => (heavySet k).orderEmbOfFin rfl l

theorem heavyEnum_injective (k : ℕ →₀ ℕ) : Function.Injective (heavyEnum k) :=
  fun _ _ h => ((heavySet k).orderEmbOfFin rfl).injective h

theorem heavyEnum_spec (k : ℕ →₀ ℕ) (i : ℕ) : 2 ≤ k i ↔ ∃ l, heavyEnum k l = i := by
  have h : i ∈ heavySet k ↔ 2 ≤ k i := by
    simp only [heavySet, mem_filter, Finsupp.mem_support_iff]
    omega
  have hr := Finset.range_orderEmbOfFin (heavySet k) rfl
  rw [← h, ← Finset.mem_coe, ← hr]
  exact Iff.rfl

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3. -/
def profileRate (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)) (k : ℕ →₀ ℕ) : ℝ :=
  sourceRate F (fun l : Fin (heavyCount k) => k (heavyEnum k l)) (profileSingletons k).card

open scoped Classical in
/-- Source: mohle_sagitov1999_preprint, eq. (15), p. 4. -/
theorem rateChain_diagonal_eq_neg_sum
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    (π : Finpartition (univ : Finset α)) :
    R.Q π π = - ∑ σ ∈ univ.erase π,
      (if h : π ≤ σ then profileRate F (ancestralMergerProfile h) else 0) := by
  have hrate := R.rate_eq_sum π
  unfold Rhone.MarkovChain.RateChain.rate at hrate
  have hq : R.Q π π = - ∑ y ∈ univ.erase π, R.Q π y := by linarith
  rw [hq]
  congr 1
  apply sum_congr rfl
  intro σ hσ
  have hne : π ≠ σ := (mem_erase.mp hσ).1.symm
  by_cases h : π ≤ σ
  · simp only [h, ↓reduceDIte]
    exact rateChain_entry_eq_sourceRate M c F hF R hR h hne (heavyEnum _)
      (heavyEnum_injective _) (heavyEnum_spec _)
  · simp only [h, ↓reduceDIte]
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR π) σ
    simp only [hne, ↓reduceIte, sub_zero, (M _).ancestralMatrix_eq_zero_of_not_refines h,
      zero_div] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

open Rhone.MarkovChain.CanningsModel in
/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (16), p. 4;
mohle_sagitov1999_preprint, eq. (19), p. 5; mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem exists_sourceFamily_and_rateChain
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L))
    (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
      (∀ r, 0 < r → CentralMomentRepresentation M r (fun N => (M N).pairCoalProb) (F r)) ∧
      ∃ R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
          atTop (𝓝 R.Q) := by
  obtain ⟨ν, hν, _⟩ := existsUnique_normalizedPositiveFamily M hc hordered
  obtain ⟨R, hR, _⟩ :=
    existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments
      (α := α) M (fun N => (M N).pairCoalProb) hc hordered
  refine ⟨fun r => match r with | 0 => 0 | n + 1 => ν n, ?_, R, hR⟩
  intro r hr
  cases r with
  | zero => omega
  | succ n => exact hν.1 n

end Rhone.Coalescent.MohleSagitov.IntegralRates
