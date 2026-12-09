/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.EffectiveSize
public import Rhone.MarkovChain.WrightFisher
public import Rhone.MarkovChain.Moran
public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity
public import Rhone.MarkovChain.VaryingSizeVarianceEffective
public import Rhone.MarkovChain.CanningsCountChain
public import Rhone.MarkovChain.CanningsHeterozygosity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.Field.Basic

/-! # Spectral, inbreeding and variance effective sizes of neutral count chains -/

@[expose] public section

namespace Rhone.MarkovChain.EffectiveSpectrum

open Finset Matrix Rhone.MarkovChain Rhone.MarkovChain.EffectiveSize
open scoped Matrix.Norms.Operator

def IsPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ K *ᵥ v = lam • v) ∧
    ∀ μ ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ lam

abbrev Interior (M : ℕ) := {i : Fin (M + 1) // 0 < i.val ∧ i.val < M}

def killed (M : ℕ) (T : ℕ → ℕ → ℝ) : Matrix (Interior M) (Interior M) ℝ :=
  fun i j => T i.1.val j.1.val

noncomputable def Hfun (M : ℕ) (i : ℕ) : ℝ := ((i : ℝ) / M) * (1 - (i : ℝ) / M)

noncomputable def freq (M : ℕ) (i : ℕ) : ℝ := (i : ℝ) / M

noncomputable def wfOp (M N : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun i => ∑ j ∈ range (N + 1), binomRow N ((i : ℝ) / M) j * f j

noncomputable def moranOp (N : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun i => ∑ j ∈ range (N + 1), moranRow N 1 i j * f j

noncomputable def moranIter (N k : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := (moranOp N)^[k] f

noncomputable def stageOp (M k : ℕ → ℕ) (j : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  moranIter (M j) (k j) (wfOp (M j) (M (j + 1)) f)

noncomputable def cycleOp (M k : ℕ → ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | j + 1, f => cycleOp M k j (stageOp M k j f)

noncomputable def cycleKernel (M k : ℕ → ℕ) (m : ℕ) (i j : ℕ) : ℝ :=
  cycleOp M k m (fun y => if y = j then 1 else 0) i

noncomputable def cycleMult (M k : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∏ j ∈ range m, (1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M (j + 1) : ℝ))

def cycleSteps (k : ℕ → ℕ) (m : ℕ) : ℕ := ∑ j ∈ range m, (k j + 1)

noncomputable def cycleNe (L : ℝ) (T : ℕ) : ℝ := 1 / (1 - L ^ (1 / (T : ℝ)))

def killedK {N : ℕ} (K : CountKernel N) : Matrix (Interior N) (Interior N) ℝ :=
  fun i j => K i.1 j.1

theorem isPerronRoot_of_pos_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : ∀ i j, 0 ≤ K i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i) (lam : ℝ)
    (h : K *ᵥ v = lam • v) : IsPerronRoot K lam := by
  refine ⟨⟨v, hv, h⟩, ?_⟩
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  have hw' : ∀ i, μ * w i = ∑ j, (K i j : ℂ) * w j := by
    intro i
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    simp only [Complex.coe_algebraMap, Matrix.sub_apply, algebraMap_matrix_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_apply, mul_comm, mul_sub, mul_ite, mul_zero,
      sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at this
    rw [sub_eq_zero] at this
    rw [this]
    simp [mul_comm]
  obtain ⟨j0, hj0⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    exact hw0 (funext fun j => by_contra fun hj => hcon ⟨j, hj⟩)
  have : Nonempty ι := ⟨j0⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖ / v j)
    ⟨j0, Finset.mem_univ _⟩
  have hr0 : 0 < ‖w i0‖ / v i0 :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.2 hj0) (hv j0)) (hmax j0 (Finset.mem_univ _))
  have hwpos : 0 < ‖w i0‖ := by
    have := mul_pos hr0 (hv i0)
    rwa [div_mul_cancel₀ _ (hv i0).ne'] at this
  have h1 : ‖μ‖ * ‖w i0‖ ≤ ∑ j, K i0 j * ‖w j‖ := by
    calc ‖μ‖ * ‖w i0‖ = ‖μ * w i0‖ := (norm_mul _ _).symm
      _ = ‖∑ j, (K i0 j : ℂ) * w j‖ := by rw [hw' i0]
      _ ≤ ∑ j, ‖(K i0 j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j, K i0 j * ‖w j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK i0 j)]
  have h2 : ∑ j, K i0 j * ‖w j‖ ≤ ‖w i0‖ / v i0 * ∑ j, K i0 j * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hmax j (Finset.mem_univ _)
    have hj : ‖w j‖ = ‖w j‖ / v j * v j := (div_mul_cancel₀ _ (hv j).ne').symm
    calc K i0 j * ‖w j‖ = K i0 j * (‖w j‖ / v j * v j) := by rw [← hj]
      _ ≤ K i0 j * (‖w i0‖ / v i0 * v j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (hv j).le) (hK i0 j)
      _ = ‖w i0‖ / v i0 * (K i0 j * v j) := by ring
  have h3 : ∑ j, K i0 j * v j = lam * v i0 := by
    have := congrFun h i0
    simpa [Matrix.mulVec, dotProduct] using this
  rw [h3] at h2
  have h4 : ‖μ‖ * ‖w i0‖ ≤ lam * ‖w i0‖ := by
    calc ‖μ‖ * ‖w i0‖ ≤ ‖w i0‖ / v i0 * (lam * v i0) := h1.trans h2
      _ = lam * ‖w i0‖ := by field_simp [(hv i0).ne']
  exact le_of_mul_le_mul_right h4 hwpos

theorem Hfun_boundary {M i : ℕ} (hi : i ≤ M) (h : ¬ (0 < i ∧ i < M)) : Hfun M i = 0 := by
  unfold Hfun
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · have : i = M := by omega
    subst this
    have : (i : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp [this]

theorem Hfun_pos {M i : ℕ} (h : 0 < i ∧ i < M) : 0 < Hfun M i := by
  unfold Hfun
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h0 : (0 : ℝ) < i := by exact_mod_cast h.1
  have h1 : (i : ℝ) < M := by exact_mod_cast h.2
  have : 0 < 1 - (i : ℝ) / M := by rw [sub_pos, div_lt_one hM]; exact h1
  positivity

theorem sum_interior (N : ℕ) (g : ℕ → ℝ) (hg : ∀ j ≤ N, ¬ (0 < j ∧ j < N) → g j = 0) :
    ∑ j : Interior N, g j.1.val = ∑ j ∈ range (N + 1), g j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => g j) (N + 1)]
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin (N + 1) => 0 < j.val ∧ j.val < N)
    (by intro x; simp) (fun j : Fin (N + 1) => g j.val)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact (hg j.val (Nat.lt_succ_iff.1 j.2) h).symm

theorem perron_interior (N : ℕ) (T : ℕ → ℕ → ℝ) (c : ℝ)
    (hT : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ T i j)
    (heig : ∀ i ≤ N, ∑ j ∈ range (N + 1), T i j * Hfun N j = c * Hfun N i) :
    IsPerronRoot (killed N T) c := by
  refine isPerronRoot_of_pos_eigenvector _ (fun i j => hT _ (Nat.lt_succ_iff.1 i.1.2) _
    (Nat.lt_succ_iff.1 j.1.2)) (fun i => Hfun N i.1.val) (fun i => Hfun_pos i.2) c ?_
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [sum_interior N (fun j => T i.1.val j * Hfun N j) (fun j hj hb => by
    rw [Hfun_boundary hj hb, mul_zero])]
  exact heig _ (Nat.lt_succ_iff.1 i.1.2)

theorem sum_interior_fin (N : ℕ) (g : Fin (N + 1) → ℝ)
    (hg : ∀ j : Fin (N + 1), ¬ (0 < j.val ∧ j.val < N) → g j = 0) :
    ∑ j : Interior N, g j.1 = ∑ j, g j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin (N + 1) => 0 < j.val ∧ j.val < N)
    (by intro x; simp) g]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact (hg j h).symm

theorem perron_killedK (N : ℕ) (K : CountKernel N) (hK : ∀ i j, 0 ≤ K i j) (c : ℝ)
    (heig : ∀ i : Fin (N + 1), ∑ j, K i j * Hfun N j.val = c * Hfun N i.val) :
    IsPerronRoot (killedK K) c := by
  refine isPerronRoot_of_pos_eigenvector _ (fun i j => hK _ _) (fun i => Hfun N i.1.val)
    (fun i => Hfun_pos i.2) c ?_
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  refine (sum_interior_fin N (fun j : Fin (N + 1) => K i.1 j * Hfun N j.val) (fun j hj => by
      rw [Hfun_boundary (Nat.lt_succ_iff.1 j.2) hj, mul_zero])).trans (heig _)

theorem Hfun_eq_het (N n : ℕ) : Hfun N n = het N n / 2 := by
  unfold Hfun het; ring

theorem wf_Hfun_eig (M : ℕ) (i : Fin (M + 1)) :
    ∑ j, wf M i j * Hfun M j.val = (1 - 1 / (M : ℝ)) * Hfun M i.val := by
  have h := wf_expect_het M i
  simp only [CountKernel.expect] at h
  have : ∑ j, wf M i j * Hfun M j.val = (∑ j, wf M i j * het M j.val) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Hfun_eq_het]; ring
  rw [this, h, Hfun_eq_het]; ring

theorem wf_neutral_perron (M : ℕ) :
    (∀ i : Fin (M + 1), ∑ j, wf M i j * Hfun M j.val = (1 - 1 / (M : ℝ)) * Hfun M i.val) ∧
    IsPerronRoot (killedK (wf M)) (1 - 1 / (M : ℝ)) :=
  ⟨wf_Hfun_eig M, perron_killedK M (wf M) (wf_isStochastic M).1 _ (wf_Hfun_eig M)⟩

theorem card_filter_lt_fin (N : ℕ) (i : Fin (N + 1)) :
    (Finset.univ.filter (fun k : Fin N => k.val < i.val)).card = i.val := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter (fun k : Fin N => k.val < i.val)).map Fin.valEmbedding =
      Finset.range i.val := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      exact ⟨⟨x, by have := i.2; omega⟩, hx, rfl⟩
  rw [this, Finset.card_range]

def Good (n m : ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∃ P : ℕ → ℕ → ℝ, (∀ i ≤ n, ∀ j ≤ m, 0 ≤ P i j) ∧ (∀ i ≤ n, ∑ j ∈ range (m + 1), P i j = 1) ∧
    ∀ f, ∀ i ≤ n, T f i = ∑ j ∈ range (m + 1), P i j * f j

theorem Good.congr {n m : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) {f g : ℕ → ℝ}
    (hfg : ∀ j ≤ m, f j = g j) : ∀ i ≤ n, T f i = T g i := by
  obtain ⟨P, -, -, hP⟩ := h
  intro i hi
  rw [hP f i hi, hP g i hi]
  exact Finset.sum_congr rfl fun j hj => by rw [hfg j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

theorem Good.lin {n m : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) (a b c : ℝ) (f g : ℕ → ℝ)
    (i : ℕ) (hi : i ≤ n) :
    T (fun j => a * f j + b * g j + c) i = a * T f i + b * T g i + c := by
  obtain ⟨P, -, hs, hP⟩ := h
  rw [hP _ i hi, hP f i hi, hP g i hi]
  have : ∑ j ∈ range (m + 1), P i j * (a * f j + b * g j + c) =
      a * ∑ j ∈ range (m + 1), P i j * f j + b * ∑ j ∈ range (m + 1), P i j * g j +
        c * ∑ j ∈ range (m + 1), P i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hs i hi]; ring

theorem Good.smul {n m : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) (a : ℝ) (f : ℕ → ℝ)
    (i : ℕ) (hi : i ≤ n) : T (fun j => a * f j) i = a * T f i := by
  have := h.lin a 0 0 f f i hi
  simpa using this

theorem Good.comp {n m l : ℕ} {T T' : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) (h' : Good m l T') :
    Good n l (fun f => T (T' f)) := by
  obtain ⟨P, hP0, hP1, hP⟩ := h
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := h'
  refine ⟨fun i l' => ∑ j ∈ range (m + 1), P i j * Q j l', ?_, ?_, ?_⟩
  · intro i hi l' hl'
    exact Finset.sum_nonneg fun j hj =>
      mul_nonneg (hP0 i hi j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (hQ0 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) l' hl')
  · intro i hi
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← hP1 i hi]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hQ1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_one]
  · intro f i hi
    change T (T' f) i = ∑ l' ∈ range (l + 1), (∑ j ∈ range (m + 1), P i j * Q j l') * f l'
    rw [hP _ i hi]
    have : ∀ j ∈ range (m + 1), P i j * T' f j =
        ∑ l' ∈ range (l + 1), P i j * Q j l' * f l' := fun j hj => by
      rw [hQ f j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l' _ => by rw [Finset.sum_mul]

theorem Good.eig_comp {n m : ℕ} {T T' : (ℕ → ℝ) → ℕ → ℝ} (hT : Good n m T) {f g h : ℕ → ℝ}
    {a b : ℝ} (h1 : ∀ j ≤ m, T' f j = a * g j) (h2 : ∀ i ≤ n, T g i = b * h i) :
    ∀ i ≤ n, T (T' f) i = a * b * h i := by
  intro i hi
  rw [hT.congr (g := fun j => a * g j) h1 i hi, hT.smul a g i hi, h2 i hi]; ring

theorem good_id (n : ℕ) : Good n n (fun f => f) := by
  refine ⟨fun i j => if i = j then 1 else 0,
    fun i _ j _ => by
      change 0 ≤ (if i = j then (1 : ℝ) else 0)
      split_ifs <;> norm_num,
    fun i hi => ?_, fun f i hi => ?_⟩
  · simp [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff.2 hi]
  · simp [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff.2 hi]

theorem good_iterate {n : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n n T) (k : ℕ) :
    Good n n (fun f => T^[k] f) := by
  induction k with
  | zero => simpa using good_id n
  | succ k ih =>
    have : (fun f => T^[k + 1] f) = fun f => T (T^[k] f) :=
      funext fun f => Function.iterate_succ_apply' _ _ _
    rw [this]
    exact h.comp ih

theorem iter_eig {n : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (hT : Good n n T) (g : ℕ → ℝ) (c : ℝ)
    (heig : ∀ i ≤ n, T g i = c * g i) (k : ℕ) : ∀ i ≤ n, T^[k] g i = c ^ k * g i := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    rw [hT.congr (g := fun j => c ^ k * g j) ih i hi, hT.smul _ g i hi, heig i hi]; ring

theorem wfOp_good (M N : ℕ) : Good M N (wfOp M N) := by
  refine ⟨fun i j => binomRow N ((i : ℝ) / M) j, ?_, ?_, fun f i hi => rfl⟩
  · intro i hi j hj
    exact binomRow_nonneg (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)) j
  · intro i hi; exact sum_binomRow _ _

theorem moranOp_good (N : ℕ) : Good N N (moranOp N) := by
  refine ⟨fun i j => moranRow N 1 i j, ?_, ?_, fun f i hi => rfl⟩
  · intro i hi j hj
    have h := (moran_isStochastic (r := 1) one_pos N).1 ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j, Nat.lt_succ_of_le hj⟩
    simpa [moran_apply] using h
  · intro i hi
    have := sum_moranRow_mul (N := N) (r := 1) (fun _ => (1 : ℝ)) hi
    simp only [mul_one] at this
    rw [this]; ring

theorem wfOp_eq_resize (M N i : ℕ) (hi : i ≤ M) (f : ℕ → ℝ) :
    wfOp M N f i = ∑ j, wfResize M N ⟨i, Nat.lt_succ_of_le hi⟩ j * f j.val := by
  unfold wfOp wfResize
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N (((i : ℕ) : ℝ) / M) j * f j) (N + 1)]

theorem wfOp_Hfun (M N : ℕ) (hN : 0 < N) : ∀ i ≤ M,
    wfOp M N (Hfun N) i = (1 - 1 / (N : ℝ)) * Hfun M i := by
  intro i hi
  rw [wfOp_eq_resize M N i hi]
  have h := wfResize_expect_het M hN ⟨i, Nat.lt_succ_of_le hi⟩
  have : ∑ j, wfResize M N ⟨i, Nat.lt_succ_of_le hi⟩ j * Hfun N j.val =
      (∑ j, wfResize M N ⟨i, Nat.lt_succ_of_le hi⟩ j * het N j.val) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Hfun_eq_het]; ring
  rw [this, h, Hfun_eq_het]; ring

theorem moranOp_eq_expect (N i : ℕ) (hi : i ≤ N) (f : ℕ → ℝ) :
    moranOp N f i = (moran N 1).expect (fun j => f j.val) ⟨i, Nat.lt_succ_of_le hi⟩ := by
  unfold moranOp CountKernel.expect
  exact (Fin.sum_univ_eq_sum_range (fun j => moranRow N 1 i j * f j) (N + 1)).symm

theorem moranOp_Hfun (N : ℕ) :
    ∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i := by
  intro i hi
  rw [moranOp_eq_expect N i hi]
  have h := moran_expect_het N ⟨i, Nat.lt_succ_of_le hi⟩
  have : (moran N 1).expect (fun j => Hfun N j.val) ⟨i, Nat.lt_succ_of_le hi⟩ =
      ((moran N 1).expect (fun j => het N j.val) ⟨i, Nat.lt_succ_of_le hi⟩) / 2 := by
    unfold CountKernel.expect
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by simp only [Hfun_eq_het]; ring
  rw [this, h, Hfun_eq_het]; ring

theorem moranOp_freq (N : ℕ) : ∀ i ≤ N, moranOp N (freq N) i = freq N i := by
  intro i hi
  rw [moranOp_eq_expect N i hi]
  have h := moran_expect_id_neutral N ⟨i, Nat.lt_succ_of_le hi⟩
  have : (moran N 1).expect (fun j => freq N j.val) ⟨i, Nat.lt_succ_of_le hi⟩ =
      ((moran N 1).expect (fun j => (j : ℝ)) ⟨i, Nat.lt_succ_of_le hi⟩) / N := by
    unfold CountKernel.expect
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by unfold freq; push_cast; ring
  rw [this, h]; unfold freq; simp

theorem stageOp_good (M k : ℕ → ℕ) (j : ℕ) : Good (M j) (M (j + 1)) (stageOp M k j) :=
  (good_iterate (moranOp_good (M j)) (k j)).comp (wfOp_good (M j) (M (j + 1)))

theorem cycleOp_good (M k : ℕ → ℕ) (m : ℕ) : Good (M 0) (M m) (cycleOp M k m) := by
  induction m with
  | zero => simpa [cycleOp] using good_id (M 0)
  | succ m ih => exact ih.comp (stageOp_good M k m)

theorem stageOp_Hfun (M k : ℕ → ℕ) (j : ℕ) (hM : 0 < M (j + 1)) : ∀ i ≤ M j,
    stageOp M k j (Hfun (M (j + 1))) i =
      ((1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j) * (1 - 1 / (M (j + 1) : ℝ))) * Hfun (M j) i := by
  intro i hi
  have h := (good_iterate (moranOp_good (M j)) (k j)).eig_comp (T' := wfOp (M j) (M (j + 1)))
    (f := Hfun (M (j + 1))) (g := Hfun (M j)) (h := Hfun (M j)) (a := 1 - 1 / (M (j + 1) : ℝ))
    (b := (1 - 2 / ((M j : ℝ) ^ 2)) ^ (k j)) (wfOp_Hfun (M j) (M (j + 1)) hM)
    (iter_eig (moranOp_good (M j)) (Hfun (M j)) _ (moranOp_Hfun (M j)) (k j)) i hi
  unfold stageOp moranIter
  rw [h]; ring

theorem cycle_Hfun (M k : ℕ → ℕ) (hM : ∀ j, 0 < M j) (m : ℕ) : ∀ i ≤ M 0,
    cycleOp M k m (Hfun (M m)) i = cycleMult M k m * Hfun (M 0) i := by
  induction m with
  | zero => intro i _; simp [cycleOp, cycleMult]
  | succ m ih =>
    intro i hi
    have h := (cycleOp_good M k m).eig_comp (T' := stageOp M k m) (f := Hfun (M (m + 1)))
      (g := Hfun (M m)) (h := Hfun (M 0))
      (a := (1 - 2 / ((M m : ℝ) ^ 2)) ^ (k m) * (1 - 1 / (M (m + 1) : ℝ)))
      (b := cycleMult M k m) (stageOp_Hfun M k m (hM _)) ih i hi
    change cycleOp M k m (stageOp M k m (Hfun (M (m + 1)))) i = _
    have e : cycleMult M k (m + 1) = cycleMult M k m *
        ((1 - 2 / ((M m : ℝ) ^ 2)) ^ (k m) * (1 - 1 / (M (m + 1) : ℝ))) := by
      unfold cycleMult; rw [Finset.prod_range_succ]
    rw [h, e]; ring

theorem Good.nonneg {n m : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) (f : ℕ → ℝ)
    (hf : ∀ j ≤ m, 0 ≤ f j) (i : ℕ) (hi : i ≤ n) : 0 ≤ T f i := by
  obtain ⟨P, hP0, -, hP⟩ := h
  rw [hP f i hi]
  exact Finset.sum_nonneg fun j hj => mul_nonneg
    (hP0 i hi j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    (hf j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))

theorem Good.expand {n m : ℕ} {T : (ℕ → ℝ) → ℕ → ℝ} (h : Good n m T) (f : ℕ → ℝ) (i : ℕ)
    (hi : i ≤ n) :
    T f i = ∑ j ∈ range (m + 1), T (fun l => if l = j then 1 else 0) i * f j := by
  obtain ⟨P, -, -, hP⟩ := h
  rw [hP f i hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hP _ i hi]
  simp [Finset.sum_ite_eq', hj]

theorem cycleMult_nonneg (M k : ℕ → ℕ) (hM : ∀ j, 2 ≤ M j) (m : ℕ) : 0 ≤ cycleMult M k m := by
  unfold cycleMult
  refine Finset.prod_nonneg fun j _ => mul_nonneg (pow_nonneg ?_ _) ?_
  · have : (4 : ℝ) ≤ (M j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ M j := by exact_mod_cast hM j
      nlinarith
    have : 2 / (M j : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · have : (2 : ℝ) ≤ M (j + 1) := by exact_mod_cast hM (j + 1)
    have : 1 / (M (j + 1) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

theorem cycleNe_spec {L : ℝ} (hL : 0 ≤ L) {T : ℕ} (hT : T ≠ 0) :
    (1 - 1 / cycleNe L T) ^ T = L := by
  unfold cycleNe
  rw [one_div_one_div, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  have : (1 / (T : ℝ)) * (T : ℝ) = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem cycleSteps_pos (k : ℕ → ℕ) {m : ℕ} (hm : 0 < m) : cycleSteps k m ≠ 0 := by
  unfold cycleSteps
  have : 0 < ∑ j ∈ range m, (k j + 1) :=
    Finset.sum_pos (fun j _ => Nat.succ_pos _) ⟨0, Finset.mem_range.2 hm⟩
  omega

theorem cycleMult_zero (M : ℕ → ℕ) (m : ℕ) :
    cycleMult M (fun _ => 0) m = ∏ j ∈ range m, (1 - 1 / (M (j + 1) : ℝ)) := by
  simp [cycleMult]

theorem cycleSteps_zero (m : ℕ) : cycleSteps (fun _ => 0) m = m := by simp [cycleSteps]

theorem moran_iter_var (N : ℕ) (k i : ℕ) (hi : i ≤ N) :
    moranIter N k (fun y => (freq N y - freq N i) ^ 2) i =
      freq N i * (1 - freq N i) * (1 - (1 - 2 / (N : ℝ) ^ 2) ^ k) := by
  have e : (fun y => (freq N y - freq N i) ^ 2) =
      fun y => (-1) * Hfun N y + (1 - 2 * freq N i) * freq N y + freq N i ^ 2 := by
    funext y; unfold Hfun freq; ring
  have hg := good_iterate (moranOp_good N) k
  unfold moranIter
  rw [e, hg.lin _ _ _ _ _ i hi,
    iter_eig (moranOp_good N) (Hfun N) _ (moranOp_Hfun N) k i hi,
    iter_eig (moranOp_good N) (freq N) 1 (fun i hi => by rw [moranOp_freq N i hi, one_mul]) k i hi]
  have e2 : Hfun N i = freq N i * (1 - freq N i) := rfl
  rw [e2]; ring

theorem moran_nonneg_row (N : ℕ) : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ moranRow N 1 i j := by
  intro i hi j hj
  have h := (moran_isStochastic (r := 1) one_pos N).1 ⟨i, Nat.lt_succ_of_le hi⟩
    ⟨j, Nat.lt_succ_of_le hj⟩
  simpa [moran_apply] using h

theorem moran_perron (N : ℕ) :
    (∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i) ∧
    IsPerronRoot (killed N (fun i j => moranRow N 1 i j)) (1 - 2 / (N : ℝ) ^ 2) :=
  ⟨moranOp_Hfun N, perron_interior N _ _ (moran_nonneg_row N) (fun i hi => moranOp_Hfun N i hi)⟩

/--
Source: felsenstein_teg2019, sec. VI.4, pp. 257–259, eq. (VI-10), eq. (VI-16); felsenstein_teg2019,
sec. VI.6, p. 266, eq. (VI-31). -/
theorem effective_size_eigenvalue_wf_haploid_neutral (M : ℕ) (hM : 2 ≤ M) :
    (∀ i : Fin (M + 1), ∑ j, wf M i j * Hfun M j.val = (1 - 1 / (M : ℝ)) * Hfun M i.val) ∧
    IsPerronRoot (killedK (wf M)) (1 - 1 / (M : ℝ)) ∧
    1 / (1 - (1 - 1 / (M : ℝ))) = (M : ℝ) := by
  have h := wf_neutral_perron M
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  refine ⟨h.1, h.2, ?_⟩
  have : (1 - (1 - 1 / (M : ℝ))) = 1 / M := by ring
  rw [this, one_div_one_div]

/--
Source: felsenstein_teg2019, sec. VI.4, pp. 257–259, eq. (VI-10), eq. (VI-16); felsenstein_teg2019,
sec. VI.6, p. 266, eq. (VI-31). -/
theorem effective_size_eigenvalue_wf_diploid_neutral (N : ℕ) (hN : 1 ≤ N) :
    (∀ i : Fin (2 * N + 1),
        ∑ j, wf (2 * N) i j * Hfun (2 * N) j.val =
          (1 - 1 / ((2 * N : ℕ) : ℝ)) * Hfun (2 * N) i.val) ∧
    IsPerronRoot (killedK (wf (2 * N))) (1 - 1 / ((2 * N : ℕ) : ℝ)) ∧
    1 / (1 - (1 - 1 / ((2 * N : ℕ) : ℝ))) = ((2 * N : ℕ) : ℝ) ∧
    1 / (2 * (1 - (1 - 1 / ((2 * N : ℕ) : ℝ)))) = (N : ℝ) := by
  have hM : 2 ≤ 2 * N := by omega
  have h := wf_neutral_perron (2 * N)
  have hM0 : ((2 * N : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (1 - (1 - 1 / ((2 * N : ℕ) : ℝ))) = 1 / ((2 * N : ℕ) : ℝ) := by ring
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [e, one_div_one_div]
  · rw [e]; push_cast; field_simp

/-- Source: etheridge2009_orsay, Definition 1.8, pp. 7–9. -/
theorem effective_size_eigenvalue_cannings_neutral {N : ℕ} {Ω : Type*} [Fintype Ω]
    (Mod : CanningsModel N Ω) (k : Fin N) (hN : 2 ≤ N) :
    let c : ℝ := (∑ ω, Mod.w ω * ((Mod.ν ω k : ℝ) - 1) ^ 2) / ((N : ℝ) - 1)
    (∀ i : Fin (N + 1), ∑ j, Mod.countKernel i j * Hfun N j.val = (1 - c) * Hfun N i.val) ∧
    (0 < c → IsPerronRoot (killedK Mod.countKernel) (1 - c) ∧ 1 / (1 - (1 - c)) = 1 / c) ∧
    (c = 0 → ∀ i j : Fin (N + 1), Mod.countKernel i j = if i = j then 1 else 0) := by
  intro c
  have heig : ∀ i : Fin (N + 1),
      ∑ j, Mod.countKernel i j * Hfun N j.val = (1 - c) * Hfun N i.val := by
    intro i
    have h := Mod.countChain_expect_het ⟨0, by omega⟩ i
    rw [FinChain.expect_apply] at h
    have hc : Mod.offspringVariance ⟨0, by omega⟩ = ∑ ω, Mod.w ω * ((Mod.ν ω k : ℝ) - 1) ^ 2 := by
      rw [Mod.offspringVariance_eq ⟨0, by omega⟩ k]; rfl
    have h' : ∑ j, Mod.countKernel i j * het N j.val = (1 - c) * het N i.val := by
      have e : Mod.countChain.P = Mod.countKernel := Mod.countChain_P
      rw [e] at h
      simpa [hc, c] using h
    have : ∑ j, Mod.countKernel i j * Hfun N j.val =
        (∑ j, Mod.countKernel i j * het N j.val) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [Hfun_eq_het]; ring
    rw [this, h', Hfun_eq_het]; ring
  refine ⟨heig, fun hc => ⟨perron_killedK N Mod.countKernel
    (Mod.countKernel_isStochastic.1) _ heig, by simp⟩, fun hc0 => ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hS : ∑ ω, Mod.w ω * ((Mod.ν ω k : ℝ) - 1) ^ 2 = 0 := by
    have := hc0
    simp only [c] at this
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hN1.ne'
  intro i j
  have hz : ∀ l : Fin N, ∀ ω, Mod.w ω ≠ 0 → Mod.ν ω l = 1 := by
    intro l ω hw
    have hSl : ∑ ω, Mod.w ω * ((Mod.ν ω l : ℝ) - 1) ^ 2 = 0 := by
      have := Mod.offspringVariance_eq k l
      unfold CanningsModel.offspringVariance at this
      rw [← this]; exact hS
    have hnn : ∀ ω ∈ Finset.univ, 0 ≤ Mod.w ω * ((Mod.ν ω l : ℝ) - 1) ^ 2 :=
      fun ω _ => mul_nonneg (Mod.w_nonneg ω) (sq_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hSl ω (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hw
    · have : (Mod.ν ω l : ℝ) = 1 := by nlinarith [sq_nonneg ((Mod.ν ω l : ℝ) - 1)]
      exact_mod_cast this
  unfold CanningsModel.countKernel
  have : ∀ ω, (if (∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < i.val), Mod.ν ω l) = j.val
      then Mod.w ω else 0) = if i = j then Mod.w ω else 0 := by
    intro ω
    by_cases hw : Mod.w ω = 0
    · simp [hw]
    · have : (∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < i.val), Mod.ν ω l) = i.val := by
        rw [Finset.sum_congr rfl (fun l _ => hz l ω hw)]
        simp [card_filter_lt_fin]
      rw [this]
      simp [Fin.ext_iff]
  rw [Finset.sum_congr rfl (fun ω _ => this ω)]
  by_cases hij : i = j
  · simp [hij, Mod.sum_w]
  · simp [hij]

theorem periodic_eigen (M k : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hM : ∀ j, 2 ≤ M j)
    (hper : ∀ j, M (j + m) = M j ∧ k (j + m) = k j) :
    (∀ i ≤ M 0, cycleOp M k m (Hfun (M 0)) i = cycleMult M k m * Hfun (M 0) i) ∧
    IsPerronRoot (killed (M 0) (cycleKernel M k m)) (cycleMult M k m) ∧
    (1 - 1 / cycleNe (cycleMult M k m) (cycleSteps k m)) ^ (cycleSteps k m) = cycleMult M k m := by
  have hM' : ∀ j, 0 < M j := fun j => by have := hM j; omega
  have hmm : M m = M 0 := by simpa using (hper 0).1
  have hH := cycle_Hfun M k hM' m
  rw [hmm] at hH
  refine ⟨hH, ?_, cycleNe_spec (cycleMult_nonneg M k hM m) (cycleSteps_pos k hm)⟩
  have hG := cycleOp_good M k m
  rw [hmm] at hG
  refine perron_interior (M 0) (cycleKernel M k m) _ (fun i hi j hj => ?_) (fun i hi => ?_)
  · exact hG.nonneg _ (fun l _ => by split_ifs <;> norm_num) i hi
  · have := hG.expand (Hfun (M 0)) i hi
    rw [← hH i hi, this]
    rfl

/--
Source: felsenstein_teg2019, sec. VI.4, pp. 258–259, eq. (VI-11)–(VI-16); felsenstein_teg2019, sec.
VI.7, pp. 268–270, eq. (VI-39)–(VI-44). -/
theorem effective_size_eigenvalue_wf_haploid_varying_n (M : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hM : ∀ j, 2 ≤ M j) (hper : ∀ j, M (j + m) = M j) :
    (∀ i ≤ M 0, cycleOp M (fun _ => 0) m (Hfun (M 0)) i =
        (∏ j ∈ range m, (1 - 1 / (M (j + 1) : ℝ))) * Hfun (M 0) i) ∧
    IsPerronRoot (killed (M 0) (cycleKernel M (fun _ => 0) m))
        (∏ j ∈ range m, (1 - 1 / (M (j + 1) : ℝ))) ∧
    (1 - 1 / cycleNe (∏ j ∈ range m, (1 - 1 / (M (j + 1) : ℝ))) m) ^ m =
        ∏ j ∈ range m, (1 - 1 / (M (j + 1) : ℝ)) := by
  have h := periodic_eigen M (fun _ => 0) m hm hM (fun j => ⟨hper j, rfl⟩)
  rw [cycleMult_zero, cycleSteps_zero] at h
  exact h

/--
Source: felsenstein_teg2019, sec. VI.4, pp. 258–259, eq. (VI-11)–(VI-16); felsenstein_teg2019, sec.
VI.7, pp. 268–270, eq. (VI-39)–(VI-44). -/
theorem effective_size_eigenvalue_wf_diploid_varying_n (N : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hN : ∀ j, 1 ≤ N j) (hper : ∀ j, N (j + m) = N j) :
    (∀ i ≤ 2 * N 0, cycleOp (fun j => 2 * N j) (fun _ => 0) m (Hfun (2 * N 0)) i =
        (∏ j ∈ range m, (1 - 1 / (2 * (N (j + 1) : ℝ)))) * Hfun (2 * N 0) i) ∧
    IsPerronRoot (killed (2 * N 0) (cycleKernel (fun j => 2 * N j) (fun _ => 0) m))
        (∏ j ∈ range m, (1 - 1 / (2 * (N (j + 1) : ℝ)))) ∧
    (1 - 1 / cycleNe (∏ j ∈ range m, (1 - 1 / (2 * (N (j + 1) : ℝ)))) m) ^ m =
        ∏ j ∈ range m, (1 - 1 / (2 * (N (j + 1) : ℝ))) := by
  have hM : ∀ j, 2 ≤ (fun j => 2 * N j) j := fun j => by have := hN j; simp only; omega
  have h := periodic_eigen (fun j => 2 * N j) (fun _ => 0) m hm hM
    (fun j => ⟨by simp only [hper j], rfl⟩)
  rw [cycleMult_zero, cycleSteps_zero] at h
  have e : ∀ j, (1 - 1 / (((fun j => 2 * N j) (j + 1) : ℕ) : ℝ)) = 1 - 1 / (2 * (N (j + 1) : ℝ)) :=
    fun j => by push_cast; ring
  simp only [e] at h
  exact h

noncomputable def freqStep (M : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (M + 1), binomRow M x j * f ((j : ℝ) / M)

noncomputable def freqIter (M : ℕ → ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | t + 1, f => freqIter M t (freqStep (M (t + 1)) f)

theorem freqStep_lin (N : ℕ) (f g : ℝ → ℝ) (a b c : ℝ) (x : ℝ) :
    freqStep N (fun y => a * f y + b * g y + c) x =
      a * freqStep N f x + b * freqStep N g x + c := by
  unfold freqStep
  have h1 := sum_binomRow N x
  have : ∑ j ∈ range (N + 1), binomRow N x j * (a * f ((j : ℝ) / N) + b * g ((j : ℝ) / N) + c) =
      a * ∑ j ∈ range (N + 1), binomRow N x j * f ((j : ℝ) / N) +
      b * ∑ j ∈ range (N + 1), binomRow N x j * g ((j : ℝ) / N) +
      c * ∑ j ∈ range (N + 1), binomRow N x j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h1]; ring

theorem freqIter_lin (M : ℕ → ℕ) (t : ℕ) : ∀ (f g : ℝ → ℝ) (a b c : ℝ) (x : ℝ),
    freqIter M t (fun y => a * f y + b * g y + c) x =
      a * freqIter M t f x + b * freqIter M t g x + c := by
  induction t with
  | zero => intro f g a b c x; simp [freqIter]
  | succ t ih =>
    intro f g a b c x
    simp only [freqIter]
    have : freqStep (M (t + 1)) (fun y => a * f y + b * g y + c) =
        fun y => a * freqStep (M (t + 1)) f y + b * freqStep (M (t + 1)) g y + c :=
      funext fun y => freqStep_lin _ f g a b c y
    rw [this, ih]

theorem freqStep_id (N : ℕ) (hN : 1 ≤ N) (x : ℝ) : freqStep N (fun y => y) x = x := by
  unfold freqStep
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have : ∑ j ∈ range (N + 1), binomRow N x j * ((j : ℝ) / N) =
      (∑ j ∈ range (N + 1), binomRow N x j * j) / N := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, sum_binomRow_mul]; field_simp

theorem freqStep_het (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    freqStep N (fun y => y * (1 - y)) x = (1 - 1 / (N : ℝ)) * (x * (1 - x)) := by
  unfold freqStep
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ j : ℕ, binomRow N x j * (((j : ℝ) / N) * (1 - (j : ℝ) / N)) =
      (1 / (N : ℝ)) * (binomRow N x j * j) - (1 / (N : ℝ) ^ 2) * (binomRow N x j * (j * j)) := by
    intro j; field_simp
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binomRow_mul, sum_binomRow_mul_mul]
  field_simp
  ring

theorem freqIter_smul (M : ℕ → ℕ) (t : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    freqIter M t (fun y => c * f y) x = c * freqIter M t f x := by
  have := freqIter_lin M t f f c 0 0 x
  simpa using this

theorem wf_frequency_moments (M : ℕ → ℕ) (hM : ∀ j, 1 ≤ M j) (t : ℕ) (x : ℝ) :
    freqIter M t (fun y => y) x = x ∧
    freqIter M t (fun y => y * (1 - y)) x =
      (∏ j ∈ Icc 1 t, (1 - 1 / (M j : ℝ))) * (x * (1 - x)) := by
  constructor
  · induction t with
    | zero => simp [freqIter]
    | succ t ih =>
      simp only [freqIter]
      rw [show freqStep (M (t + 1)) (fun y => y) = fun y => y from
        funext fun y => freqStep_id _ (hM _) y]
      exact ih
  · induction t with
    | zero => simp [freqIter]
    | succ t ih =>
      simp only [freqIter]
      rw [show freqStep (M (t + 1)) (fun y => y * (1 - y)) =
        fun y => (1 - 1 / (M (t + 1) : ℝ)) * (y * (1 - y)) from
        funext fun y => freqStep_het _ (hM _) y, freqIter_smul, ih,
        Finset.prod_Icc_succ_top (by omega)]
      ring

/-- Source: felsenstein_teg2019, sec. VI.7, pp. 268–270, eq. (VI-39)–(VI-44), Table 6.4. -/
theorem effective_size_variance_wf_diploid_varying_n (N : ℕ → ℕ) (t : ℕ) (ht : 0 < t)
    (hN : ∀ j, 1 ≤ N j) (x : ℝ) (hx : 0 < x ∧ x < 1) :
    let L : ℝ := ∏ j ∈ Icc 1 t, (1 - 1 / (2 * (N j : ℝ)))
    freqIter (fun j => 2 * N j) t (fun y => y) x = x ∧
    freqIter (fun j => 2 * N j) t (fun y => (y - x) ^ 2) x = x * (1 - x) * (1 - L) ∧
    varianceEffective x (x * (1 - x) * (1 - L)) = 1 / (2 * (1 - L)) ∧
    (1 - 1 / (2 * (1 / (2 * (1 - L ^ (1 / (t : ℝ))))))) ^ t = L := by
  intro L
  have hM' : ∀ j, 1 ≤ (fun j => 2 * N j) j := fun j => by have := hN j; simp only; omega
  have hm := wf_frequency_moments (fun j => 2 * N j) hM' t x
  have hL : ∏ j ∈ Icc 1 t, (1 - 1 / (((fun j => 2 * N j) j : ℕ) : ℝ)) = L := by
    exact Finset.prod_congr rfl fun j _ => by push_cast; ring
  rw [hL] at hm
  have hLnn : 0 ≤ L := by
    refine Finset.prod_nonneg fun j _ => ?_
    have : (1 : ℝ) ≤ N j := by exact_mod_cast hN j
    have : 1 / (2 * (N j : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hvar : freqIter (fun j => 2 * N j) t (fun y => (y - x) ^ 2) x = x * (1 - x) * (1 - L) := by
    have e : (fun y : ℝ => (y - x) ^ 2) =
        fun y => (-1) * (y * (1 - y)) + (1 - 2 * x) * y + x ^ 2 := by
      funext y; ring
    rw [e, freqIter_lin, hm.1, hm.2]; ring
  refine ⟨hm.1, hvar, ?_, ?_⟩
  · have hx0 : x * (1 - x) ≠ 0 := mul_ne_zero hx.1.ne' (by linarith [hx.2])
    unfold varianceEffective
    by_cases h1 : 1 - L = 0
    · simp [h1]
    · rw [div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hx0 h1))
        (mul_ne_zero two_ne_zero h1)]
      ring
  · have key : 1 / (2 * (1 / (2 * (1 - L ^ (1 / (t : ℝ)))))) = 1 - L ^ (1 / (t : ℝ)) := by
      by_cases hd : 1 - L ^ (1 / (t : ℝ)) = 0
      · rw [hd]; simp
      · field_simp
    rw [key, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hLnn]
    have : (1 / (t : ℝ)) * (t : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_eigenvalue_moran_neutral (N : ℕ) (hN : 2 ≤ N) :
    (∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i) ∧
    IsPerronRoot (killed N (fun i j => moranRow N 1 i j)) (1 - 2 / (N : ℝ) ^ 2) ∧
    1 / (1 - (1 - 2 / (N : ℝ) ^ 2)) = (N : ℝ) ^ 2 / 2 := by
  have h := moran_perron N
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  refine ⟨h.1, h.2, ?_⟩
  have : (1 - (1 - 2 / (N : ℝ) ^ 2)) = 2 / (N : ℝ) ^ 2 := by ring
  rw [this]; field_simp

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_eigenvalue_moran_overlapping_generations (N : ℕ) (hN : 2 ≤ N) :
    (∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i) ∧
    IsPerronRoot (killed N (fun i j => moranRow N 1 i j)) (1 - 2 / (N : ℝ) ^ 2) ∧
    1 / (1 - (1 - 2 / (N : ℝ) ^ 2)) = (N : ℝ) ^ 2 / 2 :=
  effective_size_eigenvalue_moran_neutral N hN
/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_inbreeding_moran_neutral (N : ℕ) :
    (∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i) ∧
    (∀ i ≤ N, moranIter N N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) ^ N * Hfun N i) ∧
    (1 - 1 / (1 - (1 - 2 / (N : ℝ) ^ 2) ^ N)⁻¹) = (1 - 2 / (N : ℝ) ^ 2) ^ N := by
  refine ⟨(moran_perron N).1, fun i hi => ?_, ?_⟩
  · exact iter_eig (moranOp_good N) (Hfun N) _ (moranOp_Hfun N) N i hi
  · simp

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_inbreeding_moran_overlapping_generations (N : ℕ) :
    (∀ i ≤ N, moranOp N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) * Hfun N i) ∧
    (∀ i ≤ N, moranIter N N (Hfun N) i = (1 - 2 / (N : ℝ) ^ 2) ^ N * Hfun N i) ∧
    (1 - 1 / (1 - (1 - 2 / (N : ℝ) ^ 2) ^ N)⁻¹) = (1 - 2 / (N : ℝ) ^ 2) ^ N :=
  effective_size_inbreeding_moran_neutral N
/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_variance_moran_neutral (N : ℕ) (hN : 2 ≤ N) (i : ℕ) (hi : 0 < i ∧ i < N) :
    moranOp N (freq N) i = freq N i ∧
    moranOp N (fun y => (freq N y - freq N i) ^ 2) i = 2 * freq N i * (1 - freq N i) / (N : ℝ) ^ 2 ∧
    haploidVarianceEffective (freq N i) (2 * freq N i * (1 - freq N i) / (N : ℝ) ^ 2) =
      (N : ℝ) ^ 2 / 2 ∧
    moranIter N N (fun y => (freq N y - freq N i) ^ 2) i =
      freq N i * (1 - freq N i) * (1 - (1 - 2 / (N : ℝ) ^ 2) ^ N) := by
  have hi' : i ≤ N := hi.2.le
  have h1 := moran_iter_var N 1 i hi'
  simp only [moranIter, Function.iterate_one] at h1
  have hv : moranOp N (fun y => (freq N y - freq N i) ^ 2) i =
      2 * freq N i * (1 - freq N i) / (N : ℝ) ^ 2 := by rw [h1]; ring
  refine ⟨moranOp_freq N i hi', hv, ?_, moran_iter_var N N i hi'⟩
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hx0 : 0 < freq N i := by
    unfold freq; have : (0 : ℝ) < i := by exact_mod_cast hi.1
    positivity
  have hx1 : 0 < 1 - freq N i := by
    unfold freq
    have : (i : ℝ) < N := by exact_mod_cast hi.2
    have : (i : ℝ) / N < 1 := by rw [div_lt_one (by positivity)]; exact this
    linarith
  unfold haploidVarianceEffective
  field_simp

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem effective_size_variance_moran_overlapping_generations (N : ℕ) (hN : 2 ≤ N) (i : ℕ)
    (hi : 0 < i ∧ i < N) :
    moranOp N (freq N) i = freq N i ∧
    moranOp N (fun y => (freq N y - freq N i) ^ 2) i = 2 * freq N i * (1 - freq N i) / (N : ℝ) ^ 2 ∧
    haploidVarianceEffective (freq N i) (2 * freq N i * (1 - freq N i) / (N : ℝ) ^ 2) =
      (N : ℝ) ^ 2 / 2 ∧
    moranIter N N (fun y => (freq N y - freq N i) ^ 2) i =
      freq N i * (1 - freq N i) * (1 - (1 - 2 / (N : ℝ) ^ 2) ^ N) :=
  effective_size_variance_moran_neutral N hN i hi
noncomputable def prOp (M B : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun i =>
  ∑ a ∈ range (M - B + 1),
    ((i.choose a : ℝ) * ((M - i).choose (M - B - a) : ℝ) / (M.choose (M - B) : ℝ)) *
      ∑ b ∈ range (B + 1), binomRow B ((i : ℝ) / M) b * f (a + b)

noncomputable def prC (M B : ℕ) : ℝ := (B : ℝ) * (2 * M - B - 1) / ((M : ℝ) ^ 2 * (M - 1))

theorem vand (m k n : ℕ) :
    ∑ a ∈ range (n + 1), m.choose a * k.choose (n - a) = (m + k).choose n := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.choose a * k.choose b) n).symm

theorem vand1 (i' k n' : ℕ) :
    ∑ a ∈ range (n' + 1 + 1), a * (((i' + 1).choose a) * k.choose (n' + 1 - a)) =
      (i' + 1) * (i' + k).choose n' := by
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  have : ∀ a ∈ range (n' + 1), (a + 1) * (((i' + 1).choose (a + 1)) * k.choose (n' + 1 - (a + 1))) =
      (i' + 1) * (i'.choose a * k.choose (n' - a)) := by
    intro a ha
    have h := Nat.add_one_mul_choose_eq i' a
    rw [show n' + 1 - (a + 1) = n' - a by omega]
    calc (a + 1) * ((i' + 1).choose (a + 1) * k.choose (n' - a))
        = ((i' + 1).choose (a + 1) * (a + 1)) * k.choose (n' - a) := by ring
      _ = ((i' + 1) * i'.choose a) * k.choose (n' - a) := by rw [h]
      _ = _ := by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, vand]

theorem vand2 (i' k n' : ℕ) :
    ∑ a ∈ range (n' + 2 + 1), a * (a - 1) * (((i' + 2).choose a) * k.choose (n' + 2 - a)) =
      (i' + 2) * (i' + 1) * (i' + k).choose n' := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_mul, add_zero, Nat.zero_sub, mul_zero]
  have : ∀ a ∈ range (n' + 1), (a + 1 + 1) * (a + 1 + 1 - 1) *
      (((i' + 2).choose (a + 1 + 1)) * k.choose (n' + 2 - (a + 1 + 1))) =
      (i' + 2) * (i' + 1) * (i'.choose a * k.choose (n' - a)) := by
    intro a ha
    have h1 := Nat.add_one_mul_choose_eq (i' + 1) (a + 1)
    have h2 := Nat.add_one_mul_choose_eq i' a
    rw [show n' + 2 - (a + 1 + 1) = n' - a by omega, show a + 1 + 1 - 1 = a + 1 by omega]
    calc (a + 1 + 1) * (a + 1) * ((i' + 2).choose (a + 1 + 1) * k.choose (n' - a))
        = ((i' + 1 + 1).choose (a + 1 + 1) * (a + 1 + 1)) * (a + 1) * k.choose (n' - a) := by ring
      _ = ((i' + 1 + 1) * (i' + 1).choose (a + 1)) * (a + 1) * k.choose (n' - a) := by rw [← h1]
      _ = (i' + 2) * ((i' + 1).choose (a + 1) * (a + 1)) * k.choose (n' - a) := by ring
      _ = (i' + 2) * ((i' + 1) * i'.choose a) * k.choose (n' - a) := by rw [← h2]
      _ = _ := by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, vand]
  simp

noncomputable def hyp (i k n a : ℕ) : ℝ :=
  (i.choose a : ℝ) * (k.choose (n - a) : ℝ) / ((i + k).choose n : ℝ)

theorem hyp_sum (i k n : ℕ) (hn : n ≤ i + k) : ∑ a ∈ range (n + 1), hyp i k n a = 1 := by
  have hc : ((i + k).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  unfold hyp
  rw [← Finset.sum_div]
  have := vand i k n
  have h : ∑ a ∈ range (n + 1), (i.choose a : ℝ) * (k.choose (n - a) : ℝ) =
      ((i + k).choose n : ℝ) := by
    exact_mod_cast this
  rw [h, div_self hc]

theorem hyp_mean (i k n : ℕ) (hn : n ≤ i + k) :
    ∑ a ∈ range (n + 1), hyp i k n a * a = (n : ℝ) * i / ((i + k : ℕ) : ℝ) := by
  have hc : ((i + k).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · simp [hyp, Nat.choose_eq_zero_of_lt ha]
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [hyp]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have e1 : ∑ a ∈ range (n' + 1 + 1), hyp (i' + 1) k (n' + 1) a * a =
      (∑ a ∈ range (n' + 1 + 1),
          (a : ℝ) * (((i' + 1).choose a : ℝ) * (k.choose (n' + 1 - a) : ℝ))) /
        (((i' + 1 + k).choose (n' + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by unfold hyp; ring
  have e2 : (∑ a ∈ range (n' + 1 + 1),
      (a : ℝ) * (((i' + 1).choose a : ℝ) * (k.choose (n' + 1 - a) : ℝ))) =
      (((i' + 1) * (i' + k).choose n' : ℕ) : ℝ) := by
    exact_mod_cast vand1 i' k n'
  rw [e1, e2]
  have h := Nat.add_one_mul_choose_eq (i' + k) n'
  have h' : ((i' + k + 1 : ℕ) : ℝ) * ((i' + k).choose n' : ℝ) =
      (((i' + k + 1).choose (n' + 1) : ℕ) : ℝ) * ((n' : ℝ) + 1) := by exact_mod_cast h
  have e3 : i' + 1 + k = i' + k + 1 := by omega
  rw [e3] at hc ⊢
  push_cast at h' ⊢
  rw [div_eq_div_iff (by simpa using hc) (by positivity)]
  linear_combination ((i' : ℝ) + 1) * h'

theorem hyp_fact2 (i k n : ℕ) (hn : n ≤ i + k) :
    ∑ a ∈ range (n + 1), hyp i k n a * ((a : ℝ) * ((a : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((i : ℝ) * ((i : ℝ) - 1)) /
        (((i + k : ℕ) : ℝ) * (((i + k : ℕ) : ℝ) - 1)) := by
  have hc : ((i + k).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  by_cases hsmall : i ≤ 1 ∨ n ≤ 1
  · have hz : ∀ a ∈ range (n + 1), hyp i k n a * ((a : ℝ) * ((a : ℝ) - 1)) = 0 := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      by_cases ha1 : a ≤ 1
      · interval_cases a <;> simp
      · rcases hsmall with h | h
        · have : i < a := by omega
          simp [hyp, Nat.choose_eq_zero_of_lt this]
        · omega
    rw [Finset.sum_eq_zero hz]
    rcases hsmall with h | h
    · interval_cases i <;> simp
    · interval_cases n <;> simp
  push Not at hsmall
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have e1 : ∑ a ∈ range (n' + 2 + 1), hyp (i' + 2) k (n' + 2) a * ((a : ℝ) * ((a : ℝ) - 1)) =
      (∑ a ∈ range (n' + 2 + 1), ((a * (a - 1) : ℕ) : ℝ) *
        (((i' + 2).choose a : ℝ) * (k.choose (n' + 2 - a) : ℝ))) /
        (((i' + 2 + k).choose (n' + 2) : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold hyp
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (∑ a ∈ range (n' + 2 + 1), ((a * (a - 1) : ℕ) : ℝ) *
        (((i' + 2).choose a : ℝ) * (k.choose (n' + 2 - a) : ℝ))) =
      (((i' + 2) * (i' + 1) * (i' + k).choose n' : ℕ) : ℝ) := by
    have := vand2 i' k n'
    have h2 : ∑ a ∈ range (n' + 2 + 1), ((a * (a - 1) : ℕ) : ℝ) *
        (((i' + 2).choose a : ℝ) * (k.choose (n' + 2 - a) : ℝ)) =
        ((∑ a ∈ range (n' + 2 + 1),
          a * (a - 1) * (((i' + 2).choose a) * k.choose (n' + 2 - a)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [h2, this]
  rw [e1, e2]
  have h1 := Nat.add_one_mul_choose_eq (i' + k) n'
  have h1' : ((i' + k + 1 : ℕ) : ℝ) * ((i' + k).choose n' : ℝ) =
      (((i' + k + 1).choose (n' + 1) : ℕ) : ℝ) * ((n' : ℝ) + 1) := by exact_mod_cast h1
  have h2 := Nat.add_one_mul_choose_eq (i' + k + 1) (n' + 1)
  have h2' : ((i' + k + 1 + 1 : ℕ) : ℝ) * ((i' + k + 1).choose (n' + 1) : ℝ) =
      (((i' + k + 1 + 1).choose (n' + 1 + 1) : ℕ) : ℝ) * ((n' : ℝ) + 1 + 1) := by exact_mod_cast h2
  have e3 : i' + 2 + k = i' + k + 1 + 1 := by omega
  rw [e3] at hc ⊢
  push_cast at h1' h2' hc ⊢
  have hd : ((i' : ℝ) + k + 1 + 1) * ((i' : ℝ) + k + 1 + 1 - 1) ≠ 0 := by
    have : (i' : ℝ) + k + 1 + 1 - 1 = i' + k + 1 := by ring
    rw [this]; positivity
  rw [div_eq_div_iff (by simpa using hc) hd]
  linear_combination (((i' : ℝ) + 2) * ((i' : ℝ) + 1) * ((n' : ℝ) + 1)) * h2' +
    (((i' : ℝ) + 2) * ((i' : ℝ) + 1) * ((i' : ℝ) + k + 2)) * h1'

theorem binom_fact2 (B : ℕ) (p : ℝ) :
    ∑ b ∈ range (B + 1), binomRow B p b * ((b : ℝ) * ((b : ℝ) - 1)) =
      (B : ℝ) * ((B : ℝ) - 1) * p ^ 2 := by
  have e : ∀ b : ℕ, binomRow B p b * ((b : ℝ) * ((b : ℝ) - 1)) =
      binomRow B p b * ((b : ℝ) * b) - binomRow B p b * b := fun b => by ring
  simp only [e, Finset.sum_sub_distrib, sum_binomRow_mul_mul, sum_binomRow_mul]
  ring

theorem two_stage_quadratic (n B : ℕ) {E1 E2 : ℝ} (w : ℕ → ℝ) (p α β γ : ℝ)
    (hw0 : ∑ a ∈ range (n + 1), w a = 1)
    (hw1 : ∑ a ∈ range (n + 1), w a * a = E1)
    (hw2 : ∑ a ∈ range (n + 1), w a * ((a : ℝ) * ((a : ℝ) - 1)) = E2) :
    ∑ a ∈ range (n + 1), w a * ∑ b ∈ range (B + 1), binomRow B p b *
        (α + β * ((a + b : ℕ) : ℝ) + γ * (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1))) =
      α + β * (E1 + B * p) + γ * (E2 + B * (B - 1) * p ^ 2 + 2 * E1 * (B * p)) := by
  have hb0 := sum_binomRow B p
  have hb1 := sum_binomRow_mul B p
  have hb2 := binom_fact2 B p
  have inner : ∀ a : ℕ, ∑ b ∈ range (B + 1), binomRow B p b *
        (α + β * ((a + b : ℕ) : ℝ) + γ * (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1))) =
      (α + β * a + γ * ((a : ℝ) * ((a : ℝ) - 1))) + (β + 2 * γ * a) * (B * p) +
        γ * ((B : ℝ) * ((B : ℝ) - 1) * p ^ 2) := by
    intro a
    have : ∀ b ∈ range (B + 1), binomRow B p b *
        (α + β * ((a + b : ℕ) : ℝ) + γ * (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1))) =
        (α + β * a + γ * ((a : ℝ) * ((a : ℝ) - 1))) * binomRow B p b +
        (β + 2 * γ * a) * (binomRow B p b * b) +
        γ * (binomRow B p b * ((b : ℝ) * ((b : ℝ) - 1))) := by
      intro b _; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hb0, hb1, hb2]
    ring
  simp only [inner]
  have : ∀ a ∈ range (n + 1), w a *
      ((α + β * a + γ * ((a : ℝ) * ((a : ℝ) - 1))) + (β + 2 * γ * a) * (B * p) +
        γ * ((B : ℝ) * ((B : ℝ) - 1) * p ^ 2)) =
      (α + β * (B * p) + γ * (B * (B - 1) * p ^ 2)) * w a +
      (β + 2 * γ * (B * p)) * (w a * a) + γ * (w a * ((a : ℝ) * ((a : ℝ) - 1))) := by
    intro a _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw0, hw1, hw2]
  ring

theorem prOp_quadratic (M B : ℕ) (hB : B ≤ M) (i : ℕ) (hi : i ≤ M) (α β γ : ℝ) :
    prOp M B (fun y => α + β * (y : ℝ) + γ * ((y : ℝ) * ((y : ℝ) - 1))) i =
      α + β * ((((M - B : ℕ) : ℝ) * i / M) + B * ((i : ℝ) / M)) +
        γ * ((((M - B : ℕ) : ℝ) * (((M - B : ℕ) : ℝ) - 1) * ((i : ℝ) * ((i : ℝ) - 1)) /
              ((M : ℝ) * ((M : ℝ) - 1))) + B * (B - 1) * ((i : ℝ) / M) ^ 2 +
          2 * (((M - B : ℕ) : ℝ) * i / M) * (B * ((i : ℝ) / M))) := by
  have hn : M - B ≤ i + (M - i) := by omega
  have hsum : i + (M - i) = M := by omega
  have h0 := hyp_sum i (M - i) (M - B) hn
  have h1 := hyp_mean i (M - i) (M - B) hn
  have h2 := hyp_fact2 i (M - i) (M - B) hn
  rw [hsum] at h1 h2
  have key := two_stage_quadratic (M - B) B (fun a => hyp i (M - i) (M - B) a) ((i : ℝ) / M)
    α β γ h0 h1 h2
  unfold prOp
  have : ∀ a, ((i.choose a : ℝ) * ((M - i).choose (M - B - a) : ℝ) / (M.choose (M - B) : ℝ)) =
      hyp i (M - i) (M - B) a := by
    intro a; unfold hyp; rw [hsum]
  simp only [this]
  exact key

theorem pr_moments (M B : ℕ) (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) (i : ℕ) (hi : i ≤ M) :
    prOp M B (Hfun M) i = (1 - prC M B) * Hfun M i ∧
    prOp M B (freq M) i = freq M i ∧
    prOp M B (fun y => (freq M y - freq M i) ^ 2) i = freq M i * (1 - freq M i) * prC M B := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hc : ((M - B : ℕ) : ℝ) = (M : ℝ) - B := Nat.cast_sub hB.2
  refine ⟨?_, ?_, ?_⟩
  · have e : Hfun M = fun y : ℕ => 0 + (1 / (M : ℝ) - 1 / (M : ℝ) ^ 2) * (y : ℝ) +
        (-1 / (M : ℝ) ^ 2) * ((y : ℝ) * ((y : ℝ) - 1)) := by
      funext y; unfold Hfun; field_simp; ring
    conv_lhs => rw [e]
    rw [prOp_quadratic M B hB.2 i hi, hc]
    unfold prC Hfun
    field_simp
    ring
  · have e : freq M = fun y : ℕ => 0 + (1 / (M : ℝ)) * (y : ℝ) + 0 * ((y : ℝ) * ((y : ℝ) - 1)) := by
      funext y; unfold freq; ring
    conv_lhs => rw [e]
    rw [prOp_quadratic M B hB.2 i hi, hc]
    unfold freq
    field_simp
    ring
  · have e : (fun y : ℕ => (freq M y - freq M i) ^ 2) = fun y : ℕ =>
        (freq M i) ^ 2 + (1 / (M : ℝ) ^ 2 - 2 * freq M i / M) * (y : ℝ) +
          (1 / (M : ℝ) ^ 2) * ((y : ℝ) * ((y : ℝ) - 1)) := by
      funext y; unfold freq; field_simp; ring
    conv_lhs => rw [e]
    rw [prOp_quadratic M B hB.2 i hi, hc]
    unfold prC freq
    field_simp
    ring

theorem prOp_expand (M B : ℕ) (hB : B ≤ M) (f : ℕ → ℝ) (i : ℕ) :
    prOp M B f i = ∑ j ∈ range (M + 1), prOp M B (fun y => if y = j then 1 else 0) i * f j := by
  unfold prOp
  have hf : ∀ a ∈ range (M - B + 1), ∀ b ∈ range (B + 1),
      f (a + b) = ∑ j ∈ range (M + 1), (if a + b = j then (1 : ℝ) else 0) * f j := by
    intro a ha b hb
    have : a + b ∈ range (M + 1) := by
      simp only [Finset.mem_range] at ha hb ⊢; omega
    simp [Finset.sum_ite_eq, this]
  have e1 : ∀ a ∈ range (M - B + 1),
      ∑ b ∈ range (B + 1), binomRow B ((i : ℝ) / M) b * f (a + b) =
      ∑ j ∈ range (M + 1), (∑ b ∈ range (B + 1), binomRow B ((i : ℝ) / M) b *
          (if a + b = j then (1 : ℝ) else 0)) * f j := by
    intro a ha
    rw [Finset.sum_congr rfl (fun b hb => by rw [hf a ha b hb])]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl (fun a ha => by rw [e1 a ha])]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun b _ => by ring

theorem prOp_nonneg (M B : ℕ) (hM : 0 < M) (f : ℕ → ℝ) (hf : ∀ y, 0 ≤ f y) (i : ℕ) (hi : i ≤ M) :
    0 ≤ prOp M B f i := by
  unfold prOp
  refine Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => ?_)
  exact mul_nonneg (binomRow_nonneg (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)) b) (hf _)

theorem partial_replacement_perron (M B : ℕ) (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    IsPerronRoot (killed M (fun i j => prOp M B (fun y => if y = j then 1 else 0) i))
      (1 - prC M B) := by
  have hM0 : 0 < M := by omega
  refine perron_interior M _ _ (fun i hi j hj => ?_) (fun i hi => ?_)
  · exact prOp_nonneg M B hM0 _ (fun y => by split_ifs <;> norm_num) i hi
  · rw [← (pr_moments M B hM hB i hi).1, prOp_expand M B hB.2 (Hfun M) i]

theorem pr_Ne (M B : ℕ) (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    1 / prC M B = (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.1
  have hBM : (B : ℝ) ≤ M := by exact_mod_cast hB.2
  have h1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * M - B - 1 := by linarith
  unfold prC
  rw [one_div_div]

theorem pr_one_sub (M B : ℕ) : 1 - (1 - prC M B) = prC M B := by ring

theorem pr_var_eff (M B : ℕ) (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) (i : ℕ) (hi : 0 < i ∧ i < M) :
    haploidVarianceEffective (freq M i) (freq M i * (1 - freq M i) * prC M B) =
      (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) := by
  have hx0 : 0 < freq M i := by
    unfold freq; have : (0 : ℝ) < i := by exact_mod_cast hi.1
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  have hx1 : 0 < 1 - freq M i := by
    unfold freq
    have : (i : ℝ) < M := by exact_mod_cast hi.2
    have : (i : ℝ) / M < 1 := by rw [div_lt_one (by positivity)]; exact this
    linarith
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.1
  have hBM : (B : ℝ) ≤ M := by exact_mod_cast hB.2
  have h1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * M - B - 1 := by linarith
  have hc : 0 < prC M B := by unfold prC; positivity
  rw [← pr_Ne M B hM hB]
  unfold haploidVarianceEffective
  field_simp

/--
Source: etheridge2009_orsay, Definition 1.8, pp. 7–8; felsenstein_teg2019, sec. VI.8, p. 273, eq.
(VI-55). -/
theorem effective_size_eigenvalue_wf_haploid_overlapping_generations (M B : ℕ) (hM : 2 ≤ M)
    (hB : 1 ≤ B ∧ B ≤ M) :
    (∀ i ≤ M, prOp M B (Hfun M) i = (1 - prC M B) * Hfun M i) ∧
    IsPerronRoot (killed M (fun i j => prOp M B (fun y => if y = j then 1 else 0) i))
      (1 - prC M B) ∧
    1 / (1 - (1 - prC M B)) = (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) := by
  refine ⟨fun i hi => (pr_moments M B hM hB i hi).1, partial_replacement_perron M B hM hB, ?_⟩
  rw [pr_one_sub]; exact pr_Ne M B hM hB

/--
Source: etheridge2009_orsay, Definition 1.8, pp. 7–8; felsenstein_teg2019, sec. VI.8, p. 273, eq.
(VI-55). -/
theorem effective_size_eigenvalue_cannings_overlapping_generations (M B : ℕ) (hM : 2 ≤ M)
    (hB : 1 ≤ B ∧ B ≤ M) :
    (∀ i ≤ M, prOp M B (Hfun M) i = (1 - prC M B) * Hfun M i) ∧
    IsPerronRoot (killed M (fun i j => prOp M B (fun y => if y = j then 1 else 0) i))
      (1 - prC M B) ∧
    1 / (1 - (1 - prC M B)) = (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) :=
  effective_size_eigenvalue_wf_haploid_overlapping_generations M B hM hB
/--
Source: etheridge2009_orsay, Definition 1.8, pp. 7–8; felsenstein_teg2019, sec. VI.8, p. 273, eq.
(VI-55). -/
theorem effective_size_variance_wf_haploid_overlapping_generations (M B : ℕ) (hM : 2 ≤ M)
    (hB : 1 ≤ B ∧ B ≤ M) (i : ℕ) (hi : 0 < i ∧ i < M) :
    prOp M B (freq M) i = freq M i ∧
    prOp M B (fun y => (freq M y - freq M i) ^ 2) i = freq M i * (1 - freq M i) * prC M B ∧
    haploidVarianceEffective (freq M i) (freq M i * (1 - freq M i) * prC M B) =
      (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) := by
  have hi' : i ≤ M := hi.2.le
  have h := pr_moments M B hM hB i hi'
  exact ⟨h.2.1, h.2.2, pr_var_eff M B hM hB i hi⟩

/--
Source: etheridge2009_orsay, Definition 1.8, pp. 7–8; felsenstein_teg2019, sec. VI.8, p. 273, eq.
(VI-55). -/
theorem effective_size_variance_cannings_overlapping_generations (M B : ℕ) (hM : 2 ≤ M)
    (hB : 1 ≤ B ∧ B ≤ M) (i : ℕ) (hi : 0 < i ∧ i < M) :
    prOp M B (freq M) i = freq M i ∧
    prOp M B (fun y => (freq M y - freq M i) ^ 2) i = freq M i * (1 - freq M i) * prC M B ∧
    haploidVarianceEffective (freq M i) (freq M i * (1 - freq M i) * prC M B) =
      (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) :=
  effective_size_variance_wf_haploid_overlapping_generations M B hM hB i hi
end Rhone.MarkovChain.EffectiveSpectrum
