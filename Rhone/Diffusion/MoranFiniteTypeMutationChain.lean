/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran
public import Rhone.Diffusion.TwoLocusMaximumPrinciple

/-!
# Finite-type neutral Moran particle chain with newborn mutation matrix B

Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset MarkovChain

section Simplex

variable {G : Type*} [Fintype G]

/-- Probability simplex on a finite type space `G`. -/
def typeSimplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {x | (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}

theorem isCompact_typeSimplex : IsCompact (typeSimplex G) := by
  have hsub : typeSimplex G ⊆ Set.pi Set.univ fun _ : G => Set.Icc (0 : ℝ) 1 := by
    intro x hx g _
    exact ⟨hx.1 g,
      (Finset.single_le_sum (f := fun j => x j) (fun j _ => hx.1 j) (mem_univ g)).trans_eq hx.2⟩
  have hcl : IsClosed (typeSimplex G) := by
    have h1 : IsClosed {x : G → ℝ | ∀ g, 0 ≤ x g} := by
      have : {x : G → ℝ | ∀ g, 0 ≤ x g} = ⋂ g : G, {x | 0 ≤ x g} := by ext; simp
      rw [this]
      exact isClosed_iInter fun g => isClosed_le continuous_const (continuous_apply g)
    have h2 : IsClosed {x : G → ℝ | ∑ g, x g = 1} :=
      isClosed_eq (continuous_finsetSum _ fun g _ => continuous_apply g) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ : G => isCompact_Icc).of_isClosed_subset hcl hsub

theorem convex_typeSimplex : Convex ℝ (typeSimplex G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun g => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 g)) (mul_nonneg hb (hy.1 g)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- Population size offset ensuring newborn mutation probabilities `δ_{ac} + 2 B_{ac} / M`
    are nonnegative for every `M ≥ typeMutOffset B`. -/
noncomputable def typeMutOffset (B : Matrix G G ℝ) : ℕ :=
  ⌈2 * ∑ a : G, |B a a|⌉₊ + 1

theorem typeMutOffset_pos (B : Matrix G G ℝ) (n : ℕ) : 0 < n + typeMutOffset B := by
  unfold typeMutOffset; omega

/-- Linear mutation drift polynomial `b_g(x) = ∑_a B_{a,g} x_a` for the `(Kingman, B)`
    Fleming–Viot diffusion on the simplex `typeSimplex G`. -/
noncomputable def mutDriftPoly (B : Matrix G G ℝ) (g : G) : MvPolynomial G ℝ :=
  ∑ a : G, C (B a g) * X a

end Simplex

section EmpFreq

variable {G : Type*} [DecidableEq G]

/-- Empirical type frequency of a finite Moran particle configuration `v : Fin M → G`. -/
noncomputable def typeFreq (M : ℕ) (v : Fin M → G) (g : G) : ℝ :=
  ((univ.filter fun i : Fin M => v i = g).card : ℝ) / (M : ℝ)

theorem typeFreq_update {M : ℕ} (hM : 0 < M) (v : Fin M → G) (d : Fin M) (c : G) :
    typeFreq M (Function.update v d c) =
      typeFreq M v + (1 / (M : ℝ)) • (Pi.single c 1 - Pi.single (v d) 1) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := hMp.ne'
  funext g
  simp only [typeFreq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  have hcard : ((univ.filter fun i : Fin M => Function.update v d c i = g).card : ℝ) =
      ((univ.filter fun i : Fin M => v i = g).card : ℝ) +
      (if g = c then 1 else 0) - (if g = v d then 1 else 0) := by
    have hsplit : ∀ f : Fin M → G,
        ((univ.filter fun i : Fin M => f i = g).card : ℝ) =
          ∑ i : Fin M, if f i = g then (1 : ℝ) else 0 := fun f => by
      rw [Finset.sum_boole]
    rw [hsplit, hsplit, ← Finset.add_sum_erase _ _ (mem_univ d),
      ← Finset.add_sum_erase _ _ (mem_univ d)]
    have hrest : ∑ i ∈ univ.erase d, (if Function.update v d c i = g then (1 : ℝ) else 0) =
        ∑ i ∈ univ.erase d, (if v i = g then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, Function.update_self]
    simp only [eq_comm (a := c) (b := g), eq_comm (a := v d) (b := g)]
    by_cases h1 : g = c <;> by_cases h2 : g = v d <;> simp [h1, h2] <;> ring
  rw [hcard]
  field_simp; ring

end EmpFreq

section Model

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem typeFreq_mem_typeSimplex {M : ℕ} (hM : 0 < M) (v : Fin M → G) :
    typeFreq M v ∈ typeSimplex G := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun g => div_nonneg (Nat.cast_nonneg _) hMp.le, ?_⟩
  unfold typeFreq
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hcard : ∑ g : G, (univ.filter fun i : Fin M => v i = g).card = M := by
    rw [← Finset.card_biUnion]
    · have huniv : (univ : Finset G).biUnion (fun g => univ.filter fun i : Fin M => v i = g) =
          univ := by
        ext i; simp
      rw [huniv, card_univ, Fintype.card_fin]
    · intro g1 _ g2 _ hne
      exact Finset.disjoint_filter.2 fun i _ h1 h2 => hne (h1.symm.trans h2)
  rw [hcard, div_self hMp.ne']

/-- Newborn mutation probability `δ_{ac} + (2 / M) B_{ac}`. -/
noncomputable def typeMutProb (B : Matrix G G ℝ) (M : ℕ) (a c : G) : ℝ :=
  (if c = a then 1 else 0) + (2 / (M : ℝ)) * B a c

theorem typeMutProb_nonneg (B : Matrix G G ℝ) (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b)
    (n : ℕ) (a c : G) :
    0 ≤ typeMutProb B (n + typeMutOffset B) a c := by
  let M := n + typeMutOffset B
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (typeMutOffset_pos B n)
  unfold typeMutProb
  by_cases hca : c = a
  · subst hca
    simp only [↓reduceIte]
    have hbound : 2 * |B c c| ≤ (M : ℝ) := by
      have h1 : |B c c| ≤ ∑ x : G, |B x x| :=
        Finset.single_le_sum (f := fun x : G => |B x x|) (fun x _ => abs_nonneg _) (mem_univ c)
      have h2 : 2 * ∑ x : G, |B x x| ≤ (⌈2 * ∑ x : G, |B x x|⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈2 * ∑ x : G, |B x x|⌉₊ : ℝ) ≤ (M : ℝ) := by
        dsimp [M, typeMutOffset]; exact_mod_cast (by omega : ⌈2 * ∑ x : G, |B x x|⌉₊ ≤ _)
      linarith
    have hneg : -(M : ℝ) ≤ 2 * B c c := by linarith [neg_abs_le (B c c)]
    have hdiv : -1 ≤ (2 / (M : ℝ)) * B c c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hMp]; linarith
    linarith
  · simp only [hca, ↓reduceIte, zero_add]
    exact mul_nonneg (by positivity) (hB_off a c (Ne.symm hca))

theorem typeMutProb_sum (B : Matrix G G ℝ) (hB_row : ∀ a, ∑ b, B a b = 0)
    (M : ℕ) (a : G) : ∑ c : G, typeMutProb B M a c = 1 := by
  simp only [typeMutProb, Finset.sum_add_distrib, ← Finset.mul_sum, hB_row a, mul_zero,
    add_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- Finite-type Moran particle chain with newborn mutation matrix `B` at size
    `M = n + typeMutOffset B`.
    Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
noncomputable def moranTypeMutChain (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0) (n : ℕ) :
    FinChain (Fin (n + typeMutOffset B) → G) where
  P v w :=
    let M := n + typeMutOffset B
    ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
      if Function.update v d c = w then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c else 0
  nonneg v w := by
    refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · exact mul_nonneg (by positivity) (typeMutProb_nonneg B hB_off n (v p) c)
    · exact le_rfl
  row_sum v := by
    let M := n + typeMutOffset B
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (typeMutOffset_pos B n)
    have hM0 : (M : ℝ) ≠ 0 := hMp.ne'
    calc ∑ w : Fin M → G, ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
          (if Function.update v d c = w then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c else 0)
        = ∑ d : Fin M, ∑ p : Fin M, ∑ c : G, ∑ w : Fin M → G,
          (if Function.update v d c = w
            then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ d : Fin M, ∑ p : Fin M, ∑ c : G, (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun c _ => ?_
            simp [Finset.sum_ite_eq]
      _ = ∑ _d : Fin M, ∑ _p : Fin M, (1 / (M : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.mul_sum, typeMutProb_sum B hB_row M (v p), mul_one]
      _ = 1 := by
            simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp

theorem moranTypeMutChain_expect (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0) (n : ℕ)
    (F : (Fin (n + typeMutOffset B) → G) → ℝ) (v : Fin (n + typeMutOffset B) → G) :
    (moranTypeMutChain B hB_off hB_row n).expect F v =
      ∑ d : Fin (n + typeMutOffset B), ∑ p : Fin (n + typeMutOffset B), ∑ c : G,
        (1 / ((n + typeMutOffset B : ℕ) : ℝ) ^ 2) *
          typeMutProb B (n + typeMutOffset B) (v p) c * F (Function.update v d c) := by
  let M := n + typeMutOffset B
  rw [FinChain.expect_apply]
  change ∑ w : Fin M → G, (∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
    (if Function.update v d c = w
      then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c else 0)) * F w = _
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  calc ∑ w : Fin M → G, ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (if Function.update v d c = w
          then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * F w else 0)
      = ∑ d : Fin M, ∑ p : Fin M, ∑ c : G, ∑ w : Fin M → G,
        (if Function.update v d c = w
          then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * F w else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun c _ => ?_
          simp [Finset.sum_ite_eq, M]

theorem moranTypeMutChain_step_le (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0) (n : ℕ)
    {v w : Fin (n + typeMutOffset B) → G}
    (h : (moranTypeMutChain B hB_off hB_row n).P v w ≠ 0) (g : G) :
    |typeFreq (n + typeMutOffset B) w g - typeFreq (n + typeMutOffset B) v g| ≤
      1 / ((n + typeMutOffset B : ℕ) : ℝ) := by
  let M := n + typeMutOffset B
  have hM : 0 < M := typeMutOffset_pos B n
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hex : ∃ d : Fin M, ∃ c : G, Function.update v d c = w := by
    by_contra hall
    push Not at hall
    apply h
    change ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
      (if Function.update v d c = w then (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c else 0) = 0
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun c _ => ?_
    simp [hall d c]
  obtain ⟨d, c, rfl⟩ := hex
  change |typeFreq M (Function.update v d c) g - typeFreq M v g| ≤ 1 / (M : ℝ)
  rw [typeFreq_update hM v d c]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
    add_sub_cancel_left]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ))]
  have h1 : |(if g = c then (1 : ℝ) else 0) - (if g = v d then 1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  exact (mul_le_of_le_one_right (by positivity) h1)

/-- Generator of the finite-type `(Kingman, B)`-Fleming–Viot diffusion:
    `(1 / 2) ∑_{g,h} x_g (δ_{gh} - x_h) ∂_g ∂_h f + ∑_g (x B)_g ∂_g f`.
    Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
noncomputable def kingmanFVOp (B : Matrix G G ℝ) (f : MvPolynomial G ℝ) : MvPolynomial G ℝ :=
  C (1 / 2 : ℝ) * simplexDiffusionOp (fun g => C (2 : ℝ) * mutDriftPoly B g) f

theorem eval_kingmanFVOp (B : Matrix G G ℝ) (f : MvPolynomial G ℝ) (x : G → ℝ) :
    eval x (kingmanFVOp B f) =
      (1 / 2 : ℝ) * (∑ g : G, ∑ h : G, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h f))) +
      ∑ g : G, (∑ a : G, x a * B a g) * eval x (pderiv g f) := by
  simp only [kingmanFVOp, simplexDiffusionOp, mutDriftPoly, map_mul, map_add, map_sum, map_sub,
    eval_C, eval_X]
  have hdrift : (1 / 2 : ℝ) * ∑ g : G, (2 * ∑ a : G, B a g * x a) * eval x (pderiv g f) =
      ∑ g : G, (∑ a : G, x a * B a g) * eval x (pderiv g f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcomm : ∑ a : G, B a g * x a = ∑ a : G, x a * B a g :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hcomm]; ring
  rw [mul_add, hdrift]

private theorem moranTypeMut_eval_dirDeriv_sub (x : G → ℝ) (p : MvPolynomial G ℝ) (g h : G) :
    eval x (dirDeriv (Pi.single h 1 - Pi.single g 1) p) =
      eval x (pderiv h p) - eval x (pderiv g p) := by
  simp [dirDeriv, sub_mul, Pi.single_apply, Finset.sum_sub_distrib]

private theorem moranTypeMut_eval_pderiv_dirDeriv_sub (x : G → ℝ) (p : MvPolynomial G ℝ)
    (a g h : G) :
    eval x (pderiv a (dirDeriv (Pi.single h 1 - Pi.single g 1) p)) =
      eval x (pderiv a (pderiv h p)) - eval x (pderiv a (pderiv g p)) := by
  simp [dirDeriv, sub_mul, Pi.single_apply, Finset.sum_sub_distrib]

private theorem moranTypeMut_deriv3_bound (f : MvPolynomial G ℝ) :
    ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ (g h : G) (x : G → ℝ), x ∈ typeSimplex G → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
        (linePoly x (Pi.single h 1 - Pi.single g 1) f)))).eval t| ≤ M3 := by
  have hbd : ∀ gh : G × G, ∃ C, ∀ p ∈ typeSimplex G ×ˢ Set.Icc (0 : ℝ) 1,
      |eval (p.1 + p.2 • (Pi.single gh.2 1 - Pi.single gh.1 1))
        (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
          (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
            (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1) f)))| ≤ C := by
    intro gh
    have hc : Continuous fun p : (G → ℝ) × ℝ =>
        eval (p.1 + p.2 • (Pi.single gh.2 1 - Pi.single gh.1 1))
          (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
            (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
              (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1) f))) :=
      (MvPolynomial.continuous_eval _).comp
        (continuous_fst.add (continuous_snd.smul continuous_const))
    obtain ⟨C, hC⟩ := (isCompact_typeSimplex.prod isCompact_Icc).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨C, fun p hp => by simpa [Real.norm_eq_abs] using hC p hp⟩
  obtain ⟨M3, hM3_0, hM3⟩ := exists_nonneg_bound_of_forall
    (S := typeSimplex G ×ˢ Set.Icc (0 : ℝ) 1)
    (fun (gh : G × G) (p : (G → ℝ) × ℝ) =>
      eval (p.1 + p.2 • (Pi.single gh.2 1 - Pi.single gh.1 1))
        (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
          (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
            (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1) f)))) hbd
  refine ⟨M3, hM3_0, fun g h x hx t ht => ?_⟩
  rw [derivative_linePoly, derivative_linePoly, derivative_linePoly, linePoly_eval]
  exact hM3 (g, h) (x, t) ⟨hx, ht⟩

private theorem moranTypeMut_deriv2_bound (f : MvPolynomial G ℝ) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ (g h : G) (x : G → ℝ), x ∈ typeSimplex G →
      |eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
        (dirDeriv (Pi.single h 1 - Pi.single g 1) f))| ≤ M2 := by
  obtain ⟨M2, hM2_0, hM2⟩ := exists_nonneg_bound_of_forall (S := typeSimplex G)
    (fun (gh : G × G) (x : G → ℝ) =>
      eval x (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
        (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1) f)))
    (fun gh => exists_bound_eval_of_isCompact isCompact_typeSimplex
      (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1)
        (dirDeriv (Pi.single gh.2 1 - Pi.single gh.1 1) f)))
  exact ⟨M2, hM2_0, fun g h x hx => hM2 (g, h) x hx⟩

private theorem moranTypeMut_quadForm_eq (f : MvPolynomial G ℝ) {x : G → ℝ}
    (hx : ∑ g : G, x g = 1) :
    ∑ g : G, x g * ∑ h : G, x h *
        eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
          (dirDeriv (Pi.single h 1 - Pi.single g 1) f)) =
      2 * ∑ g : G, ∑ h : G, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h f)) := by
  obtain ⟨E, hE⟩ : ∃ E : G → G → ℝ,
      ∀ a c, E a c = eval x (pderiv a (pderiv c f)) := ⟨_, fun _ _ => rfl⟩
  have hD : ∀ g h : G, eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
      (dirDeriv (Pi.single h 1 - Pi.single g 1) f)) =
      E h h - E h g - (E g h - E g g) := by
    intro g h
    rw [moranTypeMut_eval_dirDeriv_sub, moranTypeMut_eval_pderiv_dirDeriv_sub,
      moranTypeMut_eval_pderiv_dirDeriv_sub, hE, hE, hE, hE]
  have hQ2_expand : (∑ g : G, ∑ h : G, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h f))) =
      ∑ g : G, x g * E g g -
      ∑ g : G, x g * ∑ h : G, x h * E g h := by
    have e : ∀ g : G, ∑ h : G, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h f)) =
        x g * E g g - x g * ∑ h : G, x h * E g h := by
      intro g
      have h1 : ∀ h : G, x g * ((if g = h then 1 else 0) - x h) *
          eval x (pderiv g (pderiv h f)) =
          (if g = h then x g * E g h else 0) -
          x g * (x h * E g h) := fun h => by
        rw [← hE]; split_ifs <;> ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    simp_rw [e, Finset.sum_sub_distrib]
  rw [hQ2_expand]
  simp only [hD]
  have h1 : ∑ g : G, x g * ∑ h : G, x h * E h h = ∑ h : G, x h * E h h := by
    rw [← Finset.sum_mul, hx, one_mul]
  have h2 : ∑ g : G, x g * ∑ h : G, x h * E h g = ∑ g : G, x g * ∑ h : G, x h * E g h := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  have h3 : ∑ g : G, x g * ∑ h : G, x h * E g g = ∑ g : G, x g * E g g := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_mul, hx, one_mul]
  have hsplit : ∑ g : G, x g * ∑ h : G, x h * (E h h - E h g - (E g h - E g g)) =
      ∑ g : G, x g * ∑ h : G, x h * E h h - ∑ g : G, x g * ∑ h : G, x h * E h g -
        (∑ g : G, x g * ∑ h : G, x h * E g h - ∑ g : G, x g * ∑ h : G, x h * E g g) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2, h3]
  ring

private theorem moranTypeMut_expect_eval_eq (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0)
    (F : (G → ℝ) → ℝ) (n : ℕ) (v : Fin (n + typeMutOffset B) → G) :
    (moranTypeMutChain B hB_off hB_row n).expect
        (fun w => F (typeFreq (n + typeMutOffset B) w)) v =
      ∑ g : G, typeFreq (n + typeMutOffset B) v g *
        ∑ h : G, (typeFreq (n + typeMutOffset B) v h +
          (1 / ((n + typeMutOffset B : ℕ) : ℝ)) *
            (2 * ∑ a : G, typeFreq (n + typeMutOffset B) v a * B a h)) *
          F (typeFreq (n + typeMutOffset B) v +
            (1 / ((n + typeMutOffset B : ℕ) : ℝ)) • (Pi.single h 1 - Pi.single g 1)) := by
  let M := n + typeMutOffset B
  let x := typeFreq M v
  let s : ℝ := 1 / (M : ℝ)
  let b : G → ℝ := fun h => 2 * ∑ a : G, x a * B a h
  have hM : 0 < M := typeMutOffset_pos B n
  let φ : G → G → ℝ := fun g h => F (x + s • (Pi.single h 1 - Pi.single g 1))
  have hr_eq : ∀ h : G, x h + s * b h = ∑ a : G, x a * typeMutProb B M a h := fun h => by
    simp only [typeMutProb, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, ↓reduceIte, b, s]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [moranTypeMutChain_expect]
  have hstep_f : ∀ d : Fin M, ∀ c : G,
      F (typeFreq M (Function.update v d c)) = φ (v d) c := fun d c => by
    dsimp only [φ, x, s]; rw [typeFreq_update hM v d c]
  have hstep_sum :
      (∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * F (typeFreq M (Function.update v d c))) =
      ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * φ (v d) c :=
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun c _ => by rw [hstep_f]
  refine hstep_sum.trans ?_
  have hsplit : ∀ F' : G → ℝ, (∑ d : Fin M, (1 / (M : ℝ)) * F' (v d)) = ∑ g : G, x g * F' g := by
    intro F'
    have hpart : ∑ d : Fin M, (1 / (M : ℝ)) * F' (v d) =
        ∑ g : G, ∑ d ∈ univ.filter (fun i : Fin M => v i = g), (1 / (M : ℝ)) * F' (v d) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro g1 _ g2 _ hne
        exact Finset.disjoint_filter.2 fun i _ h1 h2 => hne (h1.symm.trans h2)
    rw [hpart]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcon : ∑ d ∈ univ.filter (fun i : Fin M => v i = g), (1 / (M : ℝ)) * F' (v d) =
        ∑ _d ∈ univ.filter (fun i : Fin M => v i = g), (1 / (M : ℝ)) * F' g :=
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
    dsimp only [x, typeFreq]; ring
  have hinner : ∀ g : G,
      ∑ p : Fin M, ∑ c : G, (1 / (M : ℝ)) * typeMutProb B M (v p) c * φ g c =
      ∑ h : G, (x h + s * b h) * φ g h := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hr_eq h, Finset.sum_mul]
    have hpull : ∑ p : Fin M, (1 / (M : ℝ)) * typeMutProb B M (v p) h * φ g h =
        ∑ p : Fin M, (1 / (M : ℝ)) * (typeMutProb B M (v p) h * φ g h) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [hpull, hsplit (fun a => typeMutProb B M a h * φ g h)]
    exact Finset.sum_congr rfl fun a _ => by ring
  calc ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * φ (v d) c
      = ∑ d : Fin M, (1 / (M : ℝ)) *
          (∑ p : Fin M, ∑ c : G, (1 / (M : ℝ)) * typeMutProb B M (v p) c * φ (v d) c) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ g : G, x g *
          (∑ p : Fin M, ∑ c : G, (1 / (M : ℝ)) * typeMutProb B M (v p) c * φ g c) :=
        hsplit (fun g => ∑ p : Fin M, ∑ c : G, (1 / (M : ℝ)) * typeMutProb B M (v p) c * φ g c)
    _ = ∑ g : G, x g * ∑ h : G, (x h + s * b h) * φ g h :=
        Finset.sum_congr rfl fun g _ => by rw [hinner g]

/-- Exact `O(1 / M)` uniform generator error bound for the finite-type Moran mutation chain
    on clock `M^2 / 2` against `kingmanFVOp B`.
    Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
theorem exists_moranTypeMut_generator_le (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0)
    (f : MvPolynomial G ℝ) :
    ∃ C0 : ℝ, ∀ (n : ℕ) (v : Fin (n + typeMutOffset B) → G),
      |((n + typeMutOffset B : ℕ) : ℝ) ^ 2 / 2 *
          ((moranTypeMutChain B hB_off hB_row n).expect
            (fun w => eval (typeFreq (n + typeMutOffset B) w) f) v -
            eval (typeFreq (n + typeMutOffset B) v) f) -
        eval (typeFreq (n + typeMutOffset B) v) (kingmanFVOp B f)| ≤
        C0 / ((n + typeMutOffset B : ℕ) : ℝ) := by
  obtain ⟨M3, hM3_0, hM3⟩ := moranTypeMut_deriv3_bound f
  obtain ⟨M2, -, hM2⟩ := moranTypeMut_deriv2_bound f
  let Mb : ℝ := 2 * ∑ a : G, ∑ h : G, |B a h|
  refine ⟨(M3 + Fintype.card G * Mb * M2) / 2, fun n v => ?_⟩
  let M := n + typeMutOffset B
  have hM : 0 < M := typeMutOffset_pos B n
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := hMp.ne'
  let x : G → ℝ := typeFreq M v
  have hxK : x ∈ typeSimplex G := typeFreq_mem_typeSimplex hM v
  let s : ℝ := 1 / (M : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let b : G → ℝ := fun h => 2 * ∑ a : G, x a * B a h
  have hb_sum : ∑ h : G, b h = 0 := by
    simp only [b, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero : ∑ a : G, ∑ h : G, x a * B a h = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hB_row a, mul_zero]
    rw [hzero, mul_zero]
  have hr_eq : ∀ h : G, x h + s * b h = ∑ a : G, x a * typeMutProb B M a h := fun h => by
    simp only [typeMutProb, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, ↓reduceIte, b, s]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hr_nonneg : ∀ h : G, 0 ≤ x h + s * b h := fun h => by
    rw [hr_eq h]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hxK.1 a) (typeMutProb_nonneg B hB_off n a h)
  have hmb_le : ∀ h : G, |b h| ≤ Mb := fun h => by
    dsimp [b, Mb]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∑ a : G, x a * B a h|
        ≤ ∑ a : G, |x a * B a h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : G, |B a h| := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (hxK.1 a)]
          have hxa1 : x a ≤ 1 :=
            (Finset.single_le_sum (f := fun j => x j) (fun j _ => hxK.1 j) (mem_univ a)).trans_eq
              hxK.2
          exact mul_le_of_le_one_left (abs_nonneg _) hxa1
      _ ≤ ∑ a : G, ∑ h' : G, |B a h'| := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun h' => |B a h'|) (fun h' _ => abs_nonneg _) (mem_univ h)
  let φ : G → G → ℝ := fun g h => eval (x + s • (Pi.single h 1 - Pi.single g 1)) f
  let d : G → ℝ := fun h => eval x (pderiv h f)
  let D2 : G → G → ℝ := fun g h =>
    eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
      (dirDeriv (Pi.single h 1 - Pi.single g 1) f))
  let Q2 : ℝ := ∑ g : G, ∑ h : G, x g * ((if g = h then 1 else 0) - x h) *
    eval x (pderiv g (pderiv h f))
  have hφ : ∀ g h : G,
      |φ g h - (eval x f + s * (d h - d g) + s ^ 2 / 2 * D2 g h)| ≤ M3 * s ^ 3 := fun g h => by
    have hs1 : s ≤ 1 := by dsimp [s]; exact (div_le_one hMp).2 (by exact_mod_cast hM)
    have hP := abs_polynomial_taylor_two_le (linePoly x (Pi.single h 1 - Pi.single g 1) f)
      hM3_0 hs.le (fun t ht => hM3 g h x hxK t ⟨ht.1, ht.2.trans hs1⟩)
    rw [linePoly_eval, linePoly_eval_zero, derivative_linePoly_eval_zero,
      derivative_derivative_linePoly_eval_zero, moranTypeMut_eval_dirDeriv_sub] at hP
    convert hP using 2
    dsimp only [φ, d, D2]
    ring
  have hmain := abs_moranStep_sub_le (x := x) (b := b) (d := d) (D2 := D2) (φ := φ)
    (s := s) (F0 := eval x f) (Q2 := Q2) (M := M3) (Mb := Mb) (M2 := M2)
    hxK.1 hxK.2 hb_sum hs hr_nonneg (moranTypeMut_quadForm_eq f hxK.2) hφ hmb_le
    (fun g h => hM2 g h x hxK)
  have hE : (moranTypeMutChain B hB_off hB_row n).expect (fun w => eval (typeFreq M w) f) v =
      ∑ g : G, x g * ∑ h : G, (x h + s * b h) * φ g h :=
    moranTypeMut_expect_eval_eq B hB_off hB_row (fun y => eval y f) n v
  have hscale : (M : ℝ) ^ 2 / 2 *
      ((moranTypeMutChain B hB_off hB_row n).expect (fun w => eval (typeFreq M w) f) v -
        eval x f) - eval x (kingmanFVOp B f) =
      (1 / 2 : ℝ) * ((s ^ 2)⁻¹ * (∑ g : G, x g * ∑ h : G, (x h + s * b h) * φ g h - eval x f) -
        (∑ h : G, b h * d h + Q2)) := by
    rw [hE, eval_kingmanFVOp]
    have hbd : ∑ h : G, b h * d h = 2 * ∑ g : G, (∑ a : G, x a * B a g) * eval x (pderiv g f) := by
      dsimp only [b, d]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [hbd]
    have hs2 : (s ^ 2)⁻¹ = (M : ℝ) ^ 2 := by dsimp only [s]; field_simp
    rw [hs2]
    dsimp only [Q2]
    ring
  change |(M : ℝ) ^ 2 / 2 *
      ((moranTypeMutChain B hB_off hB_row n).expect (fun w => eval (typeFreq M w) f) v -
        eval x f) - eval x (kingmanFVOp B f)| ≤ _
  rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * (s * (M3 + Fintype.card G * Mb * M2)) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = (M3 + Fintype.card G * Mb * M2) / 2 / (M : ℝ) := by dsimp [s]; ring

end Model

end Rhone.Diffusion
