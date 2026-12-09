module

public import Rhone.MarkovChain.EffectiveSampling
public import Rhone.MarkovChain.Absorption
public import Mathlib.Analysis.Real.Sqrt

/-!
# Pair ancestry and the exact inbreeding rate with separate sexes

Source: Felsenstein, Theoretical, Evolutionary and Genetics (2019), §VI.7. -/

@[expose] public section

namespace Rhone.MarkovChain.DioeciousInbreeding

open Rhone.MarkovChain.EffectiveSize

inductive PairState where
  | homologs | distinct | merged
  deriving DecidableEq

open PairState

instance : Fintype PairState where
  elems := {homologs, distinct, merged}
  complete x := by cases x <;> decide

private theorem sum_pairState (g : PairState → ℝ) :
    (∑ i, g i) = g homologs + g distinct + g merged := by
  change (∑ i ∈ ({homologs, distinct, merged} : Finset PairState), g i) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

noncomputable def collision (m f : ℕ) : ℝ := 1 / (8 * (m : ℝ)) + 1 / (8 * (f : ℝ))

theorem collision_pos {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    0 < collision m f := by unfold collision; positivity

theorem collision_le_quarter {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    collision m f ≤ 1 / 4 := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfr : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hm' : (1 : ℝ) / (8 * m) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hf' : (1 : ℝ) / (8 * f) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  unfold collision
  linarith

theorem collision_eq_copy {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    collision m f = sexCopyCoincidence m f := by
  rw [sex_copy_coincidence hm hf]
  unfold collision sexPairCoalescence
  ring

def row (q : ℝ) : PairState → PairState → ℝ
  | homologs, distinct => 1
  | distinct, homologs => q
  | distinct, distinct => 1 - 2 * q
  | distinct, merged => q
  | merged, merged => 1
  | _, _ => 0

noncomputable def pairChain (m f : ℕ) (hm : 0 < m) (hf : 0 < f) : FinChain PairState where
  P := row (collision m f)
  nonneg := by
    have hp := (collision_pos hm hf).le
    have hb := collision_le_quarter hm hf
    intro i j
    cases i <;> cases j <;> simp [row] <;> linarith
  row_sum := by
    intro i
    cases i <;> simp [sum_pairState, row]
    ring

theorem pair_expect {m f : ℕ} (hm : 0 < m) (hf : 0 < f)
    (g : PairState → ℝ) (hg : g merged = 0) :
    (pairChain m f hm hf).expect g homologs = g distinct ∧
    (pairChain m f hm hf).expect g distinct =
      collision m f * g homologs + (1 - 2 * collision m f) * g distinct := by
  simp [FinChain.expect_apply, pairChain, sum_pairState, row, hg]

noncomputable def root (q : ℝ) : ℝ :=
  (1 - 2 * q + Real.sqrt (1 + 4 * q ^ 2)) / 2

theorem root_eq_recursion (q : ℝ) : root q ^ 2 = (1 - 2 * q) * root q + q := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * q ^ 2)
  unfold root
  linear_combination hs / 4

theorem root_gt_naive {q : ℝ} (hq : 0 < q) : 1 - q < root q := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * q ^ 2)
  have hp := Real.sqrt_nonneg (1 + 4 * q ^ 2)
  have hq2 : 0 < q^2 := by positivity
  unfold root
  nlinarith

theorem root_lt_one {q : ℝ} (hq : 0 < q) : root q < 1 := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * q ^ 2)
  have h : Real.sqrt (1 + 4 * q ^ 2) < 1 + 2 * q := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hs]
    nlinarith
  unfold root
  linarith

theorem spectral_size_formula {q : ℝ} (hq : 0 < q) :
    eigenvalueEffective (root q) =
      (1 + 2*q + Real.sqrt (1 + 4*q^2)) / (4*q) := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4*q^2)
  have hd : 2 * (1 - root q) ≠ 0 := by
    have := root_lt_one hq
    positivity
  unfold eigenvalueEffective coalescenceEffective
  apply (div_eq_div_iff hd (by positivity : 4*q ≠ 0)).2
  unfold root
  linear_combination hs

theorem spectral_size_gt_copy_proxy {q : ℝ} (hq : 0 < q) :
    1 / (2*q) + 1/2 < eigenvalueEffective (root q) := by
  rw [spectral_size_formula hq]
  have hs : (1 : ℝ) < Real.sqrt (1 + 4*q^2) := by
    have := root_gt_naive hq
    unfold root at this
    linarith
  have he : 1 / (2*q) + 1/2 = (2 + 2*q) / (4*q) := by
    field_simp
    ring
  rw [he]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem spectral_size_increment_bound {q : ℝ} (hq : 0 < q) :
    eigenvalueEffective (root q) - 1 / (2*q) - 1/2 ≤ q / 2 := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4*q^2)
  have hsq : Real.sqrt (1+4*q^2) ≤ 1+2*q^2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hs]
    nlinarith [sq_nonneg (q^2)]
  rw [spectral_size_formula hq]
  have he : (1+2*q+Real.sqrt (1+4*q^2))/(4*q)-1/(2*q)-1/2 =
      (Real.sqrt (1+4*q^2)-1)/(4*q) := by
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 4*q)).mpr
  nlinarith

theorem pair_positive_mode {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    let r := root (collision m f)
    ∃ g : PairState → ℝ, 0 < g homologs ∧ 0 < g distinct ∧ g merged = 0 ∧
      ∀ x, (pairChain m f hm hf).expect g x = r * g x := by
  let r := root (collision m f)
  let g : PairState → ℝ := fun x => match x with
    | homologs => 1
    | distinct => r
    | merged => 0
  have hpos := collision_pos hm hf
  have hle := collision_le_quarter hm hf
  have hr : 0 < r := by
    dsimp [r]
    linarith [root_gt_naive hpos]
  refine ⟨g, zero_lt_one, hr, rfl, ?_⟩
  intro x
  have hg := pair_expect hm hf g rfl
  cases x
  · simp [hg.1, g, r]
  · rw [hg.2]
    change collision m f * 1 + (1 - 2 * collision m f) * r = r * r
    rw [← pow_two, root_eq_recursion]
    ring
  · simp [FinChain.expect_apply, pairChain, sum_pairState, row, g]

def nonmerged : PairState → ℝ
  | merged => 0
  | _ => 1

theorem merged_absorbing {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    (pairChain m f hm hf).IsAbsorbing merged := rfl

theorem nonidentity_recursion {m f : ℕ} (hm : 0 < m) (hf : 0 < f) (n : ℕ) :
    let C := pairChain m f hm hf
    C.expectN (n+1) nonmerged homologs = C.expectN n nonmerged distinct ∧
    C.expectN (n+1) nonmerged distinct =
      collision m f * C.expectN n nonmerged homologs +
        (1 - 2 * collision m f) * C.expectN n nonmerged distinct := by
  dsimp only
  rw [FinChain.expectN_succ]
  apply pair_expect
  simp [FinChain.expectN_apply, (merged_absorbing hm hf).stepN_apply, nonmerged]

theorem nonidentity_rate_bounds {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    let r := root (collision m f)
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, ∀ x : PairState, x ≠ merged →
      a * r^n ≤ (pairChain m f hm hf).expectN n nonmerged x ∧
      (pairChain m f hm hf).expectN n nonmerged x ≤ b * r^n := by
  dsimp only
  let C := pairChain m f hm hf
  let r := root (collision m f)
  obtain ⟨g, hH, hD, hM, hG⟩ := pair_positive_mode hm hf
  let a := min (g homologs) (g distinct)
  let b := max (g homologs) (g distinct)
  have ha : 0 < a := lt_min hH hD
  have hb : 0 < b := hH.trans_le (le_max_left _ _)
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith [root_gt_naive (collision_pos hm hf), collision_le_quarter hm hf]
  have hlow (x : PairState) : (a • nonmerged) x ≤ g x := by
    cases x
    · simp [nonmerged, a]
    · simp [nonmerged, a]
    · simp [nonmerged, hM]
  have hhigh (x : PairState) : g x ≤ (b • nonmerged) x := by
    cases x
    · simp [nonmerged, b]
    · simp [nonmerged, b]
    · simp [nonmerged, hM]
  have hiter (n : ℕ) : C.expectN n g = r ^ n • g := by
    have he : C.expect g = r • g := funext hG
    induction n with
    | zero => simp
    | succ n ih =>
        rw [FinChain.expectN_succ', he, FinChain.expectN_smul, ih]
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
        ring
  refine ⟨a/b, b/a, div_pos ha hb, div_pos hb ha, ?_⟩
  intro n x hx
  have hq : nonmerged x = 1 := by cases x <;> simp_all [nonmerged]
  have h1 := C.expectN_mono n hlow x
  have h2 := C.expectN_mono n hhigh x
  rw [FinChain.expectN_smul, hiter] at h1
  rw [FinChain.expectN_smul, hiter] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  have h3 := hlow x
  have h4 := hhigh x
  simp only [Pi.smul_apply, smul_eq_mul, hq, mul_one] at h3 h4
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    exact (mul_le_mul_of_nonneg_right h3 (pow_nonneg hr _)).trans (by simpa [mul_comm] using h2)
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact (by simpa [mul_comm] using h1 : C.expectN n nonmerged x * a ≤ r ^ n * g x).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h4 (pow_nonneg hr n))

end Rhone.MarkovChain.DioeciousInbreeding
