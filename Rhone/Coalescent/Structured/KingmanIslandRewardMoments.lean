/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.StructuredCoalescentReach
public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments

/-! # Joint tree height and branch length of a labelled island Kingman sample

Hobolth, Siri-Jégousse and Bladt, Theorem 2.5, equations (8)–(9).
Each lineage migrates at the specified backward deme rates and each pair
in a common deme merges at that deme's pair rate. The tree stops at the
most recent common ancestor, even if that ancestor can continue migrating. -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.KingmanIslandRewardMoments

open MarkovChain MarkovChain.PhaseType Structured MeasureTheory Finset Matrix
open scoped ENNReal NNReal

variable {n d : ℕ}

/-- Keep each label at its sampled deme before any mergers. -/
def sample (demes : Fin n → Fin d) : State n d := fun i => Sum.inr (demes i)

theorem sample_lineages (demes : Fin n → Fin d) : lineages (sample demes) = n := by
  simp [lineages, sample]

def sampleStart (hn : 2 ≤ n) (demes : Fin n → Fin d) : Tr (single n d) :=
  ⟨sample demes, fun h => by have := mem_single.mp h; rw [sample_lineages] at this; omega⟩

/-- Stop the genealogy at its MRCA. On every transient row this retains the
actual migration and pair-coalescence rates, including their holding time. -/
def stopAt {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S) (A : Finset S) :
    RateChain S where
  Q x y := if x ∈ A then 0 else R.Q x y
  off_diag_nonneg x y h := by split_ifs <;> [exact le_rfl; exact R.off_diag_nonneg x y h]
  row_sum x := by by_cases h : x ∈ A <;> simp [h, R.row_sum]

theorem stopAt_absorbing {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S) (A : Finset S) :
    (stopAt R A).jumpChain.IsAbsorbingSet A := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  simp [RateChain.rate, stopAt, hx]

theorem stopAt_live_row {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S) {A : Finset S}
    {x : S} (hx : x ∉ A) (y : S) :
    (stopAt R A).jumpChain.P x y = R.jumpChain.P x y := by
  simp [RateChain.jumpChain_P, RateChain.jumpMatrix, RateChain.rate, stopAt, hx]

/-- Every positive path to the terminal set still has its first visit after
the terminal rows are set to zero. -/
theorem stopAt_reaches {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S) (A : Finset S)
    (hr : R.jumpChain.Reaches A) : (stopAt R A).jumpChain.Reaches A := by
  let C := R.jumpChain
  let D := (stopAt R A).jumpChain
  have go : ∀ k x y, 0 < C.stepN k x y → y ∈ A → ∃ l, ∃ a ∈ A, 0 < D.stepN l x a := by
    intro k
    induction k with
    | zero =>
      intro x y h hy
      by_cases he : x = y
      · subst y
        exact ⟨0, x, hy, by simp [FinChain.stepN_zero]⟩
      · simp [FinChain.stepN_zero, he] at h
    | succ k ih =>
      intro x y h hy
      by_cases hx : x ∈ A
      · exact ⟨0,x,hx,by simp [FinChain.stepN_zero]⟩
      rw [show k+1=1+k by omega, FinChain.stepN_add_apply, FinChain.stepN_one] at h
      obtain ⟨z, _, hp⟩ := (sum_pos_iff_of_nonneg
        (fun z _ => mul_nonneg (C.nonneg x z) (C.stepN_nonneg k z y))).mp h
      have hxz := pos_of_mul_pos_left hp (C.stepN_nonneg k z y)
      obtain ⟨l,a,ha,hza⟩ := ih z y (pos_of_mul_pos_right hp (C.nonneg x z)) hy
      refine ⟨1+l,a,ha,?_⟩
      rw [FinChain.stepN_add_apply, FinChain.stepN_one]
      have hd : 0 < D.P x z := (stopAt_live_row R hx z).symm ▸ hxz
      exact (mul_pos hd hza).trans_le (single_le_sum
        (f := fun b => D.P x b * D.stepN l b a)
        (fun b _ => mul_nonneg (D.nonneg x b) (D.stepN_nonneg l b a)) (mem_univ z))
  intro x
  obtain ⟨k,y,hy,h⟩ := hr x
  exact go k x y h hy

/-- Equal backward migration to every other deme, parameterized by the total
per-lineage migration rate. The stored diagonal does not cause a jump. -/
def islandMigration (d : ℕ) (m : ℝ) (a b : Fin d) : ℝ :=
  if a = b then 0 else m / ((d : ℝ) - 1)

theorem islandMigration_pos (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) {a b : Fin d} (h : a ≠ b) :
    0 < islandMigration d m a b := by
  simp only [islandMigration, h, ↓reduceIte]
  have h' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos hm (sub_pos.mpr h')

theorem islandMigration_irreducible (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) :
    MigIrreducible (islandMigration d m) := by
  intro a b
  by_cases h : a = b
  · subst b
    exact .refl
  · exact Relation.ReflTransGen.single ⟨h, islandMigration_pos hd hm h⟩

variable (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
variable (hm : ∀ i j, i ≠ j → 0 ≤ M i j) (hc : ∀ i, 0 < c i)

def islandTree (n : ℕ) : RateChain (State n d) :=
  stopAt (chain n M c hm fun a => (hc a).le) (single n d)

theorem islandTree_transient_generator (x : Tr (single n d)) (y : State n d) :
    (islandTree M c hm hc n).Q x.1 y = generator M c x.1 y := by
  simp [islandTree, stopAt, x.2, chain]

/-- Height accrues one unit per generation of ancestral time. Total length
accrues one per extant ancestral lineage. -/
inductive TreeReward | height | length
  deriving DecidableEq

def reward (r : TreeReward) (x : State n d) : ℝ :=
  match r with
  | .height => 1
  | .length => lineages x

theorem reward_nonneg (r : TreeReward) (x : State n d) : 0 ≤ reward r x := by
  cases r <;> simp [reward]

theorem moments_at_start (hirr : MigIrreducible M) (x : Tr (single n d)) (i j : TreeReward) :
    let R := islandTree M c hm hc n
    let A := single n d
    let U := occ R A
    let v := rew A (reward i)
    let w := rew A (reward j)
    (∫⁻ p, R.costBefore A (reward i) p ∂R.jumpHoldLaw x.1) = ENNReal.ofReal ((U *ᵥ v) x) ∧
    (∫⁻ p, R.costBefore A (reward i) p * R.costBefore A (reward j) p ∂R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x + (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) := by
  have ha := stopAt_absorbing (chain n M c hm fun a => (hc a).le) (single n d)
  have hr := stopAt_reaches (chain n M c hm fun a => (hc a).le) (single n d)
    (reaches_single M c hm hirr hc)
  exact ⟨phaseType_first_moment ha hr (reward_nonneg i) x,
    phaseType_cross_moment ha hr (reward_nonneg i) (reward_nonneg j) x⟩

private theorem potential_nonneg {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S} (ha : R.jumpChain.IsAbsorbingSet A)
    (hr : R.jumpChain.Reaches A) {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x) (x : Tr A) :
    0 ≤ (occ R A *ᵥ v) x := by
  let r (s : S) : ℝ := if h : s ∈ A then 0 else v ⟨s,h⟩
  have hn : ∀ s, 0 ≤ r s := by intro s; dsimp [r]; split_ifs <;> [exact le_rfl; exact hv _]
  have he : rew A r = v := by funext z; simp [rew,r,z.2]
  rw [← he, ← momentVec_one]
  exact momentVec_nonneg ha hr hn 1 x

/-- The initial weights choose a labelled migration state before any waiting
times or parent choices are drawn. -/
def mixture {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : RateChain S) (A : Finset S) (α : Tr A → ℝ≥0) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  Measure.sum fun x : Tr A => (α x : ℝ≥0∞) • R.jumpHoldLaw x.1

theorem mixture_probability {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (R : RateChain S) (A : Finset S) (α : Tr A → ℝ≥0)
    (hα : ∑ x, α x = 1) : IsProbabilityMeasure (mixture R A α) := by
  constructor
  simp [mixture, ← ENNReal.ofNNReal_finsetSum, hα]

private theorem mixture_row {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S} (α : Tr A → ℝ≥0)
    (f : ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞) {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x)
    (rows : ∀ x : Tr A, ∫⁻ p, f p ∂R.jumpHoldLaw x.1 = ENNReal.ofReal (v x)) :
    ∫⁻ p, f p ∂mixture R A α = ENNReal.ofReal ((fun x => (α x : ℝ)) ⬝ᵥ v) := by
  rw [mixture, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, rows, smul_eq_mul]
  unfold dotProduct
  rw [ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun i => (α i : ℝ) * v i)
    (fun i _ => mul_nonneg (α i).2 (hv i))]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_mul (p := (α i : ℝ)) (q := v i) (α i).2).symm

/-- Both joint moments under the actual mixed path law, with the source
row vector α and Green matrix equal to the negative inverse subgenerator. -/
theorem island_tree_reward_moments (hirr : MigIrreducible M) (α : Tr (single n d) → ℝ≥0)
    (hα : ∑ x, α x = 1) (i j : TreeReward) :
    let R := islandTree M c hm hc n
    let A := single n d
    let U := occ R A
    let v := rew A (reward i)
    let w := rew A (reward j)
    let a := fun x => (α x : ℝ)
    let law := mixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, R.costBefore A (reward i) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, R.costBefore A (reward i) p * R.costBefore A (reward j) p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (diagonal w *ᵥ (U *ᵥ v)))) := by
  let R := islandTree M c hm hc n
  let A := single n d
  let U := occ R A
  let v := rew A (reward i)
  let w := rew A (reward j)
  have ha : R.jumpChain.IsAbsorbingSet A := stopAt_absorbing _ _
  have hr : R.jumpChain.Reaches A := stopAt_reaches _ _ (reaches_single M c hm hirr hc)
  have hi : ∀ x : Tr A, 0 ≤ v x := fun x => reward_nonneg i x.1
  have hj : ∀ x : Tr A, 0 ≤ w x := fun x => reward_nonneg j x.1
  have pos (v w : Tr A → ℝ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (x : Tr A) :
      0 ≤ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x := by
    apply potential_nonneg ha hr _ x
    intro z
    rw [Matrix.mulVec_diagonal]
    exact mul_nonneg (hv z) (potential_nonneg ha hr hw z)
  refine ⟨mixture_probability R A α hα, ?_, ?_⟩
  · exact mixture_row α _ (potential_nonneg ha hr hi) fun x =>
      (moments_at_start M c hm hc hirr x i j).1
  · let p := U *ᵥ (diagonal v *ᵥ (U *ᵥ w))
    let q := U *ᵥ (diagonal w *ᵥ (U *ᵥ v))
    have hx : ∀ x, 0 ≤ (p+q) x := fun x => add_nonneg (pos v w hi hj x) (pos w v hj hi x)
    simpa only [dotProduct_add] using mixture_row α _ hx
      (fun x => (moments_at_start M c hm hc hirr x i j).2)

/-- The row-vector first and second moments for either biological reward. -/
theorem island_tree_square (hirr : MigIrreducible M) (α : Tr (single n d) → ℝ≥0)
    (hα : ∑ x, α x = 1) (i : TreeReward) :
    let R := islandTree M c hm hc n
    let A := single n d
    let U := occ R A
    let v := rew A (reward i)
    let a := fun x => (α x : ℝ)
    let law := mixture R A α
    (∫⁻ p, R.costBefore A (reward i) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, R.costBefore A (reward i) p ^ 2 ∂law) =
      ENNReal.ofReal (2 * (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ v))))) := by
  have h := (island_tree_reward_moments M c hm hc hirr α hα i i).2
  exact ⟨h.1, by simpa only [pow_two, two_mul] using h.2⟩

/-- Time to the most recent common ancestor of the labelled island sample. -/
theorem height_moments (hirr : MigIrreducible M) (α : Tr (single n d) → ℝ≥0)
    (hα : ∑ x, α x = 1) :
    let R := islandTree M c hm hc n
    let A := single n d
    let U := occ R A
    let v := rew A (fun _ => (1 : ℝ))
    let a := fun x => (α x : ℝ)
    let law := mixture R A α
    (∫⁻ p, R.timeBefore A p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, (R.timeBefore A p) ^ 2 ∂law) =
      ENNReal.ofReal (2 * (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ v))))) :=
  island_tree_square M c hm hc hirr α hα .height

/-- Total length of all ancestral branches of the labelled island sample. -/
theorem length_moments (hirr : MigIrreducible M) (α : Tr (single n d) → ℝ≥0)
    (hα : ∑ x, α x = 1) :
    let R := islandTree M c hm hc n
    let A := single n d
    let U := occ R A
    let v := rew A (fun x => (lineages x : ℝ))
    let a := fun x => (α x : ℝ)
    let law := mixture R A α
    (∫⁻ p, R.costBefore A (fun x => (lineages x : ℝ)) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, (R.costBefore A (fun x => (lineages x : ℝ)) p) ^ 2 ∂law) =
      ENNReal.ofReal (2 * (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ v))))) :=
  island_tree_square M c hm hc hirr α hα .length

end Rhone.Coalescent.KingmanIslandRewardMoments
