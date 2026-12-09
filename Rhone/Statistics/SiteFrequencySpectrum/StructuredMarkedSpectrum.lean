/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.StructuredCoalescentReach
public import Rhone.MarkovChain.JumpProcesses.ClosedRateReward
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Rhone.MarkovChain.RateLumping

/-!
# Marked unfolded frequency spectra of the finite structured Kingman coalescent

Source: durrett2008, sec. 4.6.2; hobolth_siri_jegousse_bladt2018, eq. (8), p. 16. -/

@[expose] public section

namespace Rhone.Statistics.StructuredMarkedSpectrum
open Coalescent.Structured MarkovChain Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal Matrix

variable {n d : ℕ}

def sampleStart (deme : Fin n → Fin d) : State n d := fun j => Sum.inr (deme j)

def anchored (x : State n d) : Prop :=
  ∀ k j, x k = Sum.inl j → ∃ a, x j = Sum.inr a

theorem sampleStart_anchored (deme : Fin n → Fin d) : anchored (sampleStart deme) := by
  intro k j h
  exact (Sum.inr_ne_inl h).elim

theorem anchored_migrate {x : State n d} (hx : anchored x)
    {i : Fin n} {b : Fin d} : anchored (migrate x i b) := by
  intro k j hk
  have hki : k ≠ i := by
    intro h
    subst k
    exact Sum.inr_ne_inl ((migrate_apply_self x i b).symm.trans hk)
  rw [migrate_apply_of_ne x hki] at hk
  by_cases hji : j = i
  · subst j
    exact ⟨b, migrate_apply_self x i b⟩
  · obtain ⟨c,hc⟩ := hx k j hk
    exact ⟨c, (migrate_apply_of_ne x hji b).trans hc⟩

theorem anchored_merge {x : State n d} (hx : anchored x)
    {i j : Fin n} {a : Fin d} (hij : i < j) (hi : x i = Sum.inr a)  :
    anchored (merge x i j) := by
  intro k l hk
  by_cases hc : k = j ∨ x k = Sum.inl j
  · have he : (Sum.inl i : Fin n ⊕ Fin d) = Sum.inl l := by simpa [merge, hc] using hk
    have e := Sum.inl.inj he
    subst l
    exact ⟨a, merge_apply_of_inr x i hi hij.ne⟩
  · have hk' : x k = Sum.inl l := by simpa [merge, hc] using hk
    have hlj : l ≠ j := fun h => hc (Or.inr (h ▸ hk'))
    obtain ⟨b,hb⟩ := hx k l hk'
    exact ⟨b, merge_apply_of_inr x i hb hlj⟩

noncomputable def anchoredSet (n d : ℕ) : Finset (State n d) :=
  open Classical in univ.filter anchored

theorem mem_anchoredSet {x : State n d} : x ∈ anchoredSet n d ↔ anchored x := by
  classical
  simp [anchoredSet]

def clade (x : State n d) (j : Fin n) : Finset (Fin n) :=
  univ.filter (fun k => k = j ∨ x k = Sum.inl j)

theorem mem_clade_iff (x : State n d) (j k : Fin n) :
    k ∈ clade x j ↔ k = j ∨ x k = Sum.inl j := by simp [clade]

theorem clade_injOn {x : State n d} :
    Set.InjOn (clade x) {j | (x j).isRight = true} := by
  intro j hj k hk he
  have hmem : j ∈ clade x j := by simp [clade]
  rw [he] at hmem
  have e : j = k ∨ x j = Sum.inl k := by simpa [clade] using hmem
  rcases e with h | h
  · exact h
  · change (x j).isRight = true at hj
    rw [h] at hj
    contradiction

theorem clade_start (deme : Fin n → Fin d) (j : Fin n) :
    clade (sampleStart deme) j = {j} := by
  ext k
  simp [clade, sampleStart]

def Family (x : State n d) : Finset (Finset (Fin n)) :=
  (univ.filter (fun j => (x j).isRight = true)).image (clade x)

noncomputable def branchReward (B : Finset (Fin n)) (x : State n d) : ℝ :=
  if B ∈ Family x then 1 else 0

theorem branchReward_nonneg (B : Finset (Fin n)) (x : State n d) :
    0 ≤ branchReward B x := by
  unfold branchReward
  split_ifs <;> norm_num

noncomputable def binReward (i : ℕ) (x : State n d) : ℝ :=
  ((Family x).filter (fun B => B.card = i)).card

theorem binReward_nonneg (i : ℕ) (x : State n d) : 0 ≤ binReward i x := by
  unfold binReward
  positivity

theorem binReward_eq_sum (i : ℕ) (x : State n d) :
    binReward i x = ∑ B : Finset (Fin n), (if B.card = i then 1 else 0) * branchReward B x := by
  classical
  rw [binReward, card_filter, Nat.cast_sum]
  have hr (B : Finset (Fin n)) :
      (if B.card = i then 1 else 0) * branchReward B x =
        if B ∈ Family x then (if B.card = i then (1 : ℝ) else 0) else 0 := by
    by_cases h : B ∈ Family x <;> simp [branchReward, h]
  simp_rw [hr]
  rw [← sum_filter (s := univ) (p := fun B => B ∈ Family x)]
  have h : univ.filter (fun B => B ∈ Family x) = Family x := by ext B; simp
  rw [h]
  apply sum_congr rfl
  intro B _
  split_ifs <;> norm_num

theorem clade_migrate {x : State n d} {i : Fin n} {a b : Fin d} (hi : x i = Sum.inr a)
    (j : Fin n) : clade (migrate x i b) j = clade x j := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [clade, migrate_apply_self, hi]
  · simp [clade, migrate_apply_of_ne x hk]

theorem clade_merge_winner (x : State n d) (i j : Fin n) :
    clade (merge x i j) i = clade x i ∪ clade x j := by
  ext k
  simp only [mem_union, mem_clade_iff]
  change (k = i ∨ (if k = j ∨ x k = Sum.inl j then Sum.inl i else x k) = Sum.inl i) ↔
    (k = i ∨ x k = Sum.inl i) ∨ (k = j ∨ x k = Sum.inl j)
  by_cases h : k = j ∨ x k = Sum.inl j
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

noncomputable def islandM (d : ℕ) (m : ℝ) (_ _ : Fin d) : ℝ :=
  m / (d - 1 : ℕ)

theorem islandM_pos {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m)
    (a b : Fin d) : 0 < islandM d m a b := by
  unfold islandM
  exact div_pos hm (by exact_mod_cast (show 0 < d - 1 by omega))

variable (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
variable (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)

noncomputable def genealogy (n : ℕ) : RateChain (State n d) :=
  chain n M c (fun a b h => (hM a b h).le) (fun a => (hc a).le)

theorem anchored_closed (n : ℕ) :
    (genealogy M c hM hc n).jumpChain.IsClosedSet (anchoredSet n d) := by
  intro x hx y hy
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hQ : (genealogy M c hM hc n).Q x y = 0 := by
    change generator M c x y = 0
    rw [generator, ite_eq_right hxy, sub_zero]
    by_contra hne
    apply hy
    rw [mem_anchoredSet] at hx ⊢
    rcases exists_event_of_eventRate_ne_zero M c hne with ⟨i,a,b,-,-,rfl⟩ |
      ⟨i,j,a,hij,hi,-,rfl⟩
    · exact anchored_migrate hx
    · exact anchored_merge hx hij hi
  simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hxy, hQ]

theorem closed_single (n : ℕ) :
    (genealogy M c hM hc n).jumpChain.IsClosedSet (single n d) :=
  isClosedSet_single M c (fun a b h => (hM a b h).le) (fun a => (hc a).le)

theorem reaches (n : ℕ) :
    (genealogy M c hM hc n).jumpChain.Reaches (single n d) := by
  apply reaches_single M c _ _ hc
  intro a b
  by_cases h : a = b
  · subst b
    exact .refl
  · exact Relation.ReflTransGen.single ⟨h, hM a b h⟩

theorem rate_ne_zero (x : State n d) (hx : x ∉ single n d) :
    (genealogy M c hM hc n).rate x ≠ 0 := by
  have hlt : 1 < lineages x := by rwa [mem_single, not_le] at hx
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hlt
  obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (mem_filter.mp hi).2
  obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (mem_filter.mp hj).2
  let hM' := fun a b h => (hM a b h).le
  let hc' := fun a => (hc a).le
  by_cases hab : a = b
  · subst b
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact (RateChain.rate_pos_of_adj (adj_merge M c hM' hc' x hh ha hb (hc a))).ne'
    · exact (RateChain.rate_pos_of_adj (adj_merge M c hM' hc' x hh hb ha (hc a))).ne'
  · exact (RateChain.rate_pos_of_adj (adj_migrate M c hM' hc' x ha ⟨hab,hM a b hab⟩)).ne'

theorem start_transient (hn : 2 ≤ n) (deme : Fin n → Fin d) :
    sampleStart deme ∉ single n d := by
  have hs : lineages (sampleStart deme) = n := by simp [lineages, sampleStart]
  rw [mem_single, hs]
  omega

abbrev History (n d : ℕ) := (ℕ → State n d) × (ℕ → ℝ)
abbrev Observation (n d : ℕ) := History n d × (Finset (Fin n) → ℕ)

noncomputable def exposure (p : History n d) (B : Finset (Fin n)) : ℝ≥0∞ :=
  (genealogy M c hM hc n).costBefore (single n d) (branchReward B) p

noncomputable def mutationKernel (n : ℕ) (θ : ℝ≥0) :
    Kernel (History n d) (Finset (Fin n) → ℕ) :=
  (finitePoissonCountKernel (ι := Finset (Fin n)) (θ / 2)).comap _
    (measurable_pi_iff.mpr fun B =>
      ((genealogy M c hM hc n).measurable_costBefore (single n d) (branchReward B)).ennreal_toReal)

instance (n : ℕ) (θ : ℝ≥0) : IsMarkovKernel (mutationKernel M c hM hc n θ) := by
  unfold mutationKernel
  infer_instance

noncomputable def markedLaw (deme : Fin n → Fin d) (θ : ℝ≥0) : Measure (Observation n d) :=
  (genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) ⊗ₘ mutationKernel M c hM hc n θ

def binWeight (i : ℕ) (B : Finset (Fin n)) : ℝ := if B.card = i then 1 else 0

theorem binWeight_nonneg (i : ℕ) (B : Finset (Fin n)) : 0 ≤ binWeight i B := by
  unfold binWeight
  split_ifs <;> norm_num

noncomputable def spectrumCount {n : ℕ} (i : ℕ) (marks : Finset (Fin n) → ℕ) : ℝ :=
  ∑ B : Finset (Fin n), binWeight i B * (marks B : ℝ)

abbrev Site {n : ℕ} (marks : Finset (Fin n) → ℕ) := (B : Finset (Fin n)) × Fin (marks B)

def derivedAt (j : Fin n) (B : Finset (Fin n)) : Bool := decide (j ∈ B)

theorem spectrumCount_eq_siteSum {n : ℕ} (i : ℕ) (marks : Finset (Fin n) → ℕ) :
    spectrumCount i marks = ∑ s : Site marks,
      if ((univ : Finset (Fin n)).filter fun j => derivedAt j s.1 = true).card = i then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold spectrumCount
  apply sum_congr rfl
  intro B _
  have h : (univ.filter fun j : Fin n => derivedAt j B = true) = B := by
    ext j
    simp [derivedAt]
  simp only [h]
  by_cases h' : B.card = i <;> simp [binWeight, h']

theorem sum_binExposure (i : ℕ) (p : History n d) :
    (∑ B : Finset (Fin n), ENNReal.ofReal (binWeight i B) * exposure M c hM hc p B) =
      (genealogy M c hM hc n).costBefore (single n d) (binReward i) p := by
  classical
  let R := genealogy M c hM hc n
  let A := single n d
  let f (B : Finset (Fin n)) (k : ℕ) :=
    ENNReal.ofReal (binWeight i B) *
      (if p.1 k ∈ A then 0 else ENNReal.ofReal (branchReward B (p.1 k) * R.holdTime p k))
  calc
    _ = ∑' B : Finset (Fin n), ∑' k : ℕ, f B k := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro B _
      exact (ENNReal.tsum_mul_left).symm
    _ = ∑' k : ℕ, ∑' B : Finset (Fin n), f B k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ B, f B k) =
        if p.1 k ∈ A then 0 else ENNReal.ofReal (binReward i (p.1 k) * R.holdTime p k)
      by_cases ht : p.1 k ∈ A
      · simp [f, ht]
      · by_cases hh : 0 ≤ R.holdTime p k
        · simp only [f, ht, ite_false]
          simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg i _)]
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, binReward_eq_sum]
            rfl
          · exact fun B _ => mul_nonneg (binWeight_nonneg i B)
              (mul_nonneg (branchReward_nonneg B _) hh)
        · have hs (B : Finset (Fin n)) :
              ENNReal.ofReal (branchReward B (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (branchReward_nonneg B _) (le_of_not_ge hh))
          have hb : ENNReal.ofReal (binReward i (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (binReward_nonneg i _) (le_of_not_ge hh))
          simp [f, ht, hs, hb]

theorem mean_spectrum (hn : 2 ≤ n) (deme : Fin n → Fin d) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n d, spectrumCount i z.2 ∂markedLaw M c hM hc deme θ) =
      (θ : ℝ) / 2 *
        (((-(genealogy M c hM hc n).transientGenerator (single n d))⁻¹ *ᵥ
          fun π : FinChain.Transient (single n d) => binReward i π.val)
            ⟨sampleStart deme, start_transient hn deme⟩) := by
  classical
  let R := genealogy M c hM hc n
  let A := single n d
  let μ := R.jumpHoldLaw (sampleStart deme)
  let K := mutationKernel M c hM hc n θ
  let T := R.costBefore A (binReward i)
  have hA := closed_single M c hM hc n
  have hR := reaches M c hM hc n
  have hT : Measurable T := R.measurable_costBefore A (binReward i)
  have hEt : (∫⁻ p, T p ∂μ) = ENNReal.ofReal (R.expectedCost A (binReward i) (sampleStart deme)) :=
    RateChain.lintegral_costBefore_of_closed hA hR (binReward_nonneg i) (sampleStart deme)
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable (hEt.trans_ne ENNReal.ofReal_ne_top)
  have hfin : ∀ᵐ p ∂μ, ∀ B : Finset (Fin n), exposure M c hM hc p B < ⊤ := by
    rw [ae_all_iff]
    intro B
    apply ae_lt_top (R.measurable_costBefore A (branchReward B))
    rw [RateChain.lintegral_costBefore_of_closed hA hR (c := branchReward B)
      (fun π => by unfold branchReward; split_ifs <;> norm_num) (sampleStart deme)]
    exact ENNReal.ofReal_ne_top
  let rates (p : History n d) (B : Finset (Fin n)) :=
    θ / 2 * Real.toNNReal (exposure M c hM hc p B).toReal
  have hk (p : History n d) : K p = Measure.pi (fun B => poissonMeasure (rates p B)) := rfl
  have hmean : (fun p => ∫ marks, spectrumCount i marks ∂K p) =ᵐ[μ]
      (fun p => ((θ : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold spectrumCount
    rw [pi_poisson_integral_weighted_count]
    have hr (B : Finset (Fin n)) : (rates p B : ℝ) =
        ((θ : ℝ) / 2) * (exposure M c hM hc p B).toReal := by
      dsimp only [rates]
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal (exposure M c hM hc p B).toReal ENNReal.toReal_nonneg]
    simp_rw [hr, show ∀ B : Finset (Fin n),
      binWeight i B * ((θ : ℝ) / 2 * (exposure M c hM hc p B).toReal) =
        ((θ : ℝ) / 2) * (binWeight i B * (exposure M c hM hc p B).toReal) by
          intro B; ring]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (sum_binExposure M c hM hc i p)
    rw [ENNReal.toReal_sum (fun B _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp B).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg i _)] at h
    exact h
  have hobs : Measurable (fun z : Observation n d => spectrumCount i z.2) :=
    (Measurable.of_discrete (f := spectrumCount i)).comp measurable_snd
  have hi : Integrable (fun z : Observation n d => spectrumCount i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (rates p) (binWeight i)
    · have hn' (marks : Finset (Fin n) → ℕ) : 0 ≤ spectrumCount i marks :=
        sum_nonneg fun B _ => mul_nonneg (binWeight_nonneg i B) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ : ℝ) / 2)).congr hmean.symm
  change (∫ z : Observation n d, spectrumCount i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT (hEt.trans_ne ENNReal.ofReal_ne_top)), hEt,
    ENNReal.toReal_ofReal (R.expectedCost_nonneg A (binReward_nonneg i) (sampleStart deme))]
  congr 1
  exact congrFun (RateChain.expectedCost_eq_inverse_transientGenerator_of_closed hA hR
    (rate_ne_zero M c hM hc) (binReward i)) ⟨sampleStart deme, start_transient hn deme⟩

noncomputable def islandGenealogy (n d : ℕ) (hd : 2 ≤ d) (m : ℝ) (hm : 0 < m) :
    RateChain (State n d) :=
  genealogy (islandM d m) (fun _ => 1) (fun a b _ => islandM_pos hd hm a b)
    (fun _ => one_pos) n

noncomputable def islandMarkedLaw {n d : ℕ} (hd : 2 ≤ d) (m : ℝ) (hm : 0 < m)
    (deme : Fin n → Fin d) (θ : ℝ≥0) : Measure (Observation n d) :=
  markedLaw (islandM d m) (fun _ => 1) (fun a b _ => islandM_pos hd hm a b)
    (fun _ => one_pos) deme θ

theorem island_mean_spectrum {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (m : ℝ) (hm : 0 < m)
    (deme : Fin n → Fin d) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n d, spectrumCount i z.2 ∂islandMarkedLaw hd m hm deme θ) =
      (θ : ℝ) / 2 *
        (((-(islandGenealogy n d hd m hm).transientGenerator (single n d))⁻¹ *ᵥ
          fun π : FinChain.Transient (single n d) => binReward i π.val)
            ⟨sampleStart deme, start_transient hn deme⟩) :=
  mean_spectrum (islandM d m) (fun _ => 1) (fun a b _ => islandM_pos hd hm a b)
    (fun _ => one_pos) hn deme θ i

theorem three_deme_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 3) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n 3, spectrumCount i z.2
      ∂islandMarkedLaw (by decide) (1 / 2) (by norm_num) deme θ) =
      (θ : ℝ) / 2 *
        (((-(islandGenealogy n 3 (by decide) (1 / 2) (by norm_num)).transientGenerator (single n 3))⁻¹ *ᵥ
          fun π : FinChain.Transient (single n 3) => binReward i π.val)
            ⟨sampleStart deme, start_transient hn deme⟩) :=
  island_mean_spectrum hn (by decide) _ (by norm_num) deme θ i

theorem two_deme_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 2) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n 2, spectrumCount i z.2
      ∂islandMarkedLaw (by decide) 1 one_pos deme θ) =
      (θ : ℝ) / 2 *
        (((-(islandGenealogy n 2 (by decide) 1 one_pos).transientGenerator (single n 2))⁻¹ *ᵥ
          fun π : FinChain.Transient (single n 2) => binReward i π.val)
            ⟨sampleStart deme, start_transient hn deme⟩) :=
  island_mean_spectrum hn (by decide) 1 one_pos deme θ i

noncomputable def frozenMigration (x β₁ β₂ : ℝ) (a _ : Fin 2) : ℝ :=
  if a = 0 then β₂ * (1 - x) / x else β₁ * x / (1 - x)

noncomputable def frozenCoal (x : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then 1 / x else 1 / (1 - x)

theorem frozenMigration_pos {x β₁ β₂ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (h₁ : 0 < β₁) (h₂ : 0 < β₂) (a b : Fin 2) : 0 < frozenMigration x β₁ β₂ a b := by
  unfold frozenMigration
  have h : 0 < 1 - x := sub_pos.mpr hx'
  split_ifs <;> positivity

theorem frozenCoal_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) (a : Fin 2) :
    0 < frozenCoal x a := by
  unfold frozenCoal
  have h : 0 < 1 - x := sub_pos.mpr hx'
  split_ifs <;> positivity

noncomputable def frozenBackgroundGenealogy (n : ℕ) {x β₁ β₂ : ℝ}
    (hx : 0 < x) (hx' : x < 1) (h₁ : 0 < β₁) (h₂ : 0 < β₂) : RateChain (State n 2) :=
  genealogy (frozenMigration x β₁ β₂) (frozenCoal x)
    (fun a b _ => frozenMigration_pos hx hx' h₁ h₂ a b) (frozenCoal_pos hx hx') n

noncomputable def frozenBackgroundMarkedLaw {n : ℕ} {x β₁ β₂ : ℝ}
    (hx : 0 < x) (hx' : x < 1) (h₁ : 0 < β₁) (h₂ : 0 < β₂)
    (background : Fin n → Fin 2) (θ : ℝ≥0) : Measure (Observation n 2) :=
  markedLaw (frozenMigration x β₁ β₂) (frozenCoal x)
    (fun a b _ => frozenMigration_pos hx hx' h₁ h₂ a b) (frozenCoal_pos hx hx') background θ

theorem frozen_background_mean_spectrum {n : ℕ} (hn : 2 ≤ n) {x β₁ β₂ : ℝ}
    (hx : 0 < x) (hx' : x < 1) (h₁ : 0 < β₁) (h₂ : 0 < β₂)
    (background : Fin n → Fin 2) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n 2, spectrumCount i z.2
      ∂frozenBackgroundMarkedLaw hx hx' h₁ h₂ background θ) =
      (θ : ℝ) / 2 *
        (((-(frozenBackgroundGenealogy n hx hx' h₁ h₂).transientGenerator (single n 2))⁻¹ *ᵥ
          fun π : FinChain.Transient (single n 2) => binReward i π.val)
            ⟨sampleStart background, start_transient hn background⟩) :=
  mean_spectrum (frozenMigration x β₁ β₂) (frozenCoal x)
    (fun a b _ => frozenMigration_pos hx hx' h₁ h₂ a b) (frozenCoal_pos hx hx') hn background θ i

end Rhone.Statistics.StructuredMarkedSpectrum
