/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.RateLumping
public import Rhone.MarkovChain.RateReach
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fundamental-matrix mean SFS for the structured finite-sample two-locus ARG

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16; durrett2008, sec. 4.6.2. -/

@[expose] public section

namespace Rhone.Statistics.StructuredTwoLocusARGSfs

open MarkovChain Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal Matrix

/-- A lineage located in one of `d` demes carrying ancestral material at two loci. -/
abbrev DemeLin (n d : ℕ) := Fin d × (Finset (Fin n) × Finset (Fin n))

/-- Finite state space of the structured two-locus ancestral recombination graph. -/
abbrev States (n d : ℕ) := Finset (DemeLin n d)

/-- Migrate lineage `p` to deme `b`. -/
def migrateL {n d : ℕ} (L : States n d) (p : DemeLin n d) (b : Fin d) : States n d :=
  insert (b, p.2) (L.erase p)

/-- Coalesce two lineages `p` and `q` in the deme of `p`. -/
def coalL {n d : ℕ} (L : States n d) (p q : DemeLin n d) : States n d :=
  insert (p.1, (p.2.1 ∪ q.2.1, p.2.2 ∪ q.2.2)) ((L.erase p).erase q)

/-- Split lineage `p` between the two loci within its current deme. -/
def recL {n d : ℕ} (L : States n d) (p : DemeLin n d) : States n d :=
  insert (p.1, (p.2.1, ∅)) (insert (p.1, (∅, p.2.2)) (L.erase p))

/-- Lineages currently carrying ancestral material at both loci. -/
def carBoth {n d : ℕ} (L : States n d) : States n d :=
  L.filter fun p => p.2.1.Nonempty ∧ p.2.2.Nonempty

/-- Stopping set: at most one ancestral lineage remains. -/
def stopped (n d : ℕ) : Finset (States n d) :=
  univ.filter fun L => L.card ≤ 1

instance (n d : ℕ) : DecidablePred (· ∉ stopped n d) :=
  fun _ => inferInstance

instance (n d : ℕ) : Fintype (FinChain.Transient (stopped n d)) :=
  inferInstance

instance (n d : ℕ) : DecidableEq (FinChain.Transient (stopped n d)) :=
  inferInstance

theorem mem_stopped {n d : ℕ} {L : States n d} : L ∈ stopped n d ↔ L.card ≤ 1 := by
  simp [stopped]

/-- Raw transition rate from `L` to `K` under migration `M`, within-deme coalescence `c`,
and recombination rate `ρ` (each both-locus lineage splits at rate `ρ / 2`). -/
noncomputable def eventRate {n d : ℕ} (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (L K : States n d) : ℝ :=
  (∑ p ∈ L, ∑ b : Fin d, if p.1 ≠ b ∧ migrateL L p b = K then M p.1 b else 0) +
  (∑ p ∈ L, ∑ q ∈ L.erase p, if p.1 = q.1 ∧ coalL L p q = K then c p.1 / 2 else 0) +
  (∑ p ∈ carBoth L, if recL L p = K then ρ / 2 else 0)

theorem eventRate_nonneg {n d : ℕ} (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (L K : States n d) : 0 ≤ eventRate M c ρ L K := by
  unfold eventRate
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine sum_nonneg fun p _ => sum_nonneg fun b _ => ?_
    split_ifs with h
    · exact hM p.1 b h.1
    · exact le_rfl
  · refine sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
    split_ifs with h
    · exact div_nonneg (hc p.1) (by norm_num)
    · exact le_rfl
  · refine sum_nonneg fun p _ => ?_
    split_ifs
    · exact div_nonneg hρ (by norm_num)
    · exact le_rfl

/-- Stopped continuous-time rate chain for the structured two-locus ARG. -/
noncomputable def stoppedChain (n d : ℕ) (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ) :
    RateChain (States n d) where
  Q L K :=
    if L ∈ stopped n d then 0
    else eventRate M c ρ L K - if L = K then ∑ K', eventRate M c ρ L K' else 0
  off_diag_nonneg := by
    intro L K hne
    split_ifs with hL
    · rfl
    · rw [sub_zero]
      exact eventRate_nonneg M c ρ hM hc hρ L K
  row_sum := by
    intro L
    by_cases hL : L ∈ stopped n d
    · simp [hL]
    · simp only [ite_eq_right hL, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sub_self]

theorem stoppedChain_absorbs (n d : ℕ) (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ) :
    (stoppedChain n d M c ρ hM hc hρ).jumpChain.IsAbsorbingSet (stopped n d) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro L hL
  simp [RateChain.rate, stoppedChain, hL]

theorem card_coalL_lt {n d : ℕ} {L : States n d} {p q : DemeLin n d}
    (hp : p ∈ L) (hq : q ∈ L.erase p) : (coalL L p q).card < L.card := by
  have h1 : 0 < (L.erase p).card := card_pos.mpr ⟨q, hq⟩
  have h2 : (L.erase p).card = L.card - 1 := card_erase_of_mem hp
  have h3 : ((L.erase p).erase q).card = (L.erase p).card - 1 := card_erase_of_mem hq
  have h4 : (coalL L p q).card ≤ ((L.erase p).erase q).card + 1 := card_insert_le _ _
  omega

theorem migrateL_ne {n d : ℕ} {L : States n d} {p : DemeLin n d} {b : Fin d}
    (hp : p ∈ L) (hpb : p.1 ≠ b) : L ≠ migrateL L p b := by
  intro heq
  have hmem : p ∈ migrateL L p b := heq ▸ hp
  rcases mem_insert.mp hmem with h1 | h2
  · exact hpb (congrArg Prod.fst h1)
  · exact (mem_erase.mp h2).1 rfl

theorem stoppedChain_adj_coal {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ)
    {L : States n d} {p q : DemeLin n d}
    (hp : p ∈ L) (hq : q ∈ L.erase p) (hdeme : p.1 = q.1) :
    (stoppedChain n d M c ρ (fun a b h => (hM a b h).le) (fun a => (hc a).le) hρ).Adj
      L (coalL L p q) := by
  have hlt := card_coalL_lt hp hq
  have hne : L ≠ coalL L p q := fun h => hlt.ne (congrArg Finset.card h).symm
  have hL : L ∉ stopped n d := by
    rw [mem_stopped, not_le]
    exact one_lt_card_iff.mpr ⟨p, q, hp, mem_of_mem_erase hq, (ne_of_mem_erase hq).symm⟩
  refine ⟨hne, ?_⟩
  change 0 < if L ∈ stopped n d then 0
    else eventRate M c ρ L (coalL L p q) - if L = coalL L p q then _ else 0
  rw [ite_eq_right hL, ite_eq_right hne, sub_zero]
  unfold eventRate
  have h1 : 0 ≤ ∑ a ∈ L, ∑ b : Fin d,
      if a.1 ≠ b ∧ migrateL L a b = coalL L p q then M a.1 b else 0 :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => by
      split_ifs with h
      · exact (hM a.1 b h.1).le
      · exact le_rfl
  have h3 : 0 ≤ ∑ a ∈ carBoth L, if recL L a = coalL L p q then ρ / 2 else 0 :=
    sum_nonneg fun a _ => by split_ifs <;> positivity
  have h2 : c p.1 / 2 ≤ ∑ a ∈ L, ∑ b ∈ L.erase a,
      if a.1 = b.1 ∧ coalL L a b = coalL L p q then c a.1 / 2 else 0 := by
    have hnn (a b : DemeLin n d) :
        0 ≤ if a.1 = b.1 ∧ coalL L a b = coalL L p q then c a.1 / 2 else 0 := by
      split_ifs
      · exact div_nonneg (hc a.1).le (by norm_num)
      · exact le_rfl
    have hin : c p.1 / 2 ≤ ∑ b ∈ L.erase p,
        if p.1 = b.1 ∧ coalL L p b = coalL L p q then c p.1 / 2 else 0 := by
      have h := single_le_sum (fun b _ => hnn p b) hq
      simpa [hdeme] using h
    exact hin.trans (single_le_sum (fun a _ => sum_nonneg fun b _ => hnn a b) hp)
  have hcp : 0 < c p.1 / 2 := div_pos (hc p.1) (by norm_num)
  linarith

theorem stoppedChain_adj_migrate {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ)
    {L : States n d} (hL : L ∉ stopped n d) {p : DemeLin n d} {b : Fin d}
    (hp : p ∈ L) (hpb : p.1 ≠ b) :
    (stoppedChain n d M c ρ (fun a b h => (hM a b h).le) (fun a => (hc a).le) hρ).Adj
      L (migrateL L p b) := by
  have hne : L ≠ migrateL L p b := migrateL_ne hp hpb
  refine ⟨hne, ?_⟩
  change 0 < if L ∈ stopped n d then 0
    else eventRate M c ρ L (migrateL L p b) - if L = migrateL L p b then _ else 0
  rw [ite_eq_right hL, ite_eq_right hne, sub_zero]
  unfold eventRate
  have h2 : 0 ≤ ∑ a ∈ L, ∑ q ∈ L.erase a,
      if a.1 = q.1 ∧ coalL L a q = migrateL L p b then c a.1 / 2 else 0 :=
    sum_nonneg fun a _ => sum_nonneg fun q _ => by
      split_ifs
      · exact div_nonneg (hc a.1).le (by norm_num)
      · exact le_rfl
  have h3 : 0 ≤ ∑ a ∈ carBoth L, if recL L a = migrateL L p b then ρ / 2 else 0 :=
    sum_nonneg fun a _ => by split_ifs <;> positivity
  have h1 : M p.1 b ≤ ∑ a ∈ L, ∑ b' : Fin d,
      if a.1 ≠ b' ∧ migrateL L a b' = migrateL L p b then M a.1 b' else 0 := by
    have hnn (a : DemeLin n d) (b' : Fin d) :
        0 ≤ if a.1 ≠ b' ∧ migrateL L a b' = migrateL L p b then M a.1 b' else 0 := by
      split_ifs with h
      · exact (hM a.1 b' h.1).le
      · exact le_rfl
    have hin : M p.1 b ≤ ∑ b' : Fin d,
        if p.1 ≠ b' ∧ migrateL L p b' = migrateL L p b then M p.1 b' else 0 := by
      have h := single_le_sum (fun b' _ => hnn p b') (mem_univ b)
      simpa [hpb] using h
    exact hin.trans (single_le_sum (fun a _ => sum_nonneg fun b' _ => hnn a b') hp)
  have hmp : 0 < M p.1 b := hM p.1 b hpb
  linarith

theorem stoppedChain_reaches (n d : ℕ) (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ) :
    (stoppedChain n d M c ρ (fun a b h => (hM a b h).le) (fun a => (hc a).le) hρ).jumpChain.Reaches
      (stopped n d) := by
  apply RateChain.reaches_of_reflTransGen
  intro L
  induction hm : L.card using Nat.strong_induction_on generalizing L with
  | h m ih =>
    by_cases hL : L ∈ stopped n d
    · exact ⟨L, hL, .refl⟩
    · have hgt : 1 < L.card := lt_of_not_ge fun h => hL (mem_stopped.mpr h)
      obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hgt
      by_cases hdeme : p.1 = q.1
      · have hqe : q ∈ L.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
        have hlt := card_coalL_lt hp hqe
        obtain ⟨K, hK, hpath⟩ := ih _ (hm ▸ hlt) (coalL L p q) rfl
        exact ⟨K, hK, (Relation.ReflTransGen.single
          (stoppedChain_adj_coal hM hc hρ hp hqe hdeme)).trans hpath⟩
      · let L' := migrateL L q p.1
        have hadj1 := stoppedChain_adj_migrate hM hc hρ hL hq (Ne.symm hdeme)
        by_cases hcol : (p.1, q.2) ∈ L
        · have hne_q : (p.1, q.2) ≠ q := fun h => by
            have h1 := congrArg Prod.fst h
            exact hdeme h1
          have hmem_er : (p.1, q.2) ∈ L.erase q := mem_erase.mpr ⟨hne_q, hcol⟩
          have hL'eq : L' = L.erase q := insert_eq_of_mem hmem_er
          have hlt : L'.card < L.card := by
            rw [hL'eq, card_erase_of_mem hq]
            omega
          obtain ⟨K, hK, hpath⟩ := ih _ (hm ▸ hlt) L' rfl
          exact ⟨K, hK, (Relation.ReflTransGen.single hadj1).trans hpath⟩
        · have hnot_er : (p.1, q.2) ∉ L.erase q := fun h => hcol (mem_of_mem_erase h)
          have hcard' : L'.card = L.card := by
            dsimp [L', migrateL]
            rw [card_insert_of_notMem hnot_er, card_erase_of_mem hq]
            omega
          have hp' : p ∈ L' := mem_insert_of_mem (mem_erase.mpr ⟨hpq, hp⟩)
          have hq' : (p.1, q.2) ∈ L' := mem_insert_self _ _
          have hneq' : (p.1, q.2) ≠ p := fun h => hcol (h ▸ hp)
          have hqe' : (p.1, q.2) ∈ L'.erase p := mem_erase.mpr ⟨hneq', hq'⟩
          have hadj2 := stoppedChain_adj_coal hM hc hρ hp' hqe' rfl
          have hlt : (coalL L' p (p.1, q.2)).card < L.card := by
            rw [← hcard']
            exact card_coalL_lt hp' hqe'
          obtain ⟨K, hK, hpath⟩ := ih _ (hm ▸ hlt) (coalL L' p (p.1, q.2)) rfl
          exact ⟨K, hK, (Relation.ReflTransGen.single hadj1).trans
            ((Relation.ReflTransGen.single hadj2).trans hpath)⟩

theorem stoppedChain_rate_pos {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ)
    {L : States n d} (hL : L ∉ stopped n d) :
    0 < (stoppedChain n d M c ρ (fun a b h => (hM a b h).le) (fun a => (hc a).le) hρ).rate L := by
  have hgt : 1 < L.card := lt_of_not_ge fun h => hL (mem_stopped.mpr h)
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hgt
  by_cases hdeme : p.1 = q.1
  · exact RateChain.rate_pos_of_adj
      (stoppedChain_adj_coal hM hc hρ hp (mem_erase.mpr ⟨hpq.symm, hq⟩) hdeme)
  · exact RateChain.rate_pos_of_adj
      (stoppedChain_adj_migrate hM hc hρ hL hq (Ne.symm hdeme))

/-- Proper nonempty clades of a sample of size `n`. -/
abbrev ProperClade (n : ℕ) :=
  (Finset.univ.filter (fun c : Finset (Fin n) => c.Nonempty ∧ c ≠ Finset.univ) :
    Finset (Finset (Fin n)))

/-- Pair of locus index (`0` or `1`) and proper clade. -/
abbrev MarkerClade (n : ℕ) := Fin 2 × ProperClade n

/-- Ancestral material sets currently carried at locus `l`. -/
def localParts {n d : ℕ} (l : Fin 2) (L : States n d) : Finset (Finset (Fin n)) :=
  (L.image fun p => if l = 0 then p.2.1 else p.2.2).filter Finset.Nonempty

/-- Indicator reward that clade `s.2` is carried at locus `s.1` in state `L`. -/
def cladeReward {n d : ℕ} (s : MarkerClade n) (L : States n d) : ℝ :=
  if s.2.val ∈ localParts s.1 L then 1 else 0

theorem cladeReward_nonneg {n d : ℕ} (s : MarkerClade n) (L : States n d) :
    0 ≤ cladeReward s L := by
  unfold cladeReward
  split_ifs <;> norm_num

def binWeight {n : ℕ} (l : Fin 2) (i : ℕ) (s : MarkerClade n) : ℝ :=
  if s.1 = l ∧ s.2.val.card = i then 1 else 0

theorem binWeight_nonneg {n : ℕ} (l : Fin 2) (i : ℕ) (s : MarkerClade n) :
    0 ≤ binWeight l i s := by
  unfold binWeight
  split_ifs <;> norm_num

/-- Number of ancestral branches at locus `l` subtending exactly `i` sampled descendants. -/
def binReward {n d : ℕ} (l : Fin 2) (i : ℕ) (L : States n d) : ℝ :=
  ∑ s : MarkerClade n, binWeight l i s * cladeReward s L

theorem binReward_nonneg {n d : ℕ} (l : Fin 2) (i : ℕ) (L : States n d) :
    0 ≤ binReward l i L :=
  sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (cladeReward_nonneg s L)

theorem binReward_eq_card {n d : ℕ} (l : Fin 2) (i : ℕ) (L : States n d) :
    binReward l i L =
      ((univ.filter fun s : MarkerClade n =>
        s.1 = l ∧ s.2.val.card = i ∧ s.2.val ∈ localParts s.1 L).card : ℝ) := by
  classical
  rw [binReward, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  unfold binWeight cladeReward
  by_cases h : s.1 = l ∧ s.2.val.card = i <;>
    by_cases h' : s.2.val ∈ localParts s.1 L <;> simp [h, h']

abbrev Path (n d : ℕ) := (ℕ → States n d) × (ℕ → ℝ)

noncomputable def exposure {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (s : MarkerClade n) (p : Path n d) : ℝ≥0∞ :=
  (stoppedChain n d M c ρ hM hc hρ).costBefore (stopped n d) (cladeReward s) p

theorem sum_binExposure {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (l : Fin 2) (i : ℕ) (p : Path n d) :
    (∑ s : MarkerClade n, ENNReal.ofReal (binWeight l i s) * exposure hM hc hρ s p) =
      (stoppedChain n d M c ρ hM hc hρ).costBefore (stopped n d) (binReward l i) p := by
  classical
  let R := stoppedChain n d M c ρ hM hc hρ
  let A := stopped n d
  let f (s : MarkerClade n) (k : ℕ) :=
    ENNReal.ofReal (binWeight l i s) *
      (if p.1 k ∈ A then 0 else ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k))
  calc
    _ = ∑' s : MarkerClade n, ∑' k : ℕ, f s k := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro s _
      exact ENNReal.tsum_mul_left.symm
    _ = ∑' k : ℕ, ∑' s : MarkerClade n, f s k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ s, f s k) =
        if p.1 k ∈ A then 0 else ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k)
      by_cases ht : p.1 k ∈ A
      · simp [f, ht]
      · by_cases hh : 0 ≤ R.holdTime p k
        · simp only [f, ht, ite_false]
          simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg l i _)]
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, binReward]
          · exact fun s _ => mul_nonneg (binWeight_nonneg l i s)
              (mul_nonneg (cladeReward_nonneg s _) hh)
        · have hs (s : MarkerClade n) :
              ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (cladeReward_nonneg s _) (le_of_not_ge hh))
          have hb : ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (binReward_nonneg l i _) (le_of_not_ge hh))
          simp [f, ht, hs, hb]

noncomputable def markKernel (n d : ℕ) {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) : Kernel (Path n d) (MarkerClade n → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerClade n) 1).comap
    (fun p s => (θ s.1 : ℝ) / 2 * (exposure hM hc hρ s p).toReal)
    (measurable_pi_iff.mpr fun s =>
      ((stoppedChain n d M c ρ hM hc hρ).measurable_costBefore (stopped n d)
        (cladeReward s)).ennreal_toReal.const_mul _)

instance (n d : ℕ) {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) : IsMarkovKernel (markKernel n d hM hc hρ θ) := by
  unfold markKernel
  infer_instance

noncomputable def markedLaw {n d : ℕ} {M : Fin d → Fin d → ℝ} {c : Fin d → ℝ} {ρ : ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (hc : ∀ a, 0 ≤ c a) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (x : States n d) : Measure (Path n d × (MarkerClade n → ℕ)) :=
  (stoppedChain n d M c ρ hM hc hρ).jumpHoldLaw x ⊗ₘ markKernel n d hM hc hρ θ

abbrev Site {n : ℕ} (counts : MarkerClade n → ℕ) := (s : MarkerClade n) × Fin (counts s)

def alleleAt {n : ℕ} {counts : MarkerClade n → ℕ} (site : Site counts) (j : Fin n) : Bool :=
  decide (j ∈ site.1.2.val)

noncomputable def binCount {n : ℕ} (l : Fin 2) (i : ℕ) (counts : MarkerClade n → ℕ) : ℝ :=
  ∑ s : MarkerClade n, binWeight l i s * (counts s : ℝ)

theorem binCount_eq_siteSum {n : ℕ} (l : Fin 2) (i : ℕ) (counts : MarkerClade n → ℕ) :
    binCount l i counts = ∑ site : Site counts,
      if site.1.1 = l ∧ (univ.filter fun j : Fin n => alleleAt site j = true).card = i
      then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold binCount
  apply sum_congr rfl
  intro s _
  have he (k : Fin (counts s)) :
      (univ.filter fun j : Fin n => alleleAt (⟨s, k⟩ : Site counts) j = true) = s.2.val := by
    ext j
    simp [alleleAt]
  simp_rw [he]
  by_cases h : s.1 = l ∧ s.2.val.card = i <;> simp [binWeight, h]

/-- Initial configuration assigning sample `j` to `deme j` with both loci linked. -/
def startState {n d : ℕ} (deme : Fin n → Fin d) : States n d :=
  univ.image fun j : Fin n => (deme j, ({j}, {j}))

theorem startState_transient {n d : ℕ} (hn : 2 ≤ n) (deme : Fin n → Fin d) :
    startState deme ∉ stopped n d := by
  have hcard : (startState deme).card = n := by
    unfold startState
    rw [card_image_of_injective]
    · simp
    · intro i j h
      exact singleton_inj.mp (congrArg (fun p : DemeLin n d => p.2.1) h)
  rw [mem_stopped, hcard]
  omega

/-- General Hobolth-Siri-Jegousse-Bladt fundamental-matrix SFS identity for the structured
finite-sample two-locus ARG. Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8). -/
theorem mean_binCount_eq_inverse {n d : ℕ} (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) (x : FinChain.Transient (stopped n d)) :
    let hM' := fun a b h => (hM a b h).le
    let hc' := fun a => (hc a).le
    (∫ z, binCount l i z.2 ∂markedLaw hM' hc' hρ θ x.val) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n d M c ρ hM' hc' hρ).transientGenerator (stopped n d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n d) => binReward l i y.val) x) := by
  classical
  let hM' := fun a b h => (hM a b h).le
  let hc' := fun a => (hc a).le
  let R := stoppedChain n d M c ρ hM' hc' hρ
  let A := stopped n d
  let μ := R.jumpHoldLaw x
  let K := markKernel n d hM' hc' hρ θ
  let T := R.costBefore A (binReward l i)
  have hA := stoppedChain_absorbs n d M c ρ hM' hc' hρ
  have hR := stoppedChain_reaches n d M c ρ hM hc hρ
  have hpos (s : States n d) (hs : s ∉ A) : R.rate s ≠ 0 :=
    (stoppedChain_rate_pos hM hc hρ hs).ne'
  have hT : Measurable T := R.measurable_costBefore A (binReward l i)
  have hEt : (∫⁻ p, T p ∂μ) = ENNReal.ofReal (R.expectedCost A (binReward l i) x) :=
    RateChain.lintegral_costBefore hA hR (binReward_nonneg l i) x
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable (hEt.trans_ne ENNReal.ofReal_ne_top)
  have hfin : ∀ᵐ p ∂μ, ∀ s : MarkerClade n, exposure hM' hc' hρ s p < ⊤ := by
    rw [ae_all_iff]
    intro s
    apply ae_lt_top (R.measurable_costBefore A (cladeReward s))
    dsimp [exposure]
    rw [RateChain.lintegral_costBefore hA hR (cladeReward_nonneg s) x]
    exact ENNReal.ofReal_ne_top
  let rates (p : Path n d) (s : MarkerClade n) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (exposure hM' hc' hρ s p).toReal)
  have hk (p : Path n d) : K p = Measure.pi (fun s => poissonMeasure (1 * rates p s)) := rfl
  have hmean : (fun p => ∫ counts, binCount l i counts ∂K p) =ᵐ[μ]
      (fun p => ((θ l : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold binCount
    rw [pi_poisson_integral_weighted_count]
    simp only [one_mul]
    have hr (s : MarkerClade n) : (rates p s : ℝ) =
        ((θ s.1 : ℝ) / 2) * (exposure hM' hc' hρ s p).toReal :=
      Real.coe_toNNReal _ (by positivity)
    simp_rw [hr]
    have hs (s : MarkerClade n) :
        binWeight l i s * ((θ s.1 : ℝ) / 2 * (exposure hM' hc' hρ s p).toReal) =
          ((θ l : ℝ) / 2) * (binWeight l i s * (exposure hM' hc' hρ s p).toReal) := by
      by_cases hh : s.1 = l ∧ s.2.val.card = i <;> simp [binWeight, hh]
    simp_rw [hs, ← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (sum_binExposure hM' hc' hρ l i p)
    rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp s).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg l i _)] at h
    exact h
  have hobs : Measurable (fun z : Path n d × (MarkerClade n → ℕ) => binCount l i z.2) :=
    (Measurable.of_discrete (f := binCount l i)).comp measurable_snd
  have hi : Integrable (fun z => binCount l i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (binWeight l i)
    · have hn' (counts : MarkerClade n → ℕ) : 0 ≤ binCount l i counts :=
        sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ l : ℝ) / 2)).congr hmean.symm
  change (∫ z, binCount l i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT (hEt.trans_ne ENNReal.ofReal_ne_top)), hEt,
    ENNReal.toReal_ofReal (R.expectedCost_nonneg A (binReward_nonneg l i) x)]
  congr 1
  exact congrFun (RateChain.expectedCost_eq_inverse_transientGenerator hA hR hpos (binReward l i)) x

/-- Expected per-locus unfolded SFS starting from any sample deme assignment `deme`. -/
theorem mean_startState_binCount {n d : ℕ} (hn : 2 ≤ n)
    (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (ρ : ℝ)
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a) (hρ : 0 ≤ ρ)
    (deme : Fin n → Fin d) (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    let hM' := fun a b h => (hM a b h).le
    let hc' := fun a => (hc a).le
    (∫ z, binCount l i z.2 ∂markedLaw hM' hc' hρ θ (startState deme)) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n d M c ρ hM' hc' hρ).transientGenerator (stopped n d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n d) => binReward l i y.val)
            ⟨startState deme, startState_transient hn deme⟩) :=
  mean_binCount_eq_inverse M c ρ hM hc hρ θ l i ⟨startState deme, startState_transient hn deme⟩

/-- Symmetric `d`-deme island migration rate `m / (d - 1)` per destination deme. -/
noncomputable def islandMig (d : ℕ) (m : ℝ) (_ _ : Fin d) : ℝ :=
  m / (d - 1 : ℕ)

theorem islandMig_pos {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) (a b : Fin d) :
    0 < islandMig d m a b := by
  unfold islandMig
  exact div_pos hm (by exact_mod_cast (show 0 < d - 1 by omega))

/-- Two-deme island two-locus ARG specialization (`d = 2, m = 1, c = 1, ρ = 1`).
Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16. -/
theorem two_deme_island_multilocus_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 2) (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    let hM : ∀ a b : Fin 2, a ≠ b → 0 < islandMig 2 1 a b :=
      fun a b _ => islandMig_pos (by decide) one_pos a b
    let hM' := fun a b h => (hM a b h).le
    let hc' : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    (∫ z, binCount l i z.2 ∂markedLaw hM' hc' zero_le_one θ (startState deme)) =
      (θ l : ℝ) / 2 *
        (((-(stoppedChain n 2 (islandMig 2 1) (fun _ => 1) 1 hM' hc' zero_le_one).transientGenerator
            (stopped n 2))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 2) => binReward l i y.val)
            ⟨startState deme, startState_transient hn deme⟩) :=
  mean_startState_binCount hn (islandMig 2 1) (fun _ => 1) 1
    (fun a b _ => islandMig_pos (by decide) one_pos a b) (fun _ => one_pos) zero_le_one deme θ l i

end Rhone.Statistics.StructuredTwoLocusARGSfs
