/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.WrightFisherMoran.WrightFisherFiniteNotEwens
public import Rhone.MarkovChain.PerronFrobenius.PrimitiveMatrixEigenlaw
public import Rhone.MarkovChain.Lumping
public import Rhone.MarkovChain.StationaryLaw

/-! # A finite haploid Wright–Fisher joint haplotype counterexample -/

@[expose] public section
namespace Rhone.Coalescent.WrightFisherTwoLocusEwens

open Finset Matrix Rhone.MarkovChain WrightFisherFiniteEwens CanningsFiniteEwens

abbrev State := PartitionCode × PartitionCode
abbrev Orbit := Fin 7
abbrev Categories := Fin 4 × Fin 4
abbrev ParentChoice := Copy × Copy
abbrev Mutations := Bool × Bool
abbrev GenerationCategories := Categories × Categories × Categories

/-- With a half-probability redraw, the mass of ordered parents is (4/18)
when the same parent is selected and (1/18) otherwise. -/
def parentCount (p : ParentChoice) : ℕ := if p.1 = p.2 then 4 else 1

def mutationCount (flag : Bool) : ℕ := if flag then 1 else 9

theorem parentMass_eq_redraw (p : ParentChoice) :
    (parentCount p : ℝ) / 18 = (1 / 3 : ℝ) *
      ((1 - 1 / 2) * (if p.1 = p.2 then 1 else 0) + (1 / 2) * (1 / 3)) := by
  by_cases h : p.1 = p.2 <;> norm_num [parentCount, h]

theorem mutationMass_eq (m : Bool) :
    (mutationCount m : ℝ) / 10 = if m then 1 / 10 else 9 / 10 := by
  cases m <;> norm_num [mutationCount]

def category (p : PartitionCode) (parent : Copy) (flag : Bool) : Fin 4 :=
  if flag then 3 else (representative p parent).castSucc

def categoriesOfBirth (s : State) (p : ParentChoice) (m : Mutations) : Categories :=
  (category s.1 p.1 m.1, category s.2 p.2 m.2)

/-- Aggregate the actual uniform first-locus parent and retained or redrawn
second-locus parent, followed by independent one-in-ten mutation flags. -/
def childCount (s : State) (c : Categories) : ℕ :=
  ∑ p : ParentChoice, ∑ m : Mutations,
    if categoriesOfBirth s p m = c then parentCount p * mutationCount m.1 * mutationCount m.2 else 0

theorem childCount_sum (s : State) : ∑ c : Categories, childCount s c = 1800 := by
  unfold childCount
  rw [sum_comm]
  have h (p : ParentChoice) : (∑ c : Categories, ∑ m : Mutations,
      if categoriesOfBirth s p m = c then
        parentCount p * mutationCount m.1 * mutationCount m.2 else 0)
      = ∑ m : Mutations, parentCount p * mutationCount m.1 * mutationCount m.2 := by
    rw [sum_comm]
    simp
  simp_rw [h]
  decide

/-- Category three is a fresh mutation. Assign each such label the position
of the offspring, separately at either locus. -/
def decoded (c : Fin 4) (i : Copy) : ℕ := if c = 3 then 3 + i.val else c.val

def labelledUpdate (e : GenerationCategories) : State :=
  let a : Copy → Categories := ![e.1, e.2.1, e.2.2]
  (partitionCode (fun i => decoded (a i).1 i), partitionCode (fun i => decoded (a i).2 i))

/-- Category probabilities depend on the old state; the three physical
children are independent draws from the same category law. -/
def generationCount (s : State) (e : GenerationCategories) : ℕ :=
  childCount s e.1 * childCount s e.2.1 * childCount s e.2.2

theorem generationCount_sum (s : State) :
    ∑ e : GenerationCategories, generationCount s e = 5832000000 := by
  have hs := childCount_sum s
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_prod_type, generationCount, mul_assoc, ← mul_sum, ← sum_mul, hs]
  norm_num

def physicalCount (s t : State) : ℕ :=
  ∑ e : GenerationCategories, if labelledUpdate e = t then generationCount s e else 0

noncomputable def physicalChain : FinChain State where
  P s t := (physicalCount s t : ℝ) / 5832000000
  nonneg _ _ := by positivity
  row_sum s := by
    have h : ∑ t : State, physicalCount s t = 5832000000 := by
      unfold physicalCount
      rw [sum_comm]
      simpa using generationCount_sum s
    change (∑ t : State, (physicalCount s t : ℝ) / 5832000000) = 1
    rw [← sum_div, ← Nat.cast_sum, h]
    norm_num

/-- Simultaneous position permutations and interchange of the loci leave
seven joint shapes. Codes one to three are the three distinct pair shapes. -/
def orbit (s : State) : Orbit :=
  let a := min s.1.val s.2.val
  let b := max s.1.val s.2.val
  if a = 0 then
    if b = 0 then 0 else if b = 4 then 2 else 1
  else if a = 4 then 6 else if b = 4 then 5 else if a = b then 3 else 4

def orbitRepresentative (b : Orbit) : State :=
  ![(0, 0), (0, 1), (0, 4), (1, 1), (1, 2), (1, 4), (4, 4)] b

theorem orbitRepresentative_rightInverse (b : Orbit) : orbit (orbitRepresentative b) = b := by
  fin_cases b <;> decide

/-- The count of physical child triples in an orbit. Kept as an exact
nonnegative integer before the common denominator is applied. -/
def orbitCount (s : State) (b : Orbit) : ℕ :=
  ∑ e : GenerationCategories, if orbit (labelledUpdate e) = b then generationCount s e else 0



private def childTable : Array (Array ℕ) := #[
  #[1458, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 18],
  #[972, 0, 486, 162, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 54, 18],
  #[972, 486, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 108, 54, 0, 18],
  #[486, 972, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 54, 108, 0, 18],
  #[486, 486, 486, 162, 0, 0, 0, 0, 0, 0, 0, 0, 54, 54, 54, 18],
  #[972, 0, 0, 108, 0, 0, 0, 0, 486, 0, 0, 54, 162, 0, 0, 18],
  #[810, 0, 162, 108, 0, 0, 0, 0, 162, 0, 324, 54, 108, 0, 54, 18],
  #[567, 405, 0, 108, 0, 0, 0, 0, 405, 81, 0, 54, 108, 54, 0, 18],
  #[405, 567, 0, 108, 0, 0, 0, 0, 81, 405, 0, 54, 54, 108, 0, 18],
  #[405, 405, 162, 108, 0, 0, 0, 0, 81, 81, 324, 54, 54, 54, 54, 18],
  #[972, 0, 0, 108, 486, 0, 0, 54, 0, 0, 0, 0, 162, 0, 0, 18],
  #[567, 0, 405, 108, 405, 0, 81, 54, 0, 0, 0, 0, 108, 0, 54, 18],
  #[810, 162, 0, 108, 162, 324, 0, 54, 0, 0, 0, 0, 108, 54, 0, 18],
  #[405, 567, 0, 108, 81, 405, 0, 54, 0, 0, 0, 0, 54, 108, 0, 18],
  #[405, 162, 405, 108, 81, 324, 81, 54, 0, 0, 0, 0, 54, 54, 54, 18],
  #[486, 0, 0, 54, 972, 0, 0, 108, 0, 0, 0, 0, 162, 0, 0, 18],
  #[405, 0, 81, 54, 567, 0, 405, 108, 0, 0, 0, 0, 108, 0, 54, 18],
  #[405, 81, 0, 54, 567, 405, 0, 108, 0, 0, 0, 0, 108, 54, 0, 18],
  #[324, 162, 0, 54, 162, 810, 0, 108, 0, 0, 0, 0, 54, 108, 0, 18],
  #[324, 81, 81, 54, 162, 405, 405, 108, 0, 0, 0, 0, 54, 54, 54, 18],
  #[486, 0, 0, 54, 486, 0, 0, 54, 486, 0, 0, 54, 162, 0, 0, 18],
  #[405, 0, 81, 54, 405, 0, 81, 54, 162, 0, 324, 54, 108, 0, 54, 18],
  #[405, 81, 0, 54, 162, 324, 0, 54, 405, 81, 0, 54, 108, 54, 0, 18],
  #[324, 162, 0, 54, 81, 405, 0, 54, 81, 405, 0, 54, 54, 108, 0, 18],
  #[324, 81, 81, 54, 81, 324, 81, 54, 81, 81, 324, 54, 54, 54, 54, 18]]

private def childCached (s : State) (c : Categories) : ℕ :=
  (childTable.getD (s.1.val * 5 + s.2.val) #[]).getD (c.1.val * 4 + c.2.val) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem childCount_eq_cached (s : State) (c : Categories) :
    childCount s c = childCached s c := by
  revert s c
  decide +kernel

def orbitTable (s t : Orbit) : ℕ :=
  ![![3099363912, 2066242608, 238085568, 114791256, 229582512, 79361856, 4572288],
    ![1033121304, 2984572656, 617888736, 293355432, 586710864, 294142752, 22208256],
    ![344373768, 2525407632, 1509764832, 267846264, 535692528, 591434784, 57480192],
    ![573956280, 1403004240, 283435200, 1268372520, 1119569040, 1064456640, 119206080],
    ![315675954, 1804773636, 398226456, 791138502, 1440559404, 975174552, 106451496],
    ![172186884, 1071385056, 473809176, 962971092, 1075636584, 1779815592, 296195616],
    ![105225318, 516560652, 217772712, 1080950994, 886443588, 2162138184, 862908552]] s t

private def orbitCached (s : State) (b : Orbit) : ℕ :=
  ∑ e : GenerationCategories, if orbit (labelledUpdate e) = b then
    childCached s e.1 * childCached s e.2.1 * childCached s e.2.2 else 0

private theorem orbitCount_eq_cached (s : State) (b : Orbit) :
    orbitCount s b = orbitCached s b := by
  simp only [orbitCount, orbitCached, generationCount, childCount_eq_cached]

private theorem orbitTable_sum (a : Orbit) : (∑ b : Orbit, orbitTable a b) = 5832000000 := by
  fin_cases a <;> decide

private theorem orbitTable_pos (a b : Orbit) : 0 < orbitTable a b := by
  revert a b
  decide

/-- The exact seven-state probability table, after forgetting simultaneous
copy names and the order of the loci. -/
noncomputable def orbitChain : FinChain Orbit where
  P a b := (orbitTable a b : ℝ) / 5832000000
  nonneg _ _ := by positivity
  row_sum a := by
    rw [← sum_div, ← Nat.cast_sum, orbitTable_sum]
    norm_num

theorem physical_projection_count (s : State) (b : Orbit) :
    ∑ t with orbit t = b, physicalCount s t = orbitCount s b := by
  unfold physicalCount orbitCount
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : orbit (labelledUpdate e) = b <;> simp [h]

theorem physical_lumps_table_of_counts
    (h : ∀ s b, orbitCount s b = orbitTable (orbit s) b) :
    physicalChain.Lumps orbit orbitChain := by
  intro s b
  change ∑ t with orbit t = b, (physicalCount s t : ℝ) / 5832000000 = _
  rw [← sum_div, ← Nat.cast_sum, physical_projection_count, h]
  rfl

/-- Rational orbit equilibrium, certified directly from the exact table. -/
noncomputable def orbitEquilibrium (b : Orbit) : ℝ :=
  ![84158614620165877005933, 165506276650727837405025, 40619428456200912550845,
    35053855331508469120896, 52519173245071639124634, 44591839034158810763028,
    5911040381130067127582] b / 428360227718963613097943

theorem orbitEquilibrium_nonneg (b : Orbit) : 0 ≤ orbitEquilibrium b := by
  fin_cases b <;> norm_num [orbitEquilibrium]

theorem orbitEquilibrium_sum : ∑ b : Orbit, orbitEquilibrium b = 1 := by
  norm_num [orbitEquilibrium, Fin.sum_univ_succ]

theorem orbitEquilibrium_stationary :
    orbitEquilibrium ᵥ* orbitChain.P = orbitEquilibrium := by
  funext b
  rw [Matrix.vecMul, dotProduct]
  change (∑ a, orbitEquilibrium a * ((orbitTable a b : ℝ) / 5832000000)) = _
  fin_cases b <;> norm_num [orbitEquilibrium, orbitTable, Fin.sum_univ_succ]

noncomputable def pushOrbit (mass : State → ℝ) (b : Orbit) : ℝ :=
  ∑ s with orbit s = b, mass s

private theorem pushOrbit_mul (mass : State → ℝ) (f : Orbit → ℝ) :
    ∑ b, pushOrbit mass b * f b = ∑ s, mass s * f (orbit s) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise univ orbit fun s => mass s * f (orbit s))
  apply sum_congr rfl
  intro b _
  rw [pushOrbit, sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [(mem_filter.mp hs).2]

theorem stationary_projection_eq (hL : physicalChain.Lumps orbit orbitChain)
    (mass : State → ℝ) (hpos : ∀ s, 0 ≤ mass s) (hsum : ∑ s, mass s = 1)
    (hstat : mass ᵥ* physicalChain.P = mass) : pushOrbit mass = orbitEquilibrium := by
  have hstat' : pushOrbit mass ᵥ* orbitChain.P = pushOrbit mass := by
    funext b
    rw [Matrix.vecMul, dotProduct, pushOrbit_mul]
    simp_rw [← hL _ _]
    simp_rw [mul_sum]
    rw [sum_comm]
    change (∑ t with orbit t = b, (mass ᵥ* physicalChain.P) t) = pushOrbit mass b
    rw [hstat]
    rfl
  have hmass : ∑ b, pushOrbit mass b = 1 := by
    have hsum' : (∑ b, pushOrbit mass b) = ∑ s, mass s := by
      simpa only [mul_one] using pushOrbit_mul mass (fun _ => 1)
    exact hsum'.trans hsum
  apply Rhone.MarkovChain.stationary_unique_of_positive_power orbitChain.P 1
  · intro a b
    rw [pow_one]
    change 0 < (orbitTable a b : ℝ) / 5832000000
    exact div_pos (by exact_mod_cast orbitTable_pos a b) (by norm_num)
  · exact fun b => sum_nonneg fun s _ => hpos s
  · exact orbitEquilibrium_nonneg
  · exact hmass
  · exact orbitEquilibrium_sum
  · exact hstat'
  · exact orbitEquilibrium_stationary

/-- Agreement for a uniform ordered pair of different physical offspring. -/
def jointPairCount (s : State) : ℕ :=
  ∑ ab : Copy × Copy, if ab.1 ≠ ab.2 ∧
    representative s.1 ab.1 = representative s.1 ab.2 ∧
    representative s.2 ab.1 = representative s.2 ab.2 then 1 else 0

def orbitPairCount (b : Orbit) : ℕ := ![6, 2, 0, 2, 0, 0, 0] b

theorem jointPairCount_eq (s : State) : jointPairCount s = orbitPairCount (orbit s) := by
  revert s
  decide +kernel

theorem jointTriple_eq (s : State) : (s.1 = 0 ∧ s.2 = 0) ↔ orbit s = 0 := by
  revert s
  decide +kernel

noncomputable def stationaryPair (mass : State → ℝ) : ℝ :=
  ∑ s, mass s * ((jointPairCount s : ℝ) / 6)

noncomputable def stationaryTriple (mass : State → ℝ) : ℝ :=
  ∑ s, mass s * if s.1 = 0 ∧ s.2 = 0 then 1 else 0

theorem stationaryPair_exact (mass : State → ℝ) (h : pushOrbit mass = orbitEquilibrium) :
    stationaryPair mass = 1043898840 / 2961120763 := by
  unfold stationaryPair
  simp_rw [jointPairCount_eq]
  rw [← pushOrbit_mul mass (fun b => (orbitPairCount b : ℝ) / 6), h]
  norm_num [orbitEquilibrium, orbitPairCount, Fin.sum_univ_succ]

theorem stationaryTriple_exact (mass : State → ℝ) (h : pushOrbit mass = orbitEquilibrium) :
    stationaryTriple mass = 84158614620165877005933 / 428360227718963613097943 := by
  unfold stationaryTriple
  simp_rw [jointTriple_eq]
  rw [← pushOrbit_mul mass (fun b => if b = 0 then 1 else 0), h]
  norm_num [orbitEquilibrium, Fin.sum_univ_succ]

/-- The actual physical chain has an equilibrium, and once its finite
orbit counts are certified the two stationary probabilities preclude every
common Ewens parameter. -/
theorem noEwens_of_orbitCertificate
    (h : ∀ s b, orbitCount s b = orbitTable (orbit s) b)
    (mass : State → ℝ) (hpos : ∀ s, 0 ≤ mass s) (hsum : ∑ s, mass s = 1)
    (hstat : mass ᵥ* physicalChain.P = mass) :
    ¬ ∃ θ : ℝ, 0 < θ ∧ stationaryPair mass = ewensOneBlockMass θ 2 ∧
      stationaryTriple mass = ewensOneBlockMass θ 3 := by
  have hp := stationary_projection_eq (physical_lumps_table_of_counts h) mass hpos hsum hstat
  rw [stationaryPair_exact mass hp, stationaryTriple_exact mass hp]
  intro he
  obtain ⟨θ, hθ, hpair, htriple⟩ := he
  rw [ewensOneBlockMass_pair θ hθ] at hpair
  rw [ewensOneBlockMass_triple θ hθ] at htriple
  have hn : 1 + θ ≠ 0 := by positivity
  have hprod := (eq_div_iff hn).mp hpair
  have hExact : θ = (1917221923 : ℝ) / 1043898840 := by linarith
  rw [hExact] at htriple
  norm_num at htriple


private def positiveCategories (s : State) : Finset Categories :=
  univ.filter fun c => childCached s c ≠ 0

private def orbitPruned (s : State) (b : Orbit) : ℕ :=
  ∑ e ∈ positiveCategories s ×ˢ (positiveCategories s ×ˢ positiveCategories s),
    if orbit (labelledUpdate e) = b then
      childCached s e.1 * childCached s e.2.1 * childCached s e.2.2 else 0

private theorem orbitCached_eq_pruned (s : State) (b : Orbit) :
    orbitCached s b = orbitPruned s b := by
  unfold orbitCached orbitPruned
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  by_cases h : orbit (labelledUpdate e) = b
  · rw [ite_eq_left h]
    by_contra hne
    have h₁ : childCached s e.1 ≠ 0 := by
      intro h₁
      simp [h₁] at hne
    have h₂ : childCached s e.2.1 ≠ 0 := by
      intro h₂
      simp [h₂] at hne
    have h₃ : childCached s e.2.2 ≠ 0 := by
      intro h₃
      simp [h₃] at hne
    exact he (by simp [positiveCategories, h₁, h₂, h₃])
  · simp [h]

section OrbitCertificate

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem orbitPruned_first_all_same (q : PartitionCode) (b : Orbit) :
    orbitPruned (0, q) b = orbitTable (orbit (0, q)) b := by
  fin_cases q <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem orbitPruned_first_pair_zero_one (q : PartitionCode) (b : Orbit) :
    orbitPruned (1, q) b = orbitTable (orbit (1, q)) b := by
  fin_cases q <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem orbitPruned_first_pair_zero_two (q : PartitionCode) (b : Orbit) :
    orbitPruned (2, q) b = orbitTable (orbit (2, q)) b := by
  fin_cases q <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem orbitPruned_first_pair_one_two (q : PartitionCode) (b : Orbit) :
    orbitPruned (3, q) b = orbitTable (orbit (3, q)) b := by
  fin_cases q <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem orbitPruned_first_all_distinct (q : PartitionCode) (b : Orbit) :
    orbitPruned (4, q) b = orbitTable (orbit (4, q)) b := by
  fin_cases q <;> fin_cases b <;> decide +kernel

private theorem orbitPruned_eq_table (s : State) (b : Orbit) :
    orbitPruned s b = orbitTable (orbit s) b := by
  rcases s with ⟨a, q⟩
  fin_cases a
  · exact orbitPruned_first_all_same q b
  · exact orbitPruned_first_pair_zero_one q b
  · exact orbitPruned_first_pair_zero_two q b
  · exact orbitPruned_first_pair_one_two q b
  · exact orbitPruned_first_all_distinct q b

end OrbitCertificate

private theorem orbitCached_eq_table (s : State) (b : Orbit) :
    orbitCached s b = orbitTable (orbit s) b :=
  (orbitCached_eq_pruned s b).trans (orbitPruned_eq_table s b)

theorem physical_lumps_orbit : physicalChain.Lumps orbit orbitChain :=
  physical_lumps_table_of_counts fun s b =>
    (orbitCount_eq_cached s b).trans (orbitCached_eq_table s b)

theorem physical_stationary_exists :
    ∃ mass : State → ℝ, (∀ s, 0 ≤ mass s) ∧ (∑ s, mass s = 1) ∧
      mass ᵥ* physicalChain.P = mass :=
  physicalChain.exists_stationary_probability

theorem physical_stationary_pair_triple (mass : State → ℝ)
    (hpos : ∀ s, 0 ≤ mass s) (hsum : ∑ s, mass s = 1)
    (hstat : mass ᵥ* physicalChain.P = mass) :
    stationaryPair mass = 1043898840 / 2961120763 ∧
      stationaryTriple mass = 84158614620165877005933 / 428360227718963613097943 := by
  have he := stationary_projection_eq physical_lumps_orbit mass hpos hsum hstat
  exact ⟨stationaryPair_exact mass he, stationaryTriple_exact mass he⟩

/-- No single Ewens parameter fits the stationary haplotype laws of sample
sizes two and three for the physical three-copy chain at redraw one half. -/
theorem noExact_WrightFisherTwoLocusEwens (mass : State → ℝ)
    (hpos : ∀ s, 0 ≤ mass s) (hsum : ∑ s, mass s = 1)
    (hstat : mass ᵥ* physicalChain.P = mass) :
    ¬ ∃ θ : ℝ, 0 < θ ∧ stationaryPair mass = ewensOneBlockMass θ 2 ∧
      stationaryTriple mass = ewensOneBlockMass θ 3 :=
  noEwens_of_orbitCertificate
    (fun s b => (orbitCount_eq_cached s b).trans (orbitCached_eq_table s b))
    mass hpos hsum hstat

end Rhone.Coalescent.WrightFisherTwoLocusEwens
