/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Order.Real
public import Rhone.MarkovChain.LumpingTrajectory

/-! # Stability of finite jump skeletons under common threshold draws -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def cdfChoice {n : ℕ} (c : Fin (n + 1) → ℝ) (u : ℝ) : Fin (n + 1) :=
  let s := Finset.univ.filter (fun i => u < c i)
  if h : s.Nonempty then s.min' h else Fin.last n

private theorem cdfChoice_eq_iff_of_exists {n : ℕ} (c : Fin (n + 1) → ℝ) (u : ℝ)
    (i : Fin (n + 1)) (h : ∃ j, u < c j) :
    cdfChoice c u = i ↔ u < c i ∧ ∀ j < i, c j ≤ u := by
  let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => u < c j)
  have hm (j : Fin (n + 1)) : j ∈ s ↔ u < c j := by simp [s]
  obtain ⟨j, hj⟩ := h
  have hs : s.Nonempty := ⟨j, (hm _).2 hj⟩
  change (if h : s.Nonempty then s.min' h else Fin.last n) = i ↔ _
  rw [dite_eq_left hs]
  constructor
  · intro hi
    subst i
    refine ⟨(hm _).1 (Finset.min'_mem _ _), fun j hj => ?_⟩
    exact le_of_not_gt fun hlt => hj.not_ge (Finset.min'_le _ _ ((hm _).2 hlt))
  · rintro ⟨hi, hlt⟩
    refine le_antisymm (Finset.min'_le _ _ ((hm i).2 hi)) (le_of_not_gt ?_)
    intro hj
    exact ((hm _).1 (Finset.min'_mem _ _)).not_ge (hlt _ hj)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem cdfChoice_eq_iff {n : ℕ} (c : Fin (n + 1) → ℝ) (u : ℝ) (i : Fin (n + 1))
    (h : u < c (Fin.last n)) :
    cdfChoice c u = i ↔ u < c i ∧ ∀ j < i, c j ≤ u :=
  cdfChoice_eq_iff_of_exists c u i ⟨Fin.last n, h⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_cdfChoice_eq {n : ℕ} {ι : Type*} {l : Filter ι}
    {c : Fin (n + 1) → ℝ} {d : ι → Fin (n + 1) → ℝ}
    (hd : ∀ i, Tendsto (fun m => d m i) l (𝓝 (c i))) (u : ℝ)
    (hu : ∀ i, u ≠ c i) : ∀ᶠ m in l, cdfChoice (d m) u = cdfChoice c u := by
  have hcmp (i : Fin (n + 1)) : ∀ᶠ m in l, u < d m i ↔ u < c i := by
    rcases lt_or_gt_of_ne (hu i) with h | h
    · filter_upwards [(hd i).eventually_const_lt h] with m hm
      exact iff_of_true hm h
    · filter_upwards [(hd i).eventually_lt_const h] with m hm
      exact iff_of_false hm.not_gt h.not_gt
  filter_upwards [eventually_all.2 hcmp] with m hm
  have hset : (Finset.univ.filter (fun i => u < d m i)) =
      Finset.univ.filter (fun i => u < c i) := by
    ext i
    simp [hm i]
  exact congrArg (fun s : Finset (Fin (n + 1)) =>
    if h : s.Nonempty then s.min' h else Fin.last n) hset

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def cdfSkeleton {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u : ℕ → ℝ) (x : Fin (n + 1)) : ℕ → Fin (n + 1)
  | 0 => x
  | k + 1 => cdfChoice (c (cdfSkeleton c u x k)) (u k)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_cdfSkeleton_eq_of_prefix {n : ℕ} {ι : Type*} {l : Filter ι}
    {c : Fin (n + 1) → Fin (n + 1) → ℝ} {d : ι → Fin (n + 1) → Fin (n + 1) → ℝ}
    (u : ℕ → ℝ) (x : Fin (n + 1)) (k : ℕ)
    (hd : ∀ j < k, ∀ i, Tendsto (fun m => d m (cdfSkeleton c u x j) i) l
      (𝓝 (c (cdfSkeleton c u x j) i))) (hu : ∀ j < k, ∀ i, u j ≠ c (cdfSkeleton c u x j) i) :
    ∀ᶠ m in l, cdfSkeleton (d m) u x k = cdfSkeleton c u x k := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    have hprev := ih (fun j hj => hd j (hj.trans (Nat.lt_succ_self k)))
      (fun j hj => hu j (hj.trans (Nat.lt_succ_self k)))
    have hstep := eventually_cdfChoice_eq (hd k (Nat.lt_succ_self k))
      (u k) (hu k (Nat.lt_succ_self k))
    filter_upwards [hprev, hstep] with m hm hstep
    simpa only [cdfSkeleton, hm] using hstep

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_cdfSkeleton_eq {n : ℕ} {ι : Type*} {l : Filter ι}
    {c : Fin (n + 1) → Fin (n + 1) → ℝ} {d : ι → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hd : ∀ x i, Tendsto (fun m => d m x i) l (𝓝 (c x i)))
    (u : ℕ → ℝ) (hu : ∀ k x i, u k ≠ c x i) (x : Fin (n + 1)) (k : ℕ) :
    ∀ᶠ m in l, cdfSkeleton (d m) u x k = cdfSkeleton c u x k :=
  eventually_cdfSkeleton_eq_of_prefix u x k
    (fun _ _ => hd _) (fun j _ => hu j _)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_cdfSkeleton_prefix_eq_of_prefix {n : ℕ} {ι : Type*} {l : Filter ι}
    {c : Fin (n + 1) → Fin (n + 1) → ℝ} {d : ι → Fin (n + 1) → Fin (n + 1) → ℝ}
    (u : ℕ → ℝ) (x : Fin (n + 1)) (K : ℕ)
    (hd : ∀ j < K, ∀ i, Tendsto (fun m => d m (cdfSkeleton c u x j) i) l
      (𝓝 (c (cdfSkeleton c u x j) i))) (hu : ∀ j < K, ∀ i, u j ≠ c (cdfSkeleton c u x j) i) :
    ∀ᶠ m in l, ∀ k ≤ K, cdfSkeleton (d m) u x k = cdfSkeleton c u x k := by
  have h := eventually_all.2 fun k : Fin (K + 1) =>
    eventually_cdfSkeleton_eq_of_prefix u x k.val
      (fun j hj => hd j (hj.trans_le (Nat.le_of_lt_succ k.isLt)))
      (fun j hj => hu j (hj.trans_le (Nat.le_of_lt_succ k.isLt)))
  filter_upwards [h] with m hm
  intro k hk
  exact hm ⟨k, Nat.lt_succ_of_le hk⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_cdfSkeleton_prefix_eq {n : ℕ} {ι : Type*} {l : Filter ι}
    {c : Fin (n + 1) → Fin (n + 1) → ℝ} {d : ι → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hd : ∀ x i, Tendsto (fun m => d m x i) l (𝓝 (c x i)))
    (u : ℕ → ℝ) (hu : ∀ k x i, u k ≠ c x i) (x : Fin (n + 1)) (K : ℕ) :
    ∀ᶠ m in l, ∀ k ≤ K, cdfSkeleton (d m) u x k = cdfSkeleton c u x k :=
  eventually_cdfSkeleton_prefix_eq_of_prefix u x K
    (fun _ _ => hd _) (fun j _ => hu j _)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def cumulativeMass {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.Iic i, p j

private theorem cumulativeMass_last {n : ℕ} (p : Fin (n + 1) → ℝ) :
    cumulativeMass p (Fin.last n) = ∑ i, p i := by
  have h : Finset.Iic (Fin.last n) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [cumulativeMass, h]

private theorem cumulativeMass_mono {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) : Monotone (cumulativeMass p) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun k _ _ => hp k
  exact fun k hk => Finset.mem_Iic.2 ((Finset.mem_Iic.1 hk).trans hij)

private theorem cumulativeMass_eq_add_sum_Iio {n : ℕ} (p : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    cumulativeMass p i = p i + ∑ j ∈ Finset.Iio i, p j := by
  rw [cumulativeMass, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]

private theorem forall_cumulativeMass_lt_iff {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (i : Fin (n + 1)) {u : ℝ} (hu : 0 ≤ u) :
    (∀ j < i, cumulativeMass p j ≤ u) ↔ (∑ j ∈ Finset.Iio i, p j) ≤ u := by
  constructor
  · intro h
    by_cases hs : (Finset.Iio i).Nonempty
    · let k := (Finset.Iio i).max' hs
      have hk : k < i := Finset.mem_Iio.1 (Finset.max'_mem _ hs)
      have hset : Finset.Iic k = Finset.Iio i := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_Iio]
        exact ⟨fun hj => hj.trans_lt hk, fun hj => Finset.le_max' _ _ (Finset.mem_Iio.2 hj)⟩
      simpa only [cumulativeMass, hset] using h k hk
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact hu
  · intro h j hj
    apply le_trans _ h
    apply Finset.sum_le_sum_of_subset_of_nonneg _ fun k _ _ => hp k
    exact fun k hk => Finset.mem_Iio.2 ((Finset.mem_Iic.1 hk).trans_lt hj)

open MeasureTheory in
/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem restrict_volume_cdfChoice_cumulativeMass {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (i : Fin (n + 1)) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)) {u | cdfChoice (cumulativeMass p) u = i} =
      ENNReal.ofReal (p i) := by
  have hlast : cumulativeMass p (Fin.last n) = 1 := (cumulativeMass_last p).trans hsum
  have hhi : cumulativeMass p i ≤ 1 :=
    (cumulativeMass_mono hp (Fin.le_last i)).trans hlast.le
  let a := ∑ j ∈ Finset.Iio i, p j
  have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => hp j
  have hset : {u | cdfChoice (cumulativeMass p) u = i} ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico a (cumulativeMass p i) := by
    ext u
    constructor
    · rintro ⟨heq, hu, hu1⟩
      have h := (cdfChoice_eq_iff (cumulativeMass p) u i (hlast ▸ hu1)).1 heq
      exact ⟨(forall_cumulativeMass_lt_iff hp i hu).1 h.2, h.1⟩
    · rintro ⟨hlo, hup⟩
      have hu := ha.trans hlo
      have hu1 := hup.trans_le hhi
      have heq := (cdfChoice_eq_iff (cumulativeMass p) u i (hlast ▸ hu1)).2
        ⟨hup, (forall_cumulativeMass_lt_iff hp i hu).2 hlo⟩
      exact ⟨heq, hu, hu1⟩
  rw [Measure.restrict_apply' measurableSet_Ico, hset, Real.volume_Ico,
    cumulativeMass_eq_add_sum_Iio, show (∑ j ∈ Finset.Iio i, p j) = a from rfl,
    add_sub_cancel_right]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem cdfChoice_cumulativeMass_pos {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    0 < p (cdfChoice (cumulativeMass p) u) := by
  let i := cdfChoice (cumulativeMass p) u
  have hlast : cumulativeMass p (Fin.last n) = 1 := (cumulativeMass_last p).trans hsum
  have h := (cdfChoice_eq_iff (cumulativeMass p) u i (hlast ▸ hu.2)).1 rfl
  have hlo := (forall_cumulativeMass_lt_iff hp i hu.1).1 h.2
  have hup := h.1
  rw [cumulativeMass_eq_add_sum_Iio] at hup
  linarith

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_cumulativeMass {n : ℕ} {ι : Type*} {l : Filter ι}
    {p : Fin (n + 1) → ℝ} {q : ι → Fin (n + 1) → ℝ}
    (h : ∀ j, Tendsto (fun m => q m j) l (𝓝 (p j))) (i : Fin (n + 1)) :
    Tendsto (fun m => cumulativeMass (q m) i) l (𝓝 (cumulativeMass p i)) :=
  tendsto_finsetSum (Finset.Iic i) (fun j _ => h j)

section Law

open MeasureTheory Finset

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_cdfChoice {n : ℕ} (c : Fin (n + 1) → ℝ) : Measurable (cdfChoice c) := by
  apply measurable_to_countable'
  intro i
  have hset : {u : ℝ | cdfChoice c u = i} =
      (Set.Iio (c i) ∩ ⋂ j : {j : Fin (n + 1) // j < i}, Set.Ici (c j)) ∪
      (if i = Fin.last n then ⋂ j, Set.Ici (c j) else ∅) := by
    ext u
    change cdfChoice c u = i ↔ u ∈ _ ∪ _
    by_cases h : ∃ j, u < c j
    · have hnot : ¬ ∀ j, c j ≤ u := by
        obtain ⟨j, hj⟩ := h
        exact fun hn => hj.not_ge (hn j)
      by_cases hi : i = Fin.last n
      · simpa [hi, hnot] using cdfChoice_eq_iff_of_exists c u i h
      · simpa [hi] using cdfChoice_eq_iff_of_exists c u i h
    · have hle (j : Fin (n + 1)) : c j ≤ u := le_of_not_gt fun hj => h ⟨j, hj⟩
      have hempty : ¬ (Finset.univ.filter (fun j => u < c j)).Nonempty := by
        rintro ⟨j, hj⟩
        exact h ⟨j, (Finset.mem_filter.mp hj).2⟩
      have hchoice : cdfChoice c u = Fin.last n := dite_eq_right hempty
      by_cases hi : i = Fin.last n
      · simp [hi, hchoice, hle]
      · simp [hi, Ne.symm hi, hchoice, (hle i).not_gt, hle]
  change MeasurableSet {u : ℝ | cdfChoice c u = i}
  rw [hset]
  apply MeasurableSet.union
    (measurableSet_Iio.inter (MeasurableSet.iInter fun _ => measurableSet_Ici))
  split_ifs
  · exact MeasurableSet.iInter fun _ => measurableSet_Ici
  · exact MeasurableSet.empty

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_cdfSkeleton {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    Measurable (fun u : ℕ → ℝ => cdfSkeleton c u x) := by
  apply Measurable.of_eval
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hf : Measurable (fun z : Fin (n + 1) × ℝ => cdfChoice (c z.1) z.2) :=
      measurable_from_prod_countable_right fun y => measurable_cdfChoice (c y)
    exact hf.comp (ih.prodMk (measurable_pi_apply k))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def uniformClock : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure uniformClock where
  measure_univ := by
    rw [uniformClock, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_one]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem ae_uniformClock_mem :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => uniformClock)), ∀ k, u k ∈ Set.Ico 0 1 := by
  refine ae_all_iff.mpr fun k => ?_
  have h : ∀ᵐ v ∂uniformClock, v ∈ Set.Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => uniformClock) k] at h
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ico).mp h

private theorem cdfSkeleton_prefix_iff {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) (u : ℕ → ℝ) (x : Fin (n + 1))
    (z : ℕ → Fin (n + 1)) (k : ℕ) :
    (∀ i ≤ k, cdfSkeleton c u x i = z i) ↔
      x = z 0 ∧ ∀ i < k, cdfChoice (c (z i)) (u i) = z (i + 1) := by
  induction k with
  | zero => simp [cdfSkeleton]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨hx, hp⟩ := ih.mp (fun i hi => h i (Nat.le_succ_of_le hi))
      refine ⟨hx, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact hp i hlt
      · subst i
        simpa only [cdfSkeleton, h k (Nat.le_succ k)] using h (k + 1) le_rfl
    · rintro ⟨hx, hp⟩ i hi
      have h := ih.mpr ⟨hx, fun j hj => hp j (hj.trans (Nat.lt_succ_self k))⟩
      rcases Nat.le_or_eq_of_le_succ hi with hle | rfl
      · exact h i hle
      · simpa only [cdfSkeleton, h k le_rfl] using hp k (Nat.lt_succ_self k)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem ae_uniformClock_avoid {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => uniformClock)), ∀ k x i, u k ≠ c x i := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun x => ae_all_iff.mpr fun i => ?_
  have hs : MeasurableSet ({c x i} : Set ℝ) := measurableSet_singleton _
  have hnull : uniformClock {c x i} = 0 := by
    rw [uniformClock, Measure.restrict_apply hs]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  have h : ∀ᵐ v ∂uniformClock, v ≠ c x i := by
    rw [ae_iff]
    simpa using hnull
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => uniformClock) k] at h
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable hs.compl).mp h

namespace FinChain

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem cdfSkeleton_step_pos {n : ℕ} (C : FinChain (Fin (n + 1))) (u : ℕ → ℝ)
    (x : Fin (n + 1)) (k : ℕ) (hu : u k ∈ Set.Ico 0 1) :
    C.P (cdfSkeleton (fun y => cumulativeMass (C.P y)) u x k)
      (cdfSkeleton (fun y => cumulativeMass (C.P y)) u x (k + 1)) > 0 :=
  cdfChoice_cumulativeMass_pos _ (C.nonneg _) (C.row_sum _) hu

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_cdfSkeleton_pathLaw {n : ℕ} (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) :
    (Measure.infinitePi (fun _ : ℕ => uniformClock)).map
      (fun u => cdfSkeleton (fun y => cumulativeMass (C.P y)) u x) = C.pathLaw x := by
  let c := fun y => cumulativeMass (C.P y)
  let U := Measure.infinitePi (fun _ : ℕ => uniformClock)
  have hM := measurable_cdfSkeleton c x
  have : IsProbabilityMeasure (U.map (fun u => cdfSkeleton c u x)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  refine measure_ext_of_cylinder fun k z => ?_
  let B : Set (ℕ → Fin (n + 1)) := {ω | ∀ i ≤ k, ω i = z i}
  have hB : MeasurableSet B := by
    have he : B = ⋂ i : {i : ℕ // i ≤ k}, {ω | ω i = z i} := by ext ω; simp [B]
    rw [he]
    exact MeasurableSet.iInter fun _ => (measurable_pi_apply _)
      (MeasurableSet.singleton _)
  have hC : (C.pathLaw x).real B =
      (if x = z 0 then 1 else 0) * ∏ i ∈ Finset.range k, C.P (z i) (z (i + 1)) :=
    C.pathLaw_real_cylinder x z k
  change U.map (fun u => cdfSkeleton c u x) B = C.pathLaw x B
  rw [Measure.map_apply hM hB, ← ENNReal.ofReal_toReal (measure_ne_top (C.pathLaw x) B),
    ← measureReal_def, hC]
  by_cases hx : x = z 0
  · simp only [ite_eq_left hx, one_mul]
    let A (i : ℕ) : Set ℝ := {u | cdfChoice (c (z i)) u = z (i + 1)}
    have hA (i : ℕ) : MeasurableSet (A i) := measurable_cdfChoice _ (MeasurableSet.singleton _)
    have hpre : (fun u => cdfSkeleton c u x) ⁻¹' B = Set.pi (↑(Finset.range k)) A := by
      ext u
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, cdfSkeleton_prefix_iff, hx, true_and,
        Set.mem_pi, Finset.mem_coe, Finset.mem_range, A]
    rw [hpre, Measure.infinitePi_pi _ (fun i _ => hA i),
      ENNReal.ofReal_prod_of_nonneg fun i _ => C.nonneg _ _]
    exact Finset.prod_congr rfl fun i _ =>
      restrict_volume_cdfChoice_cumulativeMass _ (C.nonneg _) (C.row_sum _) _
  · have hpre : (fun u => cdfSkeleton c u x) ⁻¹' B = ∅ := by
      ext u
      simp [B, cdfSkeleton_prefix_iff, hx]
    simp [hpre, hx]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem ae_eventually_cdfSkeleton_prefix_eq {n : ℕ} {ι : Type*} {l : Filter ι}
    (C : FinChain (Fin (n + 1))) (D : ι → FinChain (Fin (n + 1)))
    (h : ∀ x y, Tendsto (fun m => (D m).P x y) l (𝓝 (C.P x y))) (x : Fin (n + 1)) :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => uniformClock)), ∀ K : ℕ,
      ∀ᶠ m in l, ∀ j ≤ K,
        cdfSkeleton (fun y => cumulativeMass ((D m).P y)) u x j =
          cdfSkeleton (fun y => cumulativeMass (C.P y)) u x j := by
  filter_upwards [ae_uniformClock_avoid (fun y => cumulativeMass (C.P y))] with u hu
  intro K
  exact eventually_cdfSkeleton_prefix_eq
    (fun y => tendsto_cumulativeMass (h y)) u hu x K

end FinChain

end Law

end Rhone.MarkovChain
