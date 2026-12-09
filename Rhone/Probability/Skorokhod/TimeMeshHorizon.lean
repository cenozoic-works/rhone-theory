/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.TimeMeshJ1
public import Mathlib.Topology.Order.WithTop

/-! # Finite arrival meshes on a bounded time interval -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def horizonTimes {n : ℕ} (T : ℝ) (a : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases 0 (Fin.lastCases T a)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem strictMono_horizonTimes {n : ℕ} {T : ℝ} {a : Fin n → ℝ}
    (hT : 0 < T) (ha : StrictMono a) (hb : ∀ i, 0 < a i ∧ a i < T) :
    StrictMono (horizonTimes T a) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ j =>
    have htail : horizonTimes T a j.succ = Fin.lastCases T a j := Fin.cases_succ j
    rw [htail]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      induction i using Fin.cases with
      | zero => simpa [horizonTimes] using hT
      | succ i =>
        have hi : i < Fin.last n := Fin.succ_lt_succ_iff.mp hij
        let k : Fin n := ⟨i.val, hi⟩
        have hk : k.castSucc = i := rfl
        rw [horizonTimes, Fin.cases_succ, ← hk, Fin.lastCases_castSucc]
        exact (hb k).2
    | cast j =>
      rw [Fin.lastCases_castSucc]
      induction i using Fin.cases with
      | zero => simpa [horizonTimes] using (hb j).1
      | succ i =>
        have hi : i < j.castSucc := Fin.succ_lt_succ_iff.mp hij
        let k : Fin n := ⟨i.val, hi.trans (Fin.castSucc_lt_last j)⟩
        have hk : k.castSucc = i := rfl
        rw [horizonTimes, Fin.cases_succ, ← hk, Fin.lastCases_castSucc]
        exact ha hi

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def arrivalTimeMesh {n : ℕ} {T : ℝ} (a : Fin n → ℝ) (hT : 0 < T)
    (ha : StrictMono a) (hb : ∀ i, 0 < a i ∧ a i < T) : StrictTimeMesh n T := by
  let f := horizonTimes T a
  have hf := strictMono_horizonTimes hT ha hb
  have h0 : f 0 = 0 := Fin.cases_zero
  have h1 : f (Fin.last (n + 1)) = T := by
    change f (Fin.last n).succ = T
    simp only [f, horizonTimes, Fin.cases_succ, Fin.lastCases_last]
  let v (i : Fin (n + 2)) : Set.Icc (0 : ℝ) T :=
    ⟨f i, (h0.symm ▸ hf.monotone (Fin.zero_le i)),
      (h1.symm ▸ hf.monotone (Fin.le_last i))⟩
  exact ⟨v, hf, h0, h1⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem eventually_valid_arrivals {n : ℕ} {ι : Type*} {l : Filter ι} {T : ℝ}
    {a : Fin n → ℝ} {b : ι → Fin n → ℝ} (ha : StrictMono a)
    (hb : ∀ i, 0 < a i ∧ a i < T) (h : ∀ i, Tendsto (b · i) l (𝓝 (a i))) :
    ∀ᶠ m in l, StrictMono (b m) ∧ ∀ i, 0 < b m i ∧ b m i < T := by
  have horder : ∀ᶠ m in l, ∀ i j, i < j → b m i < b m j := by
    simp only [eventually_all]
    intro i j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using (h i).eventually_lt (h j) (ha hij)
    · simp only [hij, false_implies]
  have hbounds : ∀ᶠ m in l, ∀ i, 0 < b m i ∧ b m i < T := by
    refine eventually_all.mpr fun i => ?_
    exact ((h i).eventually_const_lt (hb i).1).and ((h i).eventually_lt_const (hb i).2)
  exact horder.and hbounds

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_arrivalTimeMesh {n : ℕ} {ι : Type*} {l : Filter ι} {T : ℝ}
    {a : Fin n → ℝ} {b : ι → Fin n → ℝ} (hT : 0 < T) (ha : StrictMono a)
    (hb : ∀ i, 0 < a i ∧ a i < T) (h : ∀ i, Tendsto (b · i) l (𝓝 (a i))) :
    Tendsto (fun m => if hv : StrictMono (b m) ∧ ∀ i, 0 < b m i ∧ b m i < T then
      arrivalTimeMesh (b m) hT hv.1 hv.2 else arrivalTimeMesh a hT ha hb)
      l (𝓝 (arrivalTimeMesh a hT ha hb)) := by
  classical
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  have ht : Tendsto (fun m => horizonTimes T (b m) i) l (𝓝 (horizonTimes T a i)) := by
    induction i using Fin.cases with
    | zero => simpa only [horizonTimes, Fin.cases_zero] using tendsto_const_nhds
    | succ i =>
      rw [horizonTimes, Fin.cases_succ]
      simp only [horizonTimes, Fin.cases_succ]
      induction i using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last] using tendsto_const_nhds
      | cast j => simpa using h j
  change Tendsto (fun m => ((if hv : StrictMono (b m) ∧
    ∀ j, 0 < b m j ∧ b m j < T then arrivalTimeMesh (b m) hT hv.1 hv.2
      else arrivalTimeMesh a hT ha hb).val i : ℝ)) l (𝓝 (horizonTimes T a i))
  apply ht.congr'
  filter_upwards [eventually_valid_arrivals ha hb h] with m hm
  rw [dite_eq_left hm]
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_arrival_prefix {k : ℕ} {R : Type*} [LinearOrder R]
    {T : R} {a : Fin k → R} (ha : Monotone a) :
    ∃ n ≤ k, ∀ i : Fin k, a i < T ↔ i.val < n := by
  classical
  let p (n : ℕ) := ∃ i : Fin k, i.val = n ∧ T ≤ a i
  by_cases hp : ∃ n, p n
  · obtain ⟨j, hj, hjT⟩ := Nat.find_spec hp
    refine ⟨Nat.find hp, hj ▸ j.isLt.le, fun i => ⟨?_, ?_⟩⟩
    · intro hi
      by_contra hn
      have hji : j ≤ i := hj.trans_le (Nat.le_of_not_lt hn)
      exact hi.not_ge (hjT.trans (ha hji))
    · intro hin
      by_contra hi
      exact (Nat.not_lt_of_ge (Nat.find_min' hp ⟨i, rfl, le_of_not_gt hi⟩)) hin
  · refine ⟨k, le_rfl, ?_⟩
    intro i
    exact ⟨fun _ => i.isLt, fun _ => lt_of_not_ge (fun hi => hp ⟨i.val, i, rfl, hi⟩)⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_eventually_same_arrival_prefix {k : ℕ} {ι R : Type*} {l : Filter ι}
    [LinearOrder R] [TopologicalSpace R] [OrderClosedTopology R]
    {T : R} {a : Fin k → R} {b : ι → Fin k → R} (ha : Monotone a)
    (hT : ∀ i, a i ≠ T) (h : ∀ i, Tendsto (b · i) l (𝓝 (a i))) :
    ∃ n ≤ k, (∀ i : Fin k, a i < T ↔ i.val < n) ∧
      ∀ᶠ m in l, ∀ i : Fin k, b m i < T ↔ i.val < n := by
  obtain ⟨n, hn, hc⟩ := exists_arrival_prefix (T := T) ha
  refine ⟨n, hn, hc, eventually_all.mpr fun i => ?_⟩
  rcases lt_or_gt_of_ne (hT i) with hlt | hgt
  · exact ((h i).eventually_lt_const hlt).mono fun _ hm => ⟨fun _ => (hc i).mp hlt, fun _ => hm⟩
  · exact ((h i).eventually_const_lt hgt).mono fun _ hm =>
      ⟨fun ht => (hm.not_gt ht).elim, fun hn => (hgt.not_gt ((hc i).mpr hn)).elim⟩

open External.RandomTrees.Skorokhod in
/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_arrivalTimePath {n : ℕ} {ι S : Type*} {l : Filter ι} [MetricSpace S]
    {T : ℝ} {a : Fin n → ℝ} {b : ι → Fin n → ℝ}
    {z : Fin (n + 2) → S} {w : ι → Fin (n + 2) → S} (hT : 0 < T) (ha : StrictMono a)
    (hb : ∀ i, 0 < a i ∧ a i < T) (ht : ∀ i, Tendsto (b · i) l (𝓝 (a i)))
    (hm : ∀ i, Tendsto (w · i) l (𝓝 (z i))) :
    Tendsto (fun m => if hv : StrictMono (b m) ∧ ∀ i, 0 < b m i ∧ b m i < T then
      timeMeshPath (arrivalTimeMesh (b m) hT hv.1 hv.2) (w m)
      else timeMeshPath (arrivalTimeMesh a hT ha hb) (w m))
      l (𝓝 (timeMeshPath (arrivalTimeMesh a hT ha hb) z)) := by
  classical
  apply (tendsto_timeMeshPath (tendsto_arrivalTimeMesh hT ha hb ht) (tendsto_pi_nhds.mpr hm)).congr
  intro m
  split <;> simp_all

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_eventually_same_finite_arrivals {k : ℕ} {ι : Type*} {l : Filter ι} {T : ℝ}
    {a : Fin k → WithTop ℝ} {b : ι → Fin k → WithTop ℝ} (ha : Monotone a)
    (hT : ∀ i, a i ≠ (T : WithTop ℝ)) (h : ∀ i, Tendsto (b · i) l (𝓝 (a i))) :
    ∃ (n : ℕ) (hn : n ≤ k),
      (∀ i : Fin k, a i < (T : WithTop ℝ) ↔ i.val < n) ∧
      (∀ᶠ m in l, ∀ i : Fin k, b m i < (T : WithTop ℝ) ↔ i.val < n) ∧
      ∀ i : Fin n, Tendsto (fun m => (b m (Fin.castLE hn i)).untopD T)
        l (𝓝 ((a (Fin.castLE hn i)).untopD T)) := by
  obtain ⟨n, hn, hc, he⟩ := exists_eventually_same_arrival_prefix ha hT h
  refine ⟨n, hn, hc, he, fun i => ?_⟩
  have hi : a (Fin.castLE hn i) < (T : WithTop ℝ) := (hc _).mpr i.isLt
  have htop : a (Fin.castLE hn i) ≠ ⊤ := ne_of_lt (hi.trans_le le_top)
  exact (WithTop.tendsto_untopD T htop).comp (h _)

end Rhone.MarkovChain
