/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Monotone.Union
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.Real

/-! # Affine alignment of finite time meshes -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology

private noncomputable def spliceTimeIso (f g : ℝ ≃o ℝ) (a : ℝ) (h : f a = g a) : ℝ ≃o ℝ := by
  let F (x : ℝ) := if x ≤ a then f x else g x
  have hl (x : ℝ) (hx : x ≤ a) : F x = f x := ite_eq_left hx
  have hr (x : ℝ) (hx : a ≤ x) : F x = g x := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hl a le_rfl, h]
    · exact ite_eq_right hx.not_ge
  have hm : StrictMono F := StrictMonoOn.Iic_union_Ici (a := a)
    (fun x hx y hy hxy => by rw [hl x hx, hl y hy]; exact f.strictMono hxy)
    (fun x hx y hy hxy => by rw [hr x hx, hr y hy]; exact g.strictMono hxy)
  refine hm.orderIsoOfRightInverse F (fun y => if y ≤ f a then f.symm y else g.symm y) ?_
  intro y
  change F (if y ≤ f a then f.symm y else g.symm y) = y
  by_cases hy : y ≤ f a
  · rw [ite_eq_left hy, hl _ (f.symm.monotone hy |>.trans_eq (f.symm_apply_apply a)),
      f.apply_symm_apply]
  · have hy' : g a ≤ y := by rw [← h]; exact le_of_not_ge hy
    rw [ite_eq_right hy, hr _ ((g.symm_apply_apply a).symm.trans_le (g.symm.monotone hy')),
      g.apply_symm_apply]

private theorem spliceTimeIso_apply_left (f g : ℝ ≃o ℝ) {a x : ℝ} (h : f a = g a)
    (hx : x ≤ a) : spliceTimeIso f g a h x = f x := ite_eq_left hx

private theorem spliceTimeIso_apply_right (f g : ℝ ≃o ℝ) {a x : ℝ} (h : f a = g a)
    (hx : a ≤ x) : spliceTimeIso f g a h x = g x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [spliceTimeIso_apply_left f g h le_rfl, h]
  · exact ite_eq_right hx.not_ge

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def affineTime (a b c d x : ℝ) : ℝ :=
  c + (x - a) / (b - a) * (d - c)

private noncomputable def affineTimeIso (a b c d : ℝ) (hab : a < b) (hcd : c < d) : ℝ ≃o ℝ :=
  ((OrderIso.addRight (-a)).trans
    (OrderIso.mulRight₀ ((d - c) / (b - a)) (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)))).trans
    (OrderIso.addRight c)

private theorem affineTimeIso_apply {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x : ℝ) :
    affineTimeIso a b c d hab hcd x = affineTime a b c d x := by
  change (x + -a) * ((d - c) / (b - a)) + c = _
  unfold affineTime
  ring

private theorem affineTime_left (a b c d : ℝ) : affineTime a b c d a = c := by
  simp [affineTime]

private theorem affineTime_right {a b : ℝ} (hab : a < b) (c d : ℝ) :
    affineTime a b c d b = d := by
  rw [affineTime, div_self (sub_ne_zero.mpr hab.ne'), one_mul, add_sub_cancel]

private theorem abs_affineTime_sub_le {a b c d x ε : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) (hca : |c - a| ≤ ε) (hdb : |d - b| ≤ ε) :
    |affineTime a b c d x - x| ≤ ε := by
  let w := (x - a) / (b - a)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
  have hw1 : w ≤ 1 := (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right hxb a)
  have hden : w * (b - a) = x - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have hval : affineTime a b c d x - x = (1 - w) * (c - a) + w * (d - b) := by
    change c + w * (d - c) - x = _
    linarith only [hden]
  rw [hval, abs_le]
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  obtain ⟨hl, hu⟩ := abs_le.mp hca
  obtain ⟨hl', hu'⟩ := abs_le.mp hdb
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hw', mul_le_mul_of_nonneg_left hl' hw0]
  · linarith [mul_le_mul_of_nonneg_left hu hw', mul_le_mul_of_nonneg_left hu' hw0]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_affine_time_alignment {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) {ε : ℝ} (hε : ∀ i, |b i - a i| ≤ ε) :
    ∃ F : ℝ ≃o ℝ,
      (∀ i, F (a i) = b i) ∧
      (∀ (i : Fin n) (x : ℝ), a i.castSucc ≤ x → x ≤ a i.succ →
        F x = affineTime (a i.castSucc) (a i.succ) (b i.castSucc) (b i.succ) x) ∧
      (∀ x ≤ a 0, F x = x + (b 0 - a 0)) ∧
      (∀ x ≥ a (Fin.last n), F x = x + (b (Fin.last n) - a (Fin.last n))) ∧
      ∀ x, |F x - x| ≤ ε := by
  induction n with
  | zero =>
    let F : ℝ ≃o ℝ := OrderIso.addRight (b 0 - a 0)
    refine ⟨F, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change a 0 + (b 0 - a 0) = b 0
      ring
    · intro i
      exact Fin.elim0 i
    · intro x
      change |x + (b 0 - a 0) - x| ≤ ε
      convert hε 0 using 2; ring
  | succ n ih =>
    let a' (i : Fin (n + 1)) := a i.succ
    let b' (i : Fin (n + 1)) := b i.succ
    obtain ⟨R, hR, hRseg, _, hRright, hRbound⟩ := ih a' b'
      (ha.comp Fin.strictMono_succ) (hb.comp Fin.strictMono_succ) (fun i => hε i.succ)
    have h01 : (0 : Fin (n + 2)) < (0 : Fin (n + 1)).succ := Fin.succ_pos _
    have ha01 : a 0 < a' 0 := ha h01
    have hb01 : b 0 < b' 0 := hb h01
    let L : ℝ ≃o ℝ := OrderIso.addRight (b 0 - a 0)
    let M : ℝ ≃o ℝ := affineTimeIso (a 0) (a' 0) (b 0) (b' 0) ha01 hb01
    have hM (x : ℝ) : M x = affineTime (a 0) (a' 0) (b 0) (b' 0) x :=
      affineTimeIso_apply ha01 hb01 x
    have hLM : L (a 0) = M (a 0) := by
      rw [hM, affineTime_left]
      change a 0 + (b 0 - a 0) = b 0
      ring
    let G := spliceTimeIso L M (a 0) hLM
    have hGR : G (a' 0) = R (a' 0) := by
      rw [show G (a' 0) = M (a' 0) from spliceTimeIso_apply_right L M hLM ha01.le,
        hM, affineTime_right ha01, hR 0]
    let F := spliceTimeIso G R (a' 0) hGR
    have hFlo (x : ℝ) (hx : x ≤ a 0) : F x = x + (b 0 - a 0) := by
      rw [show F x = G x from spliceTimeIso_apply_left G R hGR (hx.trans ha01.le)]
      exact spliceTimeIso_apply_left L M hLM hx
    have hFmid (x : ℝ) (hx : a 0 ≤ x) (hy : x ≤ a' 0) :
        F x = affineTime (a 0) (a' 0) (b 0) (b' 0) x := by
      rw [show F x = G x from spliceTimeIso_apply_left G R hGR hy]
      exact (spliceTimeIso_apply_right L M hLM hx).trans (hM x)
    have hFhi (x : ℝ) (hx : a' 0 ≤ x) : F x = R x :=
      spliceTimeIso_apply_right G R hGR hx
    refine ⟨F, ?_, ?_, hFlo, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hFlo _ le_rfl]
        ring
      · change F (a' j) = b' j
        rw [hFhi _ (ha.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))), hR]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hFmid
      · intro x hlo hup
        change a' j.castSucc ≤ x at hlo
        change x ≤ a' j.succ at hup
        change F x = affineTime (a' j.castSucc) (a' j.succ)
          (b' j.castSucc) (b' j.succ) x
        have hlow : a' 0 ≤ x :=
          (ha.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j.castSucc))).trans hlo
        exact (hFhi _ hlow).trans (hRseg j x hlo hup)
    · intro x hx
      rw [← Fin.succ_last] at hx ⊢
      have hlow : a' 0 ≤ x :=
        (ha.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le (Fin.last n)))).trans hx
      exact (hFhi _ hlow).trans (hRright x hx)
    · intro x
      rcases le_or_gt x (a 0) with hx | hx
      · rw [hFlo x hx]
        convert hε 0 using 2; ring
      rcases le_or_gt x (a' 0) with hy | hy
      · rw [hFmid x hx.le hy]
        exact abs_affineTime_sub_le ha01 hx.le hy (hε 0) (hε (Fin.succ 0))
      · rw [hFhi x hy.le]
        exact hRbound x

private def restrictTimeIso (F : ℝ ≃o ℝ) {l u : ℝ} (hl : F l = l) (hu : F u = u) :
    Set.Icc l u ≃o Set.Icc l u where
  toFun x := ⟨F x, ⟨hl.ge.trans (F.monotone x.property.1),
    (F.monotone x.property.2).trans hu.le⟩⟩
  invFun y := ⟨F.symm y, by
    constructor
    · calc
        l = F.symm l := by simpa only [hl] using (F.symm_apply_apply l).symm
        _ ≤ F.symm y := F.symm.monotone y.property.1
    · calc
        F.symm y ≤ F.symm u := F.symm.monotone y.property.2
        _ = u := by simpa only [hu] using F.symm_apply_apply u⟩
  left_inv x := Subtype.ext (F.symm_apply_apply x.val)
  right_inv y := Subtype.ext (F.apply_symm_apply y.val)
  map_rel_iff' := F.le_iff_le

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_affine_interval_alignment {n : ℕ} {l u : ℝ}
    (a b : Fin (n + 2) → Set.Icc l u) (ha : StrictMono a) (hb : StrictMono b)
    (ha₀ : (a 0 : ℝ) = l) (hb₀ : (b 0 : ℝ) = l)
    (ha₁ : (a (Fin.last (n + 1)) : ℝ) = u) (hb₁ : (b (Fin.last (n + 1)) : ℝ) = u)
    {ε : ℝ} (hε : ∀ i, |(b i : ℝ) - a i| ≤ ε) :
    ∃ σ : Set.Icc l u ≃o Set.Icc l u,
      (∀ i, σ (a i) = b i) ∧
      (∀ (i : Fin (n + 1)) (x : Set.Icc l u), a i.castSucc ≤ x → x ≤ a i.succ →
        (σ x : ℝ) = affineTime (a i.castSucc) (a i.succ) (b i.castSucc) (b i.succ) x) ∧
      ∀ x, |(σ x : ℝ) - x| ≤ ε := by
  obtain ⟨F, hF, hseg, _, _, hbound⟩ :=
    exists_affine_time_alignment (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ha hb hε
  have hl : F l = l := by simpa only [ha₀, hb₀] using hF 0
  have hu : F u = u := by simpa only [ha₁, hb₁] using hF (Fin.last (n + 1))
  exact ⟨restrictTimeIso F hl hu, fun i => Subtype.ext (hF i),
    fun i x h₁ h₂ => hseg i x h₁ h₂, fun x => hbound x.val⟩

private theorem max'_eq_of_set_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) : s.max' hs = t.max' ht := by
  subst t
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def timeMeshStep {n : ℕ} {l u : ℝ} {S : Type*}
    (a : Fin (n + 1) → Set.Icc l u) (ha₀ : (a 0 : ℝ) = l) (z : Fin (n + 1) → S)
    (x : Set.Icc l u) : S :=
  z ((Finset.univ.filter (fun i => a i ≤ x)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      exact ha₀.le.trans x.property.1⟩⟩)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem timeMeshStep_comp_orderIso {n : ℕ} {l u : ℝ} {S : Type*}
    (a b : Fin (n + 1) → Set.Icc l u) (ha₀ : (a 0 : ℝ) = l) (hb₀ : (b 0 : ℝ) = l)
    (z : Fin (n + 1) → S) (σ : Set.Icc l u ≃o Set.Icc l u) (hσ : ∀ i, σ (a i) = b i)
    (x : Set.Icc l u) : timeMeshStep b hb₀ z (σ x) = timeMeshStep a ha₀ z x := by
  have heq : (Finset.univ.filter (fun i => b i ≤ σ x)) =
      Finset.univ.filter (fun i => a i ≤ x) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, ← hσ i, σ.le_iff_le]
  unfold timeMeshStep
  exact congrArg z (max'_eq_of_set_eq _ _ heq)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_affine_step_alignment {n : ℕ} {l u : ℝ} {S : Type*}
    (a b : Fin (n + 2) → Set.Icc l u) (ha : StrictMono a) (hb : StrictMono b)
    (ha₀ : (a 0 : ℝ) = l) (hb₀ : (b 0 : ℝ) = l)
    (ha₁ : (a (Fin.last (n + 1)) : ℝ) = u) (hb₁ : (b (Fin.last (n + 1)) : ℝ) = u)
    (z : Fin (n + 2) → S) {ε : ℝ} (hε : ∀ i, |(b i : ℝ) - a i| ≤ ε) :
    ∃ σ : Set.Icc l u ≃o Set.Icc l u,
      (∀ x, timeMeshStep b hb₀ z (σ x) = timeMeshStep a ha₀ z x) ∧
      ∀ x, |(σ x : ℝ) - x| ≤ ε := by
  obtain ⟨σ, hσ, _, h₁⟩ := exists_affine_interval_alignment a b ha hb ha₀ hb₀ ha₁ hb₁ hε
  exact ⟨σ, timeMeshStep_comp_orderIso a b ha₀ hb₀ z σ hσ, h₁⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isCadlag_timeMeshStep {n : ℕ} {l u : ℝ} {S : Type*} [TopologicalSpace S]
    (a : Fin (n + 1) → Set.Icc l u) (ha₀ : (a 0 : ℝ) = l) (z : Fin (n + 1) → S) :
    IsCadlag (timeMeshStep a ha₀ z) := by
  constructor
  · intro x
    have hi (i : Fin (n + 1)) : ∀ᶠ y in 𝓝[>] x, a i ≤ y ↔ a i ≤ x := by
      by_cases h : a i ≤ x
      · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        simp [h, h.trans hy.le]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))]
          with y (hy : y < a i)
        simp [h, hy.not_ge]
    have hEq : timeMeshStep a ha₀ z =ᶠ[𝓝[>] x] (fun _ => timeMeshStep a ha₀ z x) := by
      filter_upwards [eventually_all.2 hi] with y hy
      have heq : (Finset.univ.filter (fun i => a i ≤ y)) =
          Finset.univ.filter (fun i => a i ≤ x) := by
        ext i
        simp [hy i]
      unfold timeMeshStep
      exact congrArg z (max'_eq_of_set_eq _ _ heq)
    exact tendsto_const_nhds.congr' hEq.symm
  · intro x
    by_cases hx : a 0 < x
    · have hnonempty : (Finset.univ.filter (fun i => a i < x)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      refine ⟨z ((Finset.univ.filter (fun i => a i < x)).max' hnonempty),
        tendsto_const_nhds.congr' ?_⟩
      have hi (i : Fin (n + 1)) : ∀ᶠ y in 𝓝[<] x, a i ≤ y ↔ a i < x := by
        by_cases h : a i < x
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y (hy : a i < y)
          simp [h, hy.le]
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
          have hy' : y < a i := hy.trans_le (le_of_not_gt h)
          simp [h, hy'.not_ge]
      filter_upwards [eventually_all.2 hi] with y hy
      have heq : (Finset.univ.filter (fun i => a i < x)) =
          Finset.univ.filter (fun i => a i ≤ y) := by
        ext i
        simp [hy i]
      unfold timeMeshStep
      exact congrArg z (max'_eq_of_set_eq _ _ heq)
    · refine ⟨z 0, ?_⟩
      have hset : Set.Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hx ((ha₀.le.trans y.property.1).trans_lt hy)
      simp [hset, nhdsWithin_empty]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem convergent_timeMeshStep_alignment {n : ℕ} {l u : ℝ} {S ι : Type*} {f : Filter ι}
    (a : Fin (n + 2) → Set.Icc l u) (b : ι → Fin (n + 2) → Set.Icc l u)
    (ha : StrictMono a) (hb : ∀ m, StrictMono (b m))
    (ha₀ : (a 0 : ℝ) = l) (hb₀ : ∀ m, (b m 0 : ℝ) = l)
    (ha₁ : (a (Fin.last (n + 1)) : ℝ) = u) (hb₁ : ∀ m, (b m (Fin.last (n + 1)) : ℝ) = u)
    (z : Fin (n + 2) → S)
    (h : ∀ i, Tendsto (fun m => (b m i : ℝ)) f (𝓝 (a i : ℝ))) :
    ∃ σ : ι → (Set.Icc l u ≃o Set.Icc l u),
      (∀ m x, timeMeshStep (b m) (hb₀ m) z (σ m x) = timeMeshStep a ha₀ z x) ∧
      Tendsto (fun m => ⨆ x, |(σ m x : ℝ) - x|) f (𝓝 0) := by
  let δ (m : ι) := ∑ i, |(b m i : ℝ) - a i|
  have hδ (m : ι) (i : Fin (n + 2)) : |(b m i : ℝ) - a i| ≤ δ m :=
    Finset.single_le_sum (fun (j : Fin (n + 2)) _ => abs_nonneg ((b m j : ℝ) - a j))
      (Finset.mem_univ i)
  have hd (i : Fin (n + 2)) : Tendsto (fun m => |(b m i : ℝ) - a i|) f (𝓝 0) := by
    have hs : Tendsto (fun m => (b m i : ℝ) - a i) f (𝓝 0) := by
      simpa only [sub_self] using
        (h i).sub (tendsto_const_nhds : Tendsto (fun _ : ι => (a i : ℝ)) f (𝓝 (a i : ℝ)))
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hs
  have hδT : Tendsto δ f (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hd i)
  choose σ hσ hbound using fun m =>
    exists_affine_step_alignment a (b m) ha (hb m) ha₀ (hb₀ m) ha₁ (hb₁ m) z (hδ m)
  refine ⟨σ, hσ, ?_⟩
  have : Nonempty (Set.Icc l u) := ⟨a 0⟩
  refine squeeze_zero (fun m => ?_) (fun m => ciSup_le (hbound m)) hδT
  have hbdd : BddAbove (Set.range (fun x : Set.Icc l u => |(σ m x : ℝ) - x|)) :=
    ⟨δ m, fun _ ⟨x, hx⟩ => hx ▸ hbound m x⟩
  exact (abs_nonneg ((σ m (a 0) : ℝ) - a 0)).trans (le_ciSup hbdd (a 0))

end Rhone.MarkovChain
