/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.TimeMeshHorizon
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Cadlag paths from finitely many extended arrival times -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def arrivalPrefixTimes {k : ℕ} (T : ℝ) (a : Fin k → WithTop ℝ) (n : Fin (k + 1)) :
    Fin n.val → ℝ :=
  fun i => (a (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)).untopD T

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def ValidArrivalPrefix {k : ℕ} (T : ℝ) (a : Fin k → WithTop ℝ) (n : Fin (k + 1)) : Prop :=
  (∀ i : Fin k, a i < (T : WithTop ℝ) ↔ i.val < n.val) ∧
    StrictMono (arrivalPrefixTimes T a n) ∧ ∀ i, 0 < arrivalPrefixTimes T a n i ∧
      arrivalPrefixTimes T a n i < T

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem validArrivalPrefix_unique {k : ℕ} {T : ℝ} {a : Fin k → WithTop ℝ}
    {n m : Fin (k + 1)} (hn : ValidArrivalPrefix T a n) (hm : ValidArrivalPrefix T a m) :
    n = m := by
  apply Fin.ext
  have hle (n m : Fin (k + 1)) (hn : ValidArrivalPrefix T a n)
      (hm : ValidArrivalPrefix T a m) : m.val ≤ n.val := by
    by_contra! h
    let i : Fin k := ⟨n.val, h.trans_le (Nat.le_of_lt_succ m.isLt)⟩
    exact (lt_irrefl n.val) ((hn.1 i).mp ((hm.1 i).mpr h))
  exact le_antisymm (hle m n hm hn) (hle n m hn hm)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def arrivalPrefixMarks {k : ℕ} {S : Type*} (T : ℝ) (a : Fin k → WithTop ℝ)
    (z : Fin (k + 1) → S) (n : Fin (k + 1)) : Fin (n.val + 2) → S := by
  classical
  exact Fin.lastCases
    (if h : n.val < k then
      if a ⟨n.val, h⟩ = (T : WithTop ℝ) then z ⟨n.val + 1, Nat.succ_lt_succ h⟩ else z n
    else z n)
    (fun i => z (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) i))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def finiteArrivalPiece {k : ℕ} {S : Type*} [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) (a : Fin k → WithTop ℝ) (z : Fin (k + 1) → S)
    (n : Fin (k + 1)) (hn : ValidArrivalPrefix T a n) : D T S :=
  timeMeshPath (arrivalTimeMesh (arrivalPrefixTimes T a n) hT hn.2.1 hn.2.2)
    (arrivalPrefixMarks T a z n)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def constantArrivalPath {T : ℝ} {S : Type*} [TopologicalSpace S] (z : S) : D T S :=
  ⟨fun _ => z, ⟨fun _ => tendsto_const_nhds, fun _ => ⟨z, tendsto_const_nhds⟩⟩⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def finiteArrivalPath {k : ℕ} {S : Type*} [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) (a : Fin k → WithTop ℝ) (z : Fin (k + 1) → S) : D T S := by
  classical
  exact if h : ∃ n, ValidArrivalPrefix T a n then
    finiteArrivalPiece hT a z h.choose h.choose_spec else constantArrivalPath (z 0)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPath_eq_piece {k : ℕ} {S : Type*} [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    {n : Fin (k + 1)} (hn : ValidArrivalPrefix T a n) :
    finiteArrivalPath hT a z = finiteArrivalPiece hT a z n hn := by
  classical
  have h : ∃ n, ValidArrivalPrefix T a n := ⟨n, hn⟩
  rw [finiteArrivalPath, dite_eq_left h]
  obtain rfl := validArrivalPrefix_unique hn h.choose_spec
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem validArrivalPrefix_of_monotone {k : ℕ} {T : ℝ} {a : Fin k → WithTop ℝ}
    {n : Fin (k + 1)} (h0 : ∀ i, 0 < a i)
    (hstrict : ∀ i j, i < j → a j ≠ ⊤ → a i < a j)
    (hn : ∀ i : Fin k, a i < (T : WithTop ℝ) ↔ i.val < n.val) :
    ValidArrivalPrefix T a n := by
  have htop (i : Fin n.val) : a (Fin.castLE (Nat.le_of_lt_succ n.isLt) i) ≠ ⊤ :=
    ne_of_lt (((hn _).mpr i.isLt).trans_le le_top)
  have hcoe (i : Fin n.val) : ((arrivalPrefixTimes T a n i : ℝ) : WithTop ℝ) =
      a (Fin.castLE (Nat.le_of_lt_succ n.isLt) i) := by
    change (↑((a (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)).untopD T) : WithTop ℝ) = _
    lift a (Fin.castLE (Nat.le_of_lt_succ n.isLt) i) to ℝ using htop i with c hc
    rfl
  refine ⟨hn, ?_, fun i => ?_⟩
  · intro i j hij
    rw [← WithTop.coe_lt_coe, hcoe, hcoe]
    exact hstrict _ _ hij (htop j)
  · constructor
    · rw [← WithTop.coe_lt_coe, hcoe]
      exact h0 _
    · rw [← WithTop.coe_lt_coe, hcoe]
      exact (hn _).mpr i.isLt

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem arrivalPrefixMarks_eq_of_no_arrival_at_horizon {k : ℕ} {S : Type*}
    {T : ℝ} {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    (n : Fin (k + 1)) (h : ∀ i, a i ≠ (T : WithTop ℝ)) :
    arrivalPrefixMarks T a z n = Fin.lastCases (z n)
      (fun i => z (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) i)) := by
  unfold arrivalPrefixMarks
  split
  · rename_i hn
    rw [ite_eq_right (h ⟨n.val, hn⟩)]
  · rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_finiteArrivalPath {k : ℕ} {S ι : Type*} [MetricSpace S] {l : Filter ι}
    {T : ℝ} (hT : 0 < T) {a : Fin k → WithTop ℝ} {b : ι → Fin k → WithTop ℝ}
    {z : Fin (k + 1) → S} {w : ι → Fin (k + 1) → S} (ha : Monotone a)
    (h0 : ∀ i, 0 < a i) (hstrict : ∀ i j, i < j → a j ≠ ⊤ → a i < a j)
    (hno : ∀ i, a i ≠ (T : WithTop ℝ))
    (ht : ∀ i, Tendsto (b · i) l (𝓝 (a i))) (hm₀ : Tendsto (w · 0) l (𝓝 (z 0)))
    (hm : ∀ i : Fin k, a i < (T : WithTop ℝ) →
      Tendsto (fun m => w m i.succ) l (𝓝 (z i.succ))) :
    Tendsto (fun m => finiteArrivalPath hT (b m) (w m)) l
      (𝓝 (finiteArrivalPath hT a z)) := by
  classical
  obtain ⟨r, hr, hprefix, he, ht'⟩ := exists_eventually_same_finite_arrivals ha hno ht
  let n : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hvalid : ValidArrivalPrefix T a n :=
    validArrivalPrefix_of_monotone h0 hstrict hprefix
  have he' : ∀ᶠ m in l, ValidArrivalPrefix T (b m) n :=
    he.and (eventually_valid_arrivals hvalid.2.1 hvalid.2.2 ht')
  have hno' : ∀ᶠ m in l, ∀ i, b m i ≠ (T : WithTop ℝ) := eventually_all.mpr fun i => by
    rcases lt_or_gt_of_ne (hno i) with hi | hi
    · exact ((ht i).eventually_lt_const hi).mono fun _ h => h.ne
    · exact ((ht i).eventually_const_lt hi).mono fun _ h => h.ne'
  have hmark (i : Fin (n.val + 1)) :
      Tendsto (fun m => w m (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) i))
        l (𝓝 (z (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) i))) := by
    induction i using Fin.cases with
    | zero => exact hm₀
    | succ i =>
      let j : Fin k := Fin.castLE hr i
      exact hm j ((hprefix j).mpr i.isLt)
  have hm' (i : Fin (n.val + 2)) :
      Tendsto (fun m => arrivalPrefixMarks T (b m) (w m) n i) l
        (𝓝 (arrivalPrefixMarks T a z n i)) := by
    rw [arrivalPrefixMarks_eq_of_no_arrival_at_horizon z n hno]
    have hw : Tendsto (fun m => Fin.lastCases (motive := fun _ : Fin (n.val + 2) => S) (w m n)
        (fun j => w m (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) j)) i)
        l (𝓝 (Fin.lastCases (motive := fun _ : Fin (n.val + 2) => S) (z n)
          (fun j => z (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) j)) i)) := by
      induction i using Fin.lastCases with
      | last =>
        have he : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) (Fin.last n.val) = n :=
          Fin.ext rfl
        simpa only [Fin.lastCases_last, he] using hmark (Fin.last n.val)
      | cast j => simpa only [Fin.lastCases_castSucc] using hmark j
    exact hw.congr' (hno'.mono fun m hh => (congrFun
      (arrivalPrefixMarks_eq_of_no_arrival_at_horizon (w m) n hh) i).symm)
  have ht'' : ∀ i : Fin n.val, Tendsto (fun m => arrivalPrefixTimes T (b m) n i) l
      (𝓝 (arrivalPrefixTimes T a n i)) := ht'
  rw [finiteArrivalPath_eq_piece hT z hvalid]
  refine (tendsto_arrivalTimePath hT hvalid.2.1 hvalid.2.2 ht'' hm').congr' ?_
  filter_upwards [he'] with m hv
  rw [finiteArrivalPath_eq_piece hT (w m) hv, dite_eq_left hv.2]
  rfl


section Measurability

variable {k : ℕ} {S : Type*} [MeasurableSpace S]

local notation "Inputs" => (Fin k → WithTop ℝ) × (Fin (k + 1) → S)

private theorem measurable_prefixTimes_eval (T : ℝ) (n : Fin (k + 1)) (i : Fin n.val) :
    Measurable (fun p : Inputs => arrivalPrefixTimes T p.1 n i) :=
  (WithTop.measurable_untopD T).comp ((measurable_pi_apply _).comp measurable_fst)

private theorem measurableSet_validArrivalPrefix (T : ℝ) (n : Fin (k + 1)) :
    MeasurableSet {p : Inputs | ValidArrivalPrefix T p.1 n} := by
  have hprefix (i : Fin k) :
      MeasurableSet {p : Inputs | p.1 i < (T : WithTop ℝ) ↔ i.val < n.val} := by
    have hmeas : Measurable (fun p : Inputs => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h := measurableSet_lt hmeas (measurable_const (a := (T : WithTop ℝ)))
    by_cases hi : i.val < n.val
    · simpa only [hi, iff_true] using h
    · simpa only [hi, iff_false, Set.compl_ofPred] using h.compl
  have hstrict (i j : Fin n.val) :
      MeasurableSet {p : Inputs |
        i < j → arrivalPrefixTimes T p.1 n i < arrivalPrefixTimes T p.1 n j} := by
    by_cases hij : i < j
    · simpa only [hij, true_implies] using
        measurableSet_lt (measurable_prefixTimes_eval (S := S) T n i)
          (measurable_prefixTimes_eval (S := S) T n j)
    · simp [hij]
  have hb (i : Fin n.val) :
      MeasurableSet {p : Inputs |
        0 < arrivalPrefixTimes T p.1 n i ∧ arrivalPrefixTimes T p.1 n i < T} :=
    (measurableSet_lt measurable_const (measurable_prefixTimes_eval (S := S) T n i)).inter
      (measurableSet_lt (measurable_prefixTimes_eval (S := S) T n i) measurable_const)
  have hstrict' : MeasurableSet {p : Inputs | StrictMono (arrivalPrefixTimes T p.1 n)} := by
    convert (MeasurableSet.iInter fun i => .iInter (hstrict i)) using 1
    ext p
    simp only [StrictMono, Set.mem_ofPred_eq, Set.mem_iInter]
  have hp : MeasurableSet {p : Inputs | ∀ i : Fin k, p.1 i < (T : WithTop ℝ) ↔ i.val < n.val} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter hprefix
  have hb' : MeasurableSet {p : Inputs | ∀ i, 0 < arrivalPrefixTimes T p.1 n i ∧
      arrivalPrefixTimes T p.1 n i < T} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter hb
  exact hp.inter (hstrict'.inter hb')

private theorem measurable_arrivalPrefixMarks (T : ℝ) (n : Fin (k + 1)) :
    Measurable (fun p : Inputs => arrivalPrefixMarks T p.1 p.2 n) := by
  classical
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | cast j =>
    simp only [arrivalPrefixMarks, Fin.lastCases_castSucc]
    exact (measurable_pi_apply _).comp measurable_snd
  | last =>
    simp only [arrivalPrefixMarks, Fin.lastCases_last]
    have hn : Measurable (fun p : Inputs => p.2 n) := (measurable_pi_apply _).comp measurable_snd
    by_cases h : n.val < k
    · simp only [dite_eq_left h]
      exact Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst) measurable_const)
        ((measurable_pi_apply _).comp measurable_snd) hn
    · simp only [dite_eq_right h]
      exact hn

variable {T : ℝ} [MetricSpace S] [SecondCountableTopology S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

private theorem measurable_finiteArrivalPiece (hT : 0 < T) (n : Fin (k + 1)) :
    Measurable (fun p : {p : Inputs // ValidArrivalPrefix T p.1 n} =>
      finiteArrivalPiece hT p.val.1 p.val.2 n p.property) := by
  let X := {p : Inputs // ValidArrivalPrefix T p.1 n}
  let g (p : X) := arrivalTimeMesh (arrivalPrefixTimes T p.val.1 n) hT p.property.2.1 p.property.2.2
  have hg : Measurable g := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    apply Measurable.subtype_mk
    change Measurable (fun p : X => horizonTimes T (arrivalPrefixTimes T p.val.1 n) i)
    induction i using Fin.cases with
    | zero => simpa only [horizonTimes, Fin.cases_zero] using measurable_const
    | succ i =>
      simp only [horizonTimes, Fin.cases_succ]
      induction i using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last] using measurable_const
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        exact (measurable_prefixTimes_eval (S := S) T n j).comp measurable_subtype_coe
  have hz : Measurable (fun p : X => arrivalPrefixMarks T p.val.1 p.val.2 n) :=
    (measurable_arrivalPrefixMarks T n).comp measurable_subtype_coe
  exact continuous_timeMeshPath.measurable.comp (hg.prodMk hz)

omit [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)] in
private theorem continuous_constantArrivalPath (hT : 0 < T) :
    Continuous (constantArrivalPath (T := T) (S := S)) := by
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine (show LipschitzWith 1 (constantArrivalPath (T := T) (S := S)) from
    LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
  simpa only [NNReal.coe_one, one_mul, constantArrivalPath, coe_mk, ciSup_const] using
    (dist_le_iSup_dist (constantArrivalPath (T := T) x) (constantArrivalPath (T := T) y))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_finiteArrivalPath (hT : 0 < T) :
    Measurable (fun p : Inputs => finiteArrivalPath hT p.1 p.2) := by
  classical
  let r : Option (Fin (k + 1)) → Set Inputs
    | none => {p | ¬ ∃ n, ValidArrivalPrefix T p.1 n}
    | some n => {p | ValidArrivalPrefix T p.1 n}
  have hr : ∀ i, MeasurableSet (r i) := by
    intro i
    cases i with
    | none =>
      change MeasurableSet {p : Inputs | ¬ ∃ n, ValidArrivalPrefix T p.1 n}
      simp only [← Set.compl_ofPred, Set.ofPred_exists]
      exact (MeasurableSet.iUnion fun n => measurableSet_validArrivalPrefix T n).compl
    | some n => exact measurableSet_validArrivalPrefix T n
  have hcover : ⋃ i, r i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases hp : ∃ n, ValidArrivalPrefix T p.1 n
    · exact Set.mem_iUnion.mpr ⟨some hp.choose, hp.choose_spec⟩
    · exact Set.mem_iUnion.mpr ⟨none, hp⟩
  let g : (i : Option (Fin (k + 1))) → r i → D T S
    | none, p => constantArrivalPath (p.val.2 0)
    | some n, p => finiteArrivalPiece hT p.val.1 p.val.2 n p.property
  have hg : ∀ i, Measurable (g i) := by
    intro i
    cases i with
    | none =>
      exact (continuous_constantArrivalPath hT).measurable.comp
        (((measurable_pi_apply _).comp measurable_snd).comp measurable_subtype_coe)
    | some n => exact measurable_finiteArrivalPiece hT n
  have heq (i : Option (Fin (k + 1))) (p : r i) :
      g i p = finiteArrivalPath hT p.val.1 p.val.2 := by
    cases i with
    | none =>
      have hp : ¬ ∃ n, ValidArrivalPrefix T p.val.1 n := p.property
      simp only [g, finiteArrivalPath, dite_eq_right hp]
    | some n => exact (finiteArrivalPath_eq_piece hT p.val.2 p.property).symm
  have ha (i j) (p : Inputs) (hi : p ∈ r i) (hj : p ∈ r j) :
      g i ⟨p, hi⟩ = g j ⟨p, hj⟩ := (heq i ⟨p, hi⟩).trans (heq j ⟨p, hj⟩).symm
  have hcongr : Set.liftCover r g ha hcover = (fun p : Inputs => finiteArrivalPath hT p.1 p.2) := by
    funext p
    have hp : p ∈ ⋃ i, r i := hcover.symm ▸ Set.mem_univ p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [Set.liftCover_of_mem hi]
    exact heq i ⟨p, hi⟩
  exact hcongr ▸ measurable_liftCover r hr g hg ha hcover

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_finiteArrivalPath_of_ae_tendsto {Ω ι : Type*}
    [MeasurableSpace Ω] {l : Filter ι} [l.IsCountablyGenerated] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hT : 0 < T) {a : Ω → Fin k → WithTop ℝ}
    {b : ι → Ω → Fin k → WithTop ℝ} {z : Ω → Fin (k + 1) → S}
    {w : ι → Ω → Fin (k + 1) → S} (ha : AEMeasurable a μ)
    (hb : ∀ m, AEMeasurable (b m) μ) (hz : AEMeasurable z μ)
    (hw : ∀ m, AEMeasurable (w m) μ)
    (h : ∀ᵐ ω ∂μ, Monotone (a ω) ∧ (∀ i, 0 < a ω i) ∧
      (∀ i j, i < j → a ω j ≠ ⊤ → a ω i < a ω j) ∧
      (∀ i, a ω i ≠ (T : WithTop ℝ)) ∧
      (∀ i, Tendsto (fun m => b m ω i) l (𝓝 (a ω i))) ∧
      Tendsto (fun m => w m ω 0) l (𝓝 (z ω 0)) ∧
      ∀ i : Fin k, a ω i < (T : WithTop ℝ) →
        Tendsto (fun m => w m ω i.succ) l (𝓝 (z ω i.succ))) :
    TendstoInDistribution (fun m ω => finiteArrivalPath hT (b m ω) (w m ω)) l
      (fun ω => finiteArrivalPath hT (a ω) (z ω)) (fun _ => μ) μ := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun m => (measurable_finiteArrivalPath hT).comp_aemeasurable ((hb m).prodMk (hw m)))
    ((measurable_finiteArrivalPath hT).comp_aemeasurable (ha.prodMk hz)) ?_
  exact h.mono fun _ ⟨hmon, hpos, hstrict, hT', htime, hm₀, hm⟩ =>
    tendsto_finiteArrivalPath hT hmon hpos hstrict hT' htime hm₀ hm

end Measurability

end Rhone.MarkovChain
