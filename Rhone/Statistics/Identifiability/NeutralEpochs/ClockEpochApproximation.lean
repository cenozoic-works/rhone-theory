/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsSeparator
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochCorrection
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockNonsingularBlocks

/-! # Approximation and exact finite epoch compression of neutral clock moments -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset MeasureTheory Set
open scoped Interval NNReal Topology

private theorem inverse_lt_of_nonneg {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : cumIntensityInv ν x < cumIntensityInv ν y := by
  apply (hν.lt_cumIntensityInv_iff (hν.cumIntensityInv_mem x).1 y).mpr
  rw [hν.cumIntensity_cumIntensityInv hx]
  exact hxy

private noncomputable def inverseMeshPoint (ν : ℝ → ℝ) (δ : ℝ) (j : ℕ) :=
  cumIntensityInv ν (δ * j)

private noncomputable def inverseMeshSize (ν : ℝ → ℝ) (δ aTail : ℝ) (K j : ℕ) :=
  if j < K then (inverseMeshPoint ν δ (j + 1) - inverseMeshPoint ν δ j) / δ else aTail

private theorem inverseMesh_schedule {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) (K : ℕ) :
    IsEpochSchedule K (inverseMeshPoint ν δ) (inverseMeshSize ν δ aTail K) := by
  have hlt (j : ℕ) : inverseMeshPoint ν δ j < inverseMeshPoint ν δ (j + 1) := by
    apply inverse_lt_of_nonneg hν (by positivity)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self j) hδ
  constructor
  · simp only [inverseMeshPoint, Nat.cast_zero, mul_zero]
    exact (congrArg (cumIntensityInv ν) (cumIntensity_zero (ν := ν)).symm).trans
      (hν.cumIntensityInv_cumIntensity le_rfl)
  · intro j _
    exact hlt j
  · intro j hj
    by_cases he : j < K
    · simp only [inverseMeshSize, ite_eq_left he]
      exact div_pos (sub_pos.mpr (hlt j)) hδ
    · simpa [inverseMeshSize, he] using hTail

private theorem inverseMesh_intensity {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) {K j : ℕ} (hj : j ≤ K) :
    epochIntensity (inverseMeshPoint ν δ) (inverseMeshSize ν δ aTail K) j = δ * j := by
  let c := inverseMeshPoint ν δ
  have hs := inverseMesh_schedule hν hδ hTail K
  induction j with
  | zero => simp [epochIntensity]
  | succ j ih =>
    rw [epochIntensity_succ, ih (by omega), inverseMeshSize, ite_eq_left (by omega)]
    have hdiff : c (j + 1) - c j ≠ 0 := (sub_pos.mpr (hs.lt_succ j (by omega))).ne'
    change δ * (j : ℝ) + (c (j + 1) - c j) / ((c (j + 1) - c j) / δ) =
      δ * ((j + 1 : ℕ) : ℝ)
    rw [div_div_cancel₀ hdiff]
    push_cast
    ring

private theorem inverseMesh_cumIntensity_at_point {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) {K j : ℕ} (hj : j ≤ K) :
    cumIntensity (piecewiseSize K (inverseMeshPoint ν δ) (inverseMeshSize ν δ aTail K))
      (inverseMeshPoint ν δ j) = δ * j := by
  rw [cumIntensity_piecewiseSize_changePoint (inverseMesh_schedule hν hδ hTail K) hj,
    inverseMesh_intensity hν hδ hTail hj]

private theorem inverseMesh_cumIntensity_error {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) {K : ℕ}
    {t : ℝ} (ht : 0 ≤ t) (hcut : t ≤ inverseMeshPoint ν δ K) :
    |cumIntensity (piecewiseSize K (inverseMeshPoint ν δ) (inverseMeshSize ν δ aTail K)) t -
      cumIntensity ν t| ≤ δ := by
  let c := inverseMeshPoint ν δ
  let ν' := piecewiseSize K c (inverseMeshSize ν δ aTail K)
  have hν' := isSizeFunction_piecewiseSize (inverseMesh_schedule hν hδ hTail K)
  let j := ⌊cumIntensity ν t / δ⌋₊
  have hj₁ : δ * (j : ℝ) ≤ cumIntensity ν t := by
    have h := Nat.floor_le (div_nonneg (hν.cumIntensity_nonneg ht) hδ.le)
    have h' := (le_div_iff₀ hδ).mp h
    simpa [j, mul_comm] using h'
  have hj₂ : cumIntensity ν t < δ * ((j + 1 : ℕ) : ℝ) := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (cumIntensity ν t / δ))
    simpa [j, mul_comm] using h
  have hAt (e : ℕ) : cumIntensity ν (c e) = δ * e :=
    hν.cumIntensity_cumIntensityInv (by positivity)
  have hAt' (e : ℕ) (he : e ≤ K) : cumIntensity ν' (c e) = δ * e :=
    inverseMesh_cumIntensity_at_point hν hδ hTail he
  rcases hcut.eq_or_lt with hEq | hLt
  · rw [hEq, show inverseMeshPoint ν δ K = c K from rfl, hAt' K le_rfl, hAt K, sub_self, abs_zero]
    exact hδ.le
  have hIlt : cumIntensity ν t < δ * K := by
    rw [← hAt K]
    exact hν.strictMonoOn ht ((hν.cumIntensityInv_mem _).1) hLt
  have hjK : j < K := by
    apply_mod_cast (lt_of_mul_lt_mul_left (hj₁.trans_lt hIlt) hδ.le)
  have hleft : c j ≤ t := by
    by_contra! h
    have h' := (hν.lt_cumIntensityInv_iff ht (δ * j)).mp h
    exact (not_lt_of_ge hj₁) h'
  have hright : t < c (j + 1) := (hν.lt_cumIntensityInv_iff ht _).mpr hj₂
  have hL := hν'.strictMonoOn.monotoneOn ((hν.cumIntensityInv_mem _).1) ht hleft
  have hR := hν'.strictMonoOn ht ((hν.cumIntensityInv_mem _).1) hright
  change cumIntensity ν' (c j) ≤ cumIntensity ν' t at hL
  change cumIntensity ν' t < cumIntensity ν' (c (j + 1)) at hR
  rw [hAt' j hjK.le] at hL
  rw [hAt' (j + 1) (by omega)] at hR
  change |cumIntensity ν' t - cumIntensity ν t| ≤ δ
  apply abs_le.mpr
  push_cast at hj₂ hR
  constructor <;> linarith

private theorem exp_neg_sub_bound {r x y δ : ℝ} (hr : 0 ≤ r) (h : |y - x| ≤ δ) :
    |Real.exp (-(r * y)) - Real.exp (-(r * x))| ≤
      (Real.exp (r * δ) - 1) * Real.exp (-(r * x)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have he : 0 ≤ Real.exp (r * δ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr hδ))
  have hup (a b : ℝ) (hab : a - b ≤ δ) :
      Real.exp (-(r * b)) ≤ Real.exp (r * δ) * Real.exp (-(r * a)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hab hr]
  rcases le_total y x with hle | hle
  · have hf : Real.exp (-(r * x)) ≤ Real.exp (-(r * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle hr))
    rw [abs_of_nonneg (sub_nonneg.mpr hf), sub_mul, one_mul]
    exact sub_le_sub_right (hup x y (by linarith)) _
  · have hf : Real.exp (-(r * y)) ≤ Real.exp (-(r * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle hr))
    rw [abs_of_nonpos (sub_nonpos.mpr hf), neg_sub]
    calc
      _ ≤ (Real.exp (r * δ) - 1) * Real.exp (-(r * y)) := by
        rw [sub_mul, one_mul]
        exact sub_le_sub_right (hup y x h₂) _
      _ ≤ _ := mul_le_mul_of_nonneg_left hf he

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_approx_clockLaplace {ι : Type*} [Finite ι]
    (r : ι → ℝ) (hr : ∀ i, 1 ≤ r i) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      ∀ i, |clockLaplace (piecewiseSize K c a) (r i) - clockLaplace ν (r i)| < ε := by
  let : Fintype ι := Fintype.ofFinite ι
  let F (t : ℝ) := Real.exp (-cumIntensity ν t)
  let B := ∫ t in Ioi 0, F t
  let ρ := ε / (4 * (|B| + 1))
  let R := 1 + ∑ i, r i
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hR (i : ι) : r i ≤ R := by
    classical
    have hsum := single_le_sum (fun j _ => (zero_le_one.trans (hr j))) (mem_univ i)
    unfold R
    linarith
  have hopen : IsOpen {d : ℝ | Real.exp (R * d) - 1 < ρ} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : (0 : ℝ) ∈ {d : ℝ | Real.exp (R * d) - 1 < ρ} := by simpa using hρ
  obtain ⟨η, hη, hsubset⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsmall : Real.exp (R * δ) - 1 < ρ := hsubset (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    dsimp [δ]
    linarith)
  have hTend : Tendsto (fun u : ℝ => ∫ t in Ioi u, F t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hTend (ε / 4) (by positivity))
  let T := max 0 T₀
  have hT : 0 ≤ T := le_max_left _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (cumIntensity ν T / δ)
  let c := inverseMeshPoint ν δ
  let a := inverseMeshSize ν δ (ε / 4) K
  have haTail : 0 < ε / 4 := by positivity
  have hs : IsEpochSchedule K c a := inverseMesh_schedule hν hδ haTail K
  have hTcut : T < c K := by
    apply (hν.lt_cumIntensityInv_iff hT (δ * K)).mpr
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hK
  have hcut : 0 ≤ c K := hT.trans hTcut.le
  refine ⟨K, c, a, hs, fun i => ?_⟩
  let g (t : ℝ) := Real.exp (-(r i * cumIntensity ν t))
  let f (t : ℝ) := Real.exp (-(r i * cumIntensity (piecewiseSize K c a) t))
  have hri : 0 < r i := zero_lt_one.trans_le (hr i)
  have hg : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_mul_cumIntensity hν hI (hr i)
  have hf : IntegrableOn f (Ioi 0) := (integral_exp_neg_cumIntensity_piecewiseSize hs hri).1
  have hmono (t : ℝ) (ht : 0 ≤ t) : g t ≤ F t := by
    apply Real.exp_le_exp.mpr
    have ht' := hν.cumIntensity_nonneg ht
    linarith [mul_le_mul_of_nonneg_right (hr i) ht']
  let P := Ioc 0 (c K)
  let Q := Ioi (c K)
  have hP : P ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hQ : Q ⊆ Ioi 0 := Ioi_subset_Ioi hcut
  have hsplit {u : ℝ → ℝ} (hu : IntegrableOn u (Ioi 0)) :
      (∫ t in Ioi 0, u t) = (∫ t in P, u t) + ∫ t in Q, u t := by
    rw [← Ioc_union_Ioi_eq_Ioi hcut,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hu.mono_set hP) (hu.mono_set hQ)]
  have hpre : |(∫ t in P, f t) - (∫ t in P, g t)| ≤ ρ * |B| := by
    have hpbound (t : ℝ) (ht : t ∈ P) : |f t - g t| ≤ ρ * g t := by
      have hδt := inverseMesh_cumIntensity_error hν hδ haTail ht.1.le ht.2
      have hgδ := exp_neg_sub_bound hri.le hδt
      calc
        _ ≤ (Real.exp (r i * δ) - 1) * g t := hgδ
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact (sub_le_sub_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (hR i) hδ.le)) 1).trans hsmall.le
    rw [← integral_sub (hf.mono_set hP) (hg.mono_set hP)]
    calc
      _ ≤ ∫ t in P, |f t - g t| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict P) (fun t => f t - g t))
      _ ≤ ∫ t in P, ρ * g t :=
        setIntegral_mono_on (((hf.mono_set hP).sub (hg.mono_set hP)).abs)
          ((hg.mono_set hP).const_mul ρ) measurableSet_Ioc hpbound
      _ = ρ * ∫ t in P, g t := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hρ.le
        calc
          _ ≤ ∫ t in Ioi 0, g t := setIntegral_mono_set hg
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hP)
          _ ≤ B := setIntegral_mono_on hg hI measurableSet_Ioi (fun t ht => hmono t ht.le)
          _ ≤ |B| := le_abs_self _
  have htailf : |∫ t in Q, f t| ≤ ε / 4 := by
    have haK : a K = ε / 4 := by simp [a, inverseMeshSize]
    change |∫ t in Ioi (c K), Real.exp (-(r i * cumIntensity (piecewiseSize K c a) t))| ≤ ε / 4
    rw [(integral_exp_neg_cumIntensity_tail hs hri).2, haK, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ε / 4 / r i * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hE := inverseMesh_intensity hν hδ haTail (K := K) (j := K) le_rfl
        change epochIntensity c a K = δ * K at hE
        rw [hE]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hri.le (mul_nonneg hδ.le (Nat.cast_nonneg _))))
      _ ≤ _ := by
        rw [mul_one]
        apply (div_le_iff₀ hri).mpr
        linarith [mul_le_mul_of_nonneg_left (hr i) haTail.le]
  have htailg : |∫ t in Q, g t| < ε / 4 := by
    rw [abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    calc
      _ ≤ ∫ t in Q, F t := setIntegral_mono_on (hg.mono_set hQ)
        (hI.mono_set hQ) measurableSet_Ioi (fun t ht => hmono t (hcut.trans ht.le))
      _ ≤ ∫ t in Ioi T, F t := setIntegral_mono_set (hI.mono_set (Ioi_subset_Ioi hT))
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi hTcut.le))
      _ < _ := by
        have h := hT₀ T (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (integral_nonneg fun _ => (Real.exp_pos _).le)] at h
        exact h
  have hρB : ρ * |B| ≤ ε / 4 := by
    have h : ρ * |B| ≤ ρ * (|B| + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) hρ.le
    have he : ρ * (|B| + 1) = ε / 4 := by
      unfold ρ
      field_simp
    exact h.trans_eq he
  change |(∫ t in Ioi 0, f t) - (∫ t in Ioi 0, g t)| < ε
  rw [hsplit hf, hsplit hg]
  have he (x y z w : ℝ) : x + y - (z + w) = (x - z) + (y - w) := by ring
  rw [he]
  calc
    _ ≤ |(∫ t in P, f t) - (∫ t in P, g t)| + |(∫ t in Q, f t) - (∫ t in Q, g t)| :=
      abs_add_le _ _
    _ ≤ ρ * |B| + (|∫ t in Q, f t| + |∫ t in Q, g t|) :=
      add_le_add hpre (abs_sub _ _)
    _ < ε := by linarith

/-- Source: myers_fefferman_patterson2008, secs. 3–5; wakeley2009, sec. 3.2. -/
theorem exists_positive_epochs_approx_five_sfs {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) (θ : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      ∀ i, 0 < i → i < 5 →
        |(∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K c a) θ) -
          (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν θ)| < ε := by
  let rates : Fin 4 → ℝ := ![1, 3, 6, 10]
  have hr (j : Fin 4) : 1 ≤ rates j := by fin_cases j <;> norm_num [rates]
  let η := ε / (10 * ((θ : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K, c, a, hs, hm⟩ := exists_positive_epochs_approx_clockLaplace rates hr hν hI hη
  let ν' := piecewiseSize K c a
  have hν' : IsSizeFunction ν' := isSizeFunction_piecewiseSize hs
  have hI' : IntegrableOn (fun t => Real.exp (-cumIntensity ν' t)) (Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs (by norm_num : (0 : ℝ) < 1)).1
  have hmul : (θ : ℝ) * η < ε / 10 := by
    have he : ((θ : ℝ) + 1) * η = ε / 10 := by
      unfold η
      field_simp
    linarith
  have herr (j : Fin 4) : |(θ : ℝ) * clockLaplace ν' (rates j) -
      (θ : ℝ) * clockLaplace ν (rates j)| < ε / 10 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg θ)]
    exact (mul_le_mul_of_nonneg_left (hm j).le (NNReal.coe_nonneg θ)).trans_lt hmul
  have he₁ := abs_lt.mp (herr 0)
  have he₃ := abs_lt.mp (herr 1)
  have he₆ := abs_lt.mp (herr 2)
  have he₁₀ := abs_lt.mp (herr 3)
  change - (ε / 10) < (θ : ℝ) * clockLaplace ν' 1 - (θ : ℝ) * clockLaplace ν 1 ∧
    (θ : ℝ) * clockLaplace ν' 1 - (θ : ℝ) * clockLaplace ν 1 < ε / 10 at he₁
  change - (ε / 10) < (θ : ℝ) * clockLaplace ν' 3 - (θ : ℝ) * clockLaplace ν 3 ∧
    (θ : ℝ) * clockLaplace ν' 3 - (θ : ℝ) * clockLaplace ν 3 < ε / 10 at he₃
  change - (ε / 10) < (θ : ℝ) * clockLaplace ν' 6 - (θ : ℝ) * clockLaplace ν 6 ∧
    (θ : ℝ) * clockLaplace ν' 6 - (θ : ℝ) * clockLaplace ν 6 < ε / 10 at he₆
  change - (ε / 10) < (θ : ℝ) * clockLaplace ν' 10 - (θ : ℝ) * clockLaplace ν 10 ∧
    (θ : ℝ) * clockLaplace ν' 10 - (θ : ℝ) * clockLaplace ν 10 < ε / 10 at he₁₀
  obtain ⟨ha, hb, hc, hd⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI θ
  obtain ⟨ha', hb', hc', hd'⟩ := variableSizeMarkedLaw_five_bin_formulas hν' hI' θ
  refine ⟨K, c, a, hs, fun i hi hin => ?_⟩
  change |(∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν' θ) -
    (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν θ)| < ε
  apply abs_lt.mpr
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · rw [ha, ha']
    constructor <;> linarith only [he₁.1, he₁.2, he₃.1, he₃.2, he₆.1, he₆.2, he₁₀.1, he₁₀.2, hε]
  · rw [hb, hb']
    constructor <;> linarith only [he₁.1, he₁.2, he₃.1, he₃.2, he₆.1, he₆.2, he₁₀.1, he₁₀.2, hε]
  · rw [hc, hc']
    constructor <;> linarith only [he₁.1, he₁.2, he₃.1, he₃.2, he₆.1, he₆.2, he₁₀.1, he₁₀.2, hε]
  · rw [hd, hd']
    constructor <;> linarith only [he₁.1, he₁.2, he₃.1, he₃.2, he₆.1, he₆.2, he₁₀.1, he₁₀.2, hε]

end Rhone.Statistics.Identifiability

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory Set
open scoped Interval Topology NNReal

private theorem inverseMesh_grid {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) {K j : ℕ} (hj : j ≤ K) :
    gridChangePoint (fun e : ℕ => δ * e) (inverseMeshSize ν δ aTail K) j =
      inverseMeshPoint ν δ j := by
  let a := inverseMeshSize ν δ aTail K
  let c := inverseMeshPoint ν δ
  have hs := inverseMesh_schedule hν hδ hTail K
  rw [← gridChangePoint_epochIntensity hs hj]
  simp only [gridChangePoint]
  apply sum_congr rfl
  intro e he
  have h := Finset.mem_range.mp he
  rw [inverseMesh_intensity hν hδ hTail (K := K) (by omega : e + 1 ≤ K),
    inverseMesh_intensity hν hδ hTail (K := K) (by omega : e ≤ K)]

private theorem mesh_preserves_size {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {δ aTail : ℝ} (hδ : 0 < δ) (hTail : 0 < aTail) (K : ℕ) :
    piecewiseSize K (gridChangePoint (fun j : ℕ => δ * j) (inverseMeshSize ν δ aTail K))
      (inverseMeshSize ν δ aTail K) =
    piecewiseSize K (inverseMeshPoint ν δ) (inverseMeshSize ν δ aTail K) := by
  funext t
  unfold piecewiseSize
  congr 2
  refine filter_congr fun e he => ?_
  have h := Finset.mem_range.mp he
  rw [inverseMesh_grid hν hδ hTail (by omega : e + 1 ≤ K)]

private theorem epochBlockMoment_eq_integral {m K : ℕ} (r : Fin m → ℝ) (i j : Fin m)
    (hr : 0 < r i) {c a x : ℕ → ℝ} (h : IsEpochSchedule K c a)
    (hx : ∀ e ≤ K, x e = epochIntensity c a e)
    (label : ℕ → Option (Fin m)) {s u : ℕ} (hsu : s ≤ u) (hu : u ≤ K)
    (hl : ∀ e, label e = some j ↔ e ∈ Finset.Ico s u) :
    epochBlockMomentResponse r K x a label i j =
      ∫ t in c s..c u, Real.exp (-(r i * cumIntensity (piecewiseSize K c a) t)) := by
  let f (e : ℕ) := a e * (epochWeight K x (r i) e / r i)
  have hsu' : s ≤ K := hsu.trans hu
  change (∑ e ∈ range (K + 1), if label e = some j then f e else 0) = _
  simp_rw [hl]
  rw [← sum_filter]
  have hfilter : (range (K + 1)).filter (fun e => e ∈ Finset.Ico s u) = Finset.Ico s u := by
    ext e
    simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter, sum_Ico_eq_sub _ hsu]
  have he (v : ℕ) (hv : v ≤ K) :
      ∑ e ∈ range v, f e =
        ∫ t in 0..c v, Real.exp (-(r i * cumIntensity (piecewiseSize K c a) t)) := by
    rw [integral_exp_neg_cumIntensity_prefix h hv hr.ne']
    apply sum_congr rfl
    intro e he
    have hpos := Finset.mem_range.mp he
    unfold f epochWeight
    rw [ite_eq_left (by omega), hx e (by omega), hx (e + 1) (by omega)]
    ring
  rw [he s hsu', he u hu]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_neg_cumIntensity (isSizeFunction_piecewiseSize h) (r i)
      le_rfl (h.nonneg hsu'))
    (intervalIntegrable_exp_neg_cumIntensity (isSizeFunction_piecewiseSize h) (r i)
      (h.nonneg hsu') (h.nonneg hu))
  linarith only [hadj]

private theorem mesh_integrals_tendsto {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0))
    {δ aTail : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (haTail : ∀ n, 0 < aTail n)
    (hδ₁ : ∀ n, δ n ≤ 1) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK : Tendsto (fun n => δ n * (K n : ℝ)) atTop atTop)
    {r : ℝ} (hr : 1 ≤ r) {S : Set ℝ} (hS : MeasurableSet S) (hS₀ : S ⊆ Ioi 0) :
    Tendsto (fun n => ∫ t in S ∩ Iic (inverseMeshPoint ν (δ n) (K n)),
      Real.exp (-(r * cumIntensity (piecewiseSize (K n) (inverseMeshPoint ν (δ n))
        (inverseMeshSize ν (δ n) (aTail n) (K n))) t))) atTop
      (𝓝 (∫ t in S, Real.exp (-(r * cumIntensity ν t)))) := by
  let c (n : ℕ) := inverseMeshPoint ν (δ n)
  let ξ (n : ℕ) := piecewiseSize (K n) (c n) (inverseMeshSize ν (δ n) (aTail n) (K n))
  let g (t : ℝ) := Real.exp (-(r * cumIntensity ν t))
  let f (n : ℕ) (t : ℝ) := Real.exp (-(r * cumIntensity (ξ n) t))
  let F (n : ℕ) := (Iic (c n (K n))).indicator (f n)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hξ (n : ℕ) := isSizeFunction_piecewiseSize (inverseMesh_schedule hν (hδ n) (haTail n) (K n))
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict S) := by
    let fm (t : ℝ) := Real.exp (-(r * cumIntensity (ξ n) (max 0 t)))
    have hm : Measurable fm :=
      Real.continuous_exp.measurable.comp (((hξ n).measurable_cumIntensity_max).const_mul r).neg
    apply ((hm.indicator (s := Iic (c n (K n))) measurableSet_Iic).aestronglyMeasurable).congr
    filter_upwards [ae_restrict_mem hS] with t ht
    have he : fm t = f n t := by unfold fm f; rw [max_eq_right (hS₀ ht).le]
    unfold F
    by_cases ht' : t ∈ Iic (c n (K n))
    · simp only [indicator_of_mem ht', he]
    · simp only [indicator_of_notMem ht']
  have hg : IntegrableOn g S := (integrableOn_exp_neg_mul_cumIntensity hν hI hr).mono_set hS₀
  have hcap (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ n in atTop, t ≤ c n (K n) :=
    (hK.eventually (eventually_gt_atTop (cumIntensity ν t))).mono fun n hn =>
      ((hν.lt_cumIntensityInv_iff ht _).mpr hn).le
  have hnorm (n : ℕ) : ∀ᵐ t ∂volume.restrict S, ‖F n t‖ ≤ Real.exp r * g t := by
    filter_upwards [ae_restrict_mem hS] with t ht
    change ‖(Iic (c n (K n))).indicator (f n) t‖ ≤ _
    by_cases he : t ∈ Iic (c n (K n))
    · have hclose := inverseMesh_cumIntensity_error hν (hδ n) (haTail n) (hS₀ ht).le he
      have hm := (abs_le.mp hclose).1
      rw [indicator_of_mem he, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp [f, g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hleft := mul_le_mul_of_nonneg_left hm hr₀
      have hright := mul_le_mul_of_nonneg_left (hδ₁ n) hr₀
      linarith
    · rw [indicator_of_notMem he, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpoint : ∀ᵐ t ∂volume.restrict S, Tendsto (fun n => F n t) atTop (𝓝 (g t)) := by
    filter_upwards [ae_restrict_mem hS] with t ht
    have ht₀ := (hS₀ ht).le
    have hc := hcap t ht₀
    have hdist : Tendsto (fun n => dist (cumIntensity (ξ n) t) (cumIntensity ν t)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ₀
      · exact Filter.Eventually.of_forall fun n => dist_nonneg
      · filter_upwards [hc] with n hn
        rw [Real.dist_eq]
        exact inverseMesh_cumIntensity_error hν (hδ n) (haTail n) ht₀ hn
    have htend := tendsto_iff_dist_tendsto_zero.mpr hdist
    have he := (Real.continuous_exp.continuousAt.tendsto.comp ((htend.const_mul r).neg))
    apply he.congr'
    filter_upwards [hc] with n hn
    exact (indicator_of_mem (s := Iic (c n (K n))) (f := f n) hn).symm
  have hmain := tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
    (F := F) (f := g) (fun t => Real.exp r * g t)
    hmeas (hg.const_mul _) hnorm hpoint
  apply hmain.congr'
  apply Filter.Eventually.of_forall
  intro n
  change (∫ t in S, (Iic (c n (K n))).indicator (f n) t) =
    (∫ t in S ∩ Iic (c n (K n)), f n t)
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm]

/-- Source: myers_fefferman_patterson2008, secs. 3–5; griffiths_tavare1994, sec. 2. -/
theorem exists_positive_epochs_exact_clockLaplace {m : ℕ} (r : Fin m → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hri : Function.Injective r) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      ∀ i, clockLaplace (piecewiseSize K c a) (r i) = clockLaplace ν (r i) := by
  classical
  have hr₀ (i : Fin m) : 0 < r i := zero_lt_one.trans_le (hr i)
  have hInv (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hInv₀ : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hInvRight : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hInv₀
      (Filter.Eventually.of_forall hInv)
  obtain ⟨ℓ, hL⟩ := (hInvRight.eventually
    (eventually_isUnit_det_clockWindowMomentMatrix hν r hr₀ hri)).exists
  let L := ℓ + 1
  let w : ℝ := 1 / ((ℓ : ℝ) + 1)
  let B (n : ℕ) := L * (n + 1)
  let δ (n : ℕ) : ℝ := 1 / B n
  let τ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K (n : ℕ) := (m + n + 1) * B n
  let x (n e : ℕ) := δ n * e
  let c (n : ℕ) := inverseMeshPoint ν (δ n)
  let a (n : ℕ) := inverseMeshSize ν (δ n) (τ n) (K n)
  let ξ (n : ℕ) := piecewiseSize (K n) (c n) (a n)
  have hL₀ : 0 < L := Nat.succ_pos _
  have hB (n : ℕ) : 0 < B n := Nat.mul_pos hL₀ (Nat.succ_pos _)
  have hB₁ (n : ℕ) : n + 1 ≤ B n := by
    have h := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hL₀)
    simpa [B] using h
  have hδ (n : ℕ) : 0 < δ n := one_div_pos.mpr (by exact_mod_cast hB n)
  have hδ₁ (n : ℕ) : δ n ≤ 1 :=
    (div_le_iff₀ (by exact_mod_cast hB n)).mpr (by
      simp only [one_mul]
      exact_mod_cast Nat.succ_le_of_lt (hB n))
  have hδ₀ : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun n => w * τ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv₀.const_mul w
    apply h.congr
    intro n
    unfold w τ δ B L
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_div, _root_.mul_inv_rev]
    ring
  have hK : Tendsto (fun n => δ n * (K n : ℝ)) atTop atTop := by
    have h : Tendsto (fun n : ℕ => ((n + (m + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
    apply h.congr
    intro n
    unfold K δ
    push_cast
    field_simp [show (B n : ℝ) ≠ 0 from (by exact_mod_cast hB n : (0 : ℝ) < B n).ne']
    ring
  have hs (n : ℕ) : IsEpochSchedule (K n) (c n) (a n) := inverseMesh_schedule hν (hδ n) (hInv n) _
  have hxi (n : ℕ) : piecewiseSize (K n) (gridChangePoint (x n) (a n)) (a n) = ξ n :=
    mesh_preserves_size hν (hδ n) (hInv n) (K n)
  have hY : Tendsto (fun n i => clockLaplace
      (piecewiseSize (K n) (gridChangePoint (x n) (a n)) (a n)) (r i)) atTop
      (𝓝 (fun i => clockLaplace ν (r i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hpre := mesh_integrals_tendsto hν hI hδ hInv hδ₁ hδ₀ K hK (hr i)
      (S := Ioi 0) measurableSet_Ioi (Subset.rfl)
    have htail : Tendsto (fun n => ∫ t in Ioi (c n (K n)),
        Real.exp (-(r i * cumIntensity (ξ n) t))) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hInv₀
      · intro n
        exact integral_nonneg fun _ => (Real.exp_pos _).le
      · intro n
        change (∫ t in Ioi (c n (K n)),
          Real.exp (-(r i * cumIntensity (piecewiseSize (K n) (c n) (a n)) t))) ≤ τ n
        rw [(integral_exp_neg_cumIntensity_tail (hs n) (hr₀ i)).2]
        have hA : a n (K n) = τ n := by simp [a, inverseMeshSize]
        have hE : epochIntensity (c n) (a n) (K n) = δ n * K n :=
          inverseMesh_intensity hν (hδ n) (hInv n) le_rfl
        rw [hA, hE]
        calc
          _ ≤ τ n / r i * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (hr₀ i).le (mul_nonneg (hδ n).le (Nat.cast_nonneg _)))))
            (div_nonneg (hInv n).le (hr₀ i).le)
          _ ≤ _ := by
            rw [mul_one]
            exact (div_le_iff₀ (hr₀ i)).mpr (by
              linarith [mul_le_mul_of_nonneg_left (hr i) (hInv n).le])
    have h := hpre.add htail
    simp only [add_zero] at h
    refine h.congr (fun n => ?_)
    rw [hxi n, clockLaplace]
    have hcut := (hs n).nonneg (le_refl (K n))
    have hint := (integral_exp_neg_cumIntensity_piecewiseSize (hs n) (hr₀ i)).1
    change (∫ t in Ioc 0 (c n (K n)), Real.exp (-(r i * cumIntensity (ξ n) t))) +
      (∫ t in Ioi (c n (K n)), Real.exp (-(r i * cumIntensity (ξ n) t))) = _
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hcut)),
      Ioc_union_Ioi_eq_Ioi hcut]
  let lo (n : ℕ) (j : Fin m) := j.val * B n
  let hi (n : ℕ) (j : Fin m) := lo n j + (n + 1)
  have hhi (n : ℕ) (j : Fin m) : hi n j ≤ K n := by
    calc
      _ ≤ (j.val + 1) * B n := by
        unfold hi lo
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (hB₁ n) _
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
  have hsep (n : ℕ) (j k : Fin m) (hjk : j < k) : hi n j ≤ lo n k := by
    calc
      _ ≤ (j.val + 1) * B n := by
        unfold hi lo
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (hB₁ n) _
      _ ≤ _ := Nat.mul_le_mul_right _ (by exact hjk)
  let label (n e : ℕ) : Option (Fin m) :=
    if h : ∃ j, e ∈ Finset.Ico (lo n j) (hi n j) then some h.choose else none
  have hlabel (n e : ℕ) (j : Fin m) : label n e = some j ↔ e ∈ Finset.Ico (lo n j) (hi n j) := by
    unfold label
    by_cases h : ∃ j, e ∈ Finset.Ico (lo n j) (hi n j)
    · rw [dite_eq_left h, Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hj
        have hk := Finset.mem_Ico.mp h.choose_spec
        have hj' := Finset.mem_Ico.mp hj
        rcases lt_trichotomy h.choose j with hlt | he | hgt
        · exact False.elim ((not_le_of_gt hk.2) (hj'.1.trans' (hsep n _ _ hlt)))
        · exact he
        · exact False.elim ((not_le_of_gt hj'.2) (hk.1.trans' (hsep n _ _ hgt)))
    · rw [dite_eq_right h]
      simp only [reduceCtorEq, false_iff]
      intro hh
      exact h ⟨j, hh⟩
  have hLo (n : ℕ) (j : Fin m) : c n (lo n j) = clockWindowEndpoint ν j 0 := by
    unfold c inverseMeshPoint lo δ clockWindowEndpoint
    congr 1
    push_cast
    field_simp [show (B n : ℝ) ≠ 0 from (by exact_mod_cast hB n : (0 : ℝ) < B n).ne']
    ring
  have hHi (n : ℕ) (j : Fin m) : c n (hi n j) = clockWindowEndpoint ν j w := by
    unfold c inverseMeshPoint hi lo δ clockWindowEndpoint w B L
    congr 1
    push_cast
    field_simp
  have hlim : Tendsto (fun n => epochBlockMomentResponse r (K n) (x n) (a n) (label n))
      atTop (𝓝 (clockWindowMomentMatrix ν r w)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let P := clockWindowEndpoint ν j 0
    let Q := clockWindowEndpoint ν j w
    have hPQ : P ≤ Q := by
      change clockWindowEndpoint ν j 0 ≤ clockWindowEndpoint ν j w
      rw [← hLo 0 j, ← hHi 0 j]
      exact (hs 0).mono (by simp [hi]) (hhi 0 j)
    have hP : 0 ≤ P := (hν.cumIntensityInv_mem _).1
    have hp := mesh_integrals_tendsto hν hI hδ hInv hδ₁ hδ₀ K hK (hr i)
      (S := Ioc P Q) measurableSet_Ioc (fun _ ht => hP.trans_lt ht.1)
    change Tendsto _ atTop (𝓝 (∫ t in P..Q, Real.exp (-(r i * cumIntensity ν t))))
    rw [intervalIntegral.integral_of_le hPQ]
    refine hp.congr (fun n => ?_)
    rw [epochBlockMoment_eq_integral r i j (hr₀ i) (hs n)
      (fun e he => (inverseMesh_intensity hν (hδ n) (hInv n) (K := K n) he).symm)
      (label n) (by simp [hi]) (hhi n j) (fun e => hlabel n e j),
      hLo n j, hHi n j, intervalIntegral.integral_of_le hPQ]
    have hQ : Q ≤ c n (K n) := by
      change clockWindowEndpoint ν j w ≤ _
      rw [← hHi n j]
      exact (hs n).mono (hhi n j) le_rfl
    have hsub : Ioc P Q ⊆ Iic (c n (K n)) := fun _ ht => ht.2.trans hQ
    rw [inter_eq_left.mpr hsub]
  apply exists_exact_epoch_clock_of_block_response_limit r hr₀ K x a label
    (fun n => by simp [x])
    (fun n e he => by
      unfold x
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self e) (hδ n))
    (fun n => (hs n).size_pos) hY
    (isUnit_iff_ne_zero.mp hL) hlim

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_exact_neutral_sfs_up_to {n : ℕ} (hn : 2 ≤ n) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      ∀ {m : ℕ}, m ≤ n → ∀ (θ : ℝ≥0) {i : ℕ}, 1 ≤ i → i < m →
        (∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m (piecewiseSize K c a) θ) =
          ∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m ν θ := by
  let r (i : Fin (n - 1)) : ℝ := (coalRate (i.val + 2) : ℝ)
  have hrate (k : ℕ) : (coalRate (k + 2) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
    unfold coalRate
    push_cast
    ring
  have hr (i : Fin (n - 1)) : 1 ≤ r i := by
    change 1 ≤ (coalRate (i.val + 2) : ℝ)
    rw [hrate]
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val, sq_nonneg (i.val : ℝ)]
  have hstrict : StrictMono r := by
    intro i j h
    change (coalRate (i.val + 2) : ℝ) < (coalRate (j.val + 2) : ℝ)
    rw [hrate, hrate]
    have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
    have h := mul_lt_mul_of_pos_right
      (show (i.val : ℝ) + 2 < j.val + 2 by linarith) (by positivity : 0 < (i.val : ℝ) + 1)
    have h' := mul_le_mul_of_nonneg_left
      (show (i.val : ℝ) + 1 ≤ j.val + 1 by linarith) (by positivity : 0 ≤ (j.val : ℝ) + 2)
    linarith [h.trans_le h']
  obtain ⟨K, c, a, hs, hm⟩ := exists_positive_epochs_exact_clockLaplace r hr hstrict.injective hν hI
  have hI' : IntegrableOn
      (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t)) (Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs (by norm_num : (0 : ℝ) < 1)).1
  refine ⟨K, c, a, hs, fun {m} hmn θ {i} hi hin => ?_⟩
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace (isSizeFunction_piecewiseSize hs) hI' hi hin θ,
    variableSizeMarkedLaw_sfs_mean_clockLaplace hν hI hi hin θ]
  congr 1
  apply sum_congr rfl
  intro k hk
  congr 1
  apply sum_congr rfl
  intro j hj
  have hkj := (Finset.mem_Icc.mp hj).1
  have hkn := (Finset.mem_Icc.mp hj).2
  have h₂ := (Finset.mem_Icc.mp hk).1
  let q : Fin (n - 1) := ⟨j - 2, by omega⟩
  have hq : r q = (coalRate j : ℝ) := by
    change (coalRate (j - 2 + 2) : ℝ) = _
    rw [Nat.sub_add_cancel (by omega)]
  rw [← hq, hm q]

/-- Source: wakeley2009, sec. 3.2. -/
theorem exists_positive_epochs_exact_neutral_sfs {n : ℕ} (hn : 2 ≤ n) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      ∀ (θ : ℝ≥0) {i : ℕ}, 1 ≤ i → i < n →
        (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) =
          ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ := by
  obtain ⟨K, c, a, hs, hm⟩ := exists_positive_epochs_exact_neutral_sfs_up_to hn hν hI
  exact ⟨K, c, a, hs, hm le_rfl⟩

end Rhone.Statistics.Identifiability
