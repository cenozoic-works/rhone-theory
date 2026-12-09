module

public import Rhone.Probability.StructuredFlemingViotCylinder
public import Rhone.MarkovChain.Semigroup
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Martingale.Basic

@[expose] public section
noncomputable section
namespace Rhone.Probability.StructuredFlemingViotHorizon
open Finset Set MeasureTheory
open StructuredFlemingViotCylinder Rhone.MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S]

def Counts (S : Type*) [Fintype S] (D : ℕ) := {n : S → ℕ // ∑ i, n i ≤ D}

instance (D : ℕ) : DecidableEq (Counts S D) :=
  inferInstanceAs (DecidableEq {n : S → ℕ // ∑ i, n i ≤ D})

instance (D : ℕ) : Fintype (Counts S D) := by
  let f (n : Counts S D) (i : S) : Fin (D+1) :=
    ⟨n.val i, Nat.lt_succ_of_le ((single_le_sum (fun j _ => Nat.zero_le (n.val j)) (mem_univ i)).trans n.property)⟩
  apply Fintype.ofInjective f
  intro n m h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

theorem sum_lower_le (n : S → ℕ) (i : S) (k : ℕ) :
    ∑ j, lower n i k j ≤ ∑ j, n j := by
  apply sum_le_sum
  intro j _
  by_cases h : j=i
  · subst j
    simp [lower]
  · simp [lower,h]

theorem sum_lower_one (n : S → ℕ) (i : S) (hi : 1≤n i) :
    (∑ j, lower n i 1 j)+1 = ∑ j, n j := by
  unfold lower
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← sum_erase_add univ n (mem_univ i)]
  omega

theorem sum_raise_one (n : S → ℕ) (i : S) :
    ∑ j, raise n i 1 j = (∑ j, n j)+1 := by
  unfold raise
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← sum_erase_add univ n (mem_univ i)]
  omega

def merge {D : ℕ} (n : Counts S D) (i : S) : Counts S D :=
  ⟨lower n.val i 1, (sum_lower_le _ _ _).trans n.property⟩

def migrate {D : ℕ} (n : Counts S D) (i j : S) : Counts S D :=
  if h : 1≤n.val i then
    ⟨move n.val i j, by
      unfold move
      rw [sum_raise_one,sum_lower_one _ _ h]
      exact n.property⟩
  else n

def jumpEntry {E : Type*} [DecidableEq E] (r : ℝ) (fromState toState y : E) : ℝ :=
  r*((if y=toState then 1 else 0)-(if y=fromState then 1 else 0))

open scoped BigOperators in
theorem sum_jumpEntry {E : Type*} [Fintype E] [DecidableEq E] (r : ℝ) (a b : E) :
    ∑ y, jumpEntry r a b y = 0 := by
  simp [jumpEntry,mul_sub,sum_sub_distrib]

theorem jumpEntry_action {E : Type*} [Fintype E] [DecidableEq E] (r : ℝ) (a b : E)
    (F : E → ℝ) :
    (∑ y, jumpEntry r a b y * F y) = r*(F b-F a) := by
  unfold jumpEntry
  simp [mul_sub,sub_mul,ite_mul,sum_sub_distrib]

def localRate {D : ℕ} (n : Counts S D) (i : S) : ℝ :=
  (n.val i : ℝ)*(n.val i-1 : ℕ)/2

def Q {D : ℕ} (q : S → S → ℝ) : Matrix (Counts S D) (Counts S D) ℝ := fun n y =>
  (∑ i, jumpEntry (localRate n i) n (merge n i) y) +
    ∑ i, ∑ j, jumpEntry (q i j * n.val i) n (migrate n i j) y

def spatialChain (D : ℕ) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j) : RateChain (Counts S D) where
  Q := Q q
  off_diag_nonneg n y h := by
    unfold Q
    have hg (r : ℝ) (hr : 0≤r) (m : Counts S D) : 0≤jumpEntry r n m y := by
      unfold jumpEntry
      rw [ite_eq_right h.symm,sub_zero]
      exact mul_nonneg hr (by split_ifs <;> norm_num)
    exact add_nonneg
      (sum_nonneg fun i _ => hg _ (by unfold localRate; positivity) _)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => hg _ (mul_nonneg (hq i j) (by positivity)) _)
  row_sum n := by
    unfold Q
    rw [sum_add_distrib,sum_comm,sum_comm (t := (univ : Finset S))]
    have hr (i : S) : ∑ y, ∑ j, jumpEntry (q i j * n.val i) n (migrate n i j) y = 0 := by
      rw [sum_comm]
      simp only [sum_jumpEntry,sum_const_zero]
    simp only [sum_jumpEntry,hr,sum_const_zero,add_zero]

def H {D : ℕ} (z : State S) (n : Counts S D) : ℝ := sampleCylinder z n.val

theorem chain_action {D : ℕ} (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    (z : State S) (n : Counts S D) :
    ∑ y, (spatialChain D q hq).Q n y * H z y = generator q z n.val := by
  rw [measure_cylinder_duality]
  change (∑ y, Q q n y * H z y) = _
  unfold Q
  simp only [add_mul,sum_add_distrib,sum_mul]
  have hr (i : S) :
      (∑ y, ∑ j, jumpEntry (q i j * n.val i) n (migrate n i j) y * H z y) =
        ∑ j, q i j * ((n.val i : ℝ)*(sampleCylinder z (move n.val i j)-sampleCylinder z n.val)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [jumpEntry_action]
    by_cases hi : 1≤n.val i
    · simp [H,migrate,hi,mul_assoc]
    · have hz : n.val i = 0 := by omega
      simp [hz]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [jumpEntry_action]
    rfl
  · rw [sum_comm]
    exact sum_congr rfl (fun i _ => hr i)

omit [Fintype S] [DecidableEq S] in
theorem terminal_ode_duality {E : Type*} [Fintype E] [DecidableEq E]
    (R : RateChain E) (m : ℝ → E → ℝ) (T : ℝ) (hT : 0≤T)
    (hc : ∀ a, Continuous (fun t => m t a))
    (hd : ∀ t, 0≤t → ∀ a,
      HasDerivWithinAt (fun s => m s a) (∑ b, R.Q a b*m t b) (Ici t) t) (a : E) :
    m T a = ∑ b, R.semigroup T a b*m 0 b := by
  let w (t : ℝ) := ∑ b, R.semigroup (T-t) a b*m t b
  have hwC : Continuous w := by
    unfold w
    exact continuous_finsetSum _ (fun b _ =>
      (continuous_iff_continuousAt.mpr (fun r => (R.hasDerivAt_semigroup r a b).continuousAt)).comp
        (continuous_const.sub continuous_id) |>.mul (hc b))
  have hw0 (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt w 0 (Ici t) t := by
    have hP (b : E) : HasDerivAt (fun s : ℝ => R.semigroup (T-s) a b)
        (-(R.semigroup (T-t) * R.Q) a b) t := by
      simpa only [Function.comp_def,mul_neg_one] using
        (R.hasDerivAt_semigroup (T-t) a b).comp t ((hasDerivAt_id t).const_sub T)
    have h := HasDerivWithinAt.fun_sum (u := univ) (fun b _ =>
      (hP b).hasDerivWithinAt.mul (hd t ht.1 b))
    have hz : (∑ b, ((-(R.semigroup (T-t) * R.Q) a b) * m t b +
          R.semigroup (T-t) a b*(∑ c, R.Q b c*m t c))) = 0 := by
      simp only [sum_add_distrib,neg_mul,sum_neg_distrib,Matrix.mul_apply,sum_mul,mul_sum]
      rw [sum_comm (s := (univ : Finset E))]
      have he : (∑ b, ∑ c, R.semigroup (T-t) a b*R.Q b c*m t c) =
          ∑ b, ∑ c, R.semigroup (T-t) a b*(R.Q b c*m t c) :=
        sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_assoc _ _ _))
      rw [he,neg_add_cancel]
    simpa only [w,hz,Pi.mul_apply] using h
  have he := constant_of_has_deriv_right_zero hwC.continuousOn hw0 T (right_mem_Icc.mpr hT)
  simpa [w,R.semigroup_zero,Matrix.one_apply] using he

def forwardMoment {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → State S) (t : ℝ) (n : Counts S D) : ℝ :=
  ∫ ω, H (X t ω) n ∂μ

structure HasCylinderDynkinLaw (D : ℕ) (q : S → S → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → State S) : Prop where
  moment_integrable : ∀ (t : ℝ) (n : Counts S D), Integrable (fun ω => H (X t ω) n) μ
  moment_continuous : ∀ (n : Counts S D), Continuous (fun t => forwardMoment μ X t n)
  expected_martingale : ∀ (t : ℝ), 0≤t → ∀ (n : Counts S D),
    forwardMoment μ X t n = forwardMoment μ X 0 n +
      ∫ s in (0:ℝ)..t, ∫ ω, generator q (X s ω) n.val ∂μ

theorem finite_horizon_duality {D : ℕ} (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → State S)
    (law : HasCylinderDynkinLaw D q μ X) (t : ℝ) (ht : 0≤t) (n : Counts S D) :
    forwardMoment μ X t n =
      ∑ y, (spatialChain D q hq).semigroup t n y * forwardMoment μ X 0 y := by
  let R := spatialChain D q hq
  have hE (s : ℝ) (a : Counts S D) : (∫ ω, generator q (X s ω) a.val ∂μ) =
      ∑ b, R.Q a b * forwardMoment μ X s b := by
    simp_rw [← chain_action q hq]
    unfold forwardMoment
    rw [integral_finsetSum]
    · simp only [integral_const_mul,R]
    · intro b _
      exact (law.moment_integrable s b).const_mul _
  change _ = ∑ y, R.semigroup t n y * _
  apply terminal_ode_duality R _ t ht law.moment_continuous _ n
  intro s hs a
  have hc : Continuous (fun u => ∑ b, R.Q a b * forwardMoment μ X u b) :=
    continuous_finsetSum _ (fun b _ => continuous_const.mul (law.moment_continuous b))
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_add (forwardMoment μ X 0 a)).hasDerivWithinAt.congr_of_mem _ (le_refl s)
  intro u hu
  rw [law.expected_martingale u (hs.trans hu) a]
  simp only [hE]

def compensated {D : ℕ} {Ω : Type*} (q : S → S → ℝ) (X : ℝ → Ω → State S)
    (n : Counts S D) (t : Ici (0:ℝ)) (ω : Ω) : ℝ :=
  H (X t ω) n - ∫ s in (0:ℝ)..(t:ℝ), generator q (X s ω) n.val

theorem dynkin_of_martingale {D : ℕ} (q : S → S → ℝ) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → State S) (ℱ : Filtration (Ici (0:ℝ)) mΩ) [SigmaFiniteFiltration μ ℱ]
    (hm : ∀ (n : Counts S D), Martingale (compensated q X n) ℱ μ)
    (hI : ∀ (t : ℝ) (n : Counts S D), Integrable (fun ω => H (X t ω) n) μ)
    (hC : ∀ (n : Counts S D), Continuous (fun t => forwardMoment μ X t n))
    (hF : ∀ (t : ℝ), 0≤t → ∀ (n : Counts S D),
      Integrable (fun sw : ℝ × Ω => generator q (X sw.1 sw.2) n.val)
        ((volume.restrict (uIoc 0 t)).prod μ)) :
    HasCylinderDynkinLaw D q μ X where
  moment_integrable := hI
  moment_continuous := hC
  expected_martingale t ht n := by
    let a : Ici (0:ℝ) := ⟨0,by simp⟩
    let b : Ici (0:ℝ) := ⟨t,ht⟩
    have hAB : a≤b := ht
    have h := (hm n).setIntegral_eq hAB (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    have h0 : compensated q X n a = fun ω => H (X 0 ω) n := by
      funext ω
      simp [compensated,a]
    rw [h0] at h
    have hk : Integrable (fun ω => ∫ s in (0:ℝ)..t, generator q (X s ω) n.val) μ := by
      have hsub := (hI t n).sub ((hm n).integrable b)
      convert hsub using 1
      funext ω
      change _ = H (X t ω) n - (H (X t ω) n - _)
      ring
    unfold forwardMoment
    change (∫ ω, H (X t ω) n ∂μ) = (∫ ω, H (X 0 ω) n ∂μ) + _
    change (∫ ω, H (X 0 ω) n ∂μ) =
      ∫ ω, (H (X t ω) n - ∫ s in (0:ℝ)..t, generator q (X s ω) n.val) ∂μ at h
    rw [integral_sub (hI t n) hk] at h
    rw [intervalIntegral_integral_swap (hF t ht n)]
    linarith

open External.RandomTrees.Skorokhod in
theorem finite_horizon_lineage_law {Dg : ℕ} (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → State S)
    (law : HasCylinderDynkinLaw Dg q μ X) (t : ℝ) (ht : 0<t)
    [MetricSpace (Counts S Dg)] [MeasurableSpace (Counts S Dg)]
    [DiscreteMeasurableSpace (Counts S Dg)] [MeasurableSpace (D t (Counts S Dg))]
    [BorelSpace (D t (Counts S Dg))] (n : Counts S Dg) :
    forwardMoment μ X t n =
      ∫ p : D t (Counts S Dg), forwardMoment μ X 0 (p ⟨t,right_mem_Icc.mpr ht.le⟩)
        ∂((spatialChain Dg q hq).pathProbabilityMeasure n ht : Measure (D t (Counts S Dg))) := by
  let R := spatialChain Dg q hq
  let ν : Measure (D t (Counts S Dg)) := R.pathProbabilityMeasure n ht
  let endpoint : Icc (0:ℝ) t := ⟨t,right_mem_Icc.mpr ht.le⟩
  let e (p : D t (Counts S Dg)) := p endpoint
  have he : Measurable e := measurable_skorokhod_eval_finite endpoint
  let F (b : Counts S Dg) := forwardMoment μ X 0 b
  have hm (b : Counts S Dg) : (ν.map e).real {b} = R.semigroup t n b := by
    rw [map_measureReal_apply he (measurableSet_singleton b)]
    have hc := R.pathProbabilityMeasure_real_cylinder n ht
      (t := fun _ : Fin 1 => endpoint) (monotone_const) (fun _ => b)
    rw [R.fddMass_one] at hc
    have hsets : e ⁻¹' ({b} : Set (Counts S Dg)) = {p | ∀ _ : Fin 1, p endpoint=b} := by
      ext p
      exact ⟨fun h _ => h, fun h => h 0⟩
    rw [hsets]
    exact hc
  rw [finite_horizon_duality q hq μ X law t ht.le]
  change (∑ y, R.semigroup t n y*F y) = ∫ p, F (e p) ∂ν
  have hFm : Measurable F := Measurable.of_discrete
  rw [← integral_map he.aemeasurable hFm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [hm,smul_eq_mul]

theorem finite_horizon_duality_from_state {D : ℕ} (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → State S) (law : HasCylinderDynkinLaw D q μ X)
    (z₀ : State S) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = z₀)
    (t : ℝ) (ht : 0≤t) (n : Counts S D) :
    forwardMoment μ X t n = ∑ y, (spatialChain D q hq).semigroup t n y * H z₀ y := by
  rw [finite_horizon_duality q hq μ X law t ht]
  apply sum_congr rfl
  intro y _
  congr 1
  unfold forwardMoment
  calc
    _ = ∫ _ω : Ω, H z₀ y ∂μ := integral_congr_ae (h₀.mono fun _ h => by rw [h])
    _ = _ := by simp

theorem finite_horizon_duality_of_martingale {D : ℕ} (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → State S) (ℱ : Filtration (Ici (0:ℝ)) mΩ) [SigmaFiniteFiltration μ ℱ]
    (hm : ∀ (n : Counts S D), Martingale (compensated q X n) ℱ μ)
    (hI : ∀ (t : ℝ) (n : Counts S D), Integrable (fun ω => H (X t ω) n) μ)
    (hC : ∀ (n : Counts S D), Continuous (fun t => forwardMoment μ X t n))
    (hF : ∀ (t : ℝ), 0≤t → ∀ (n : Counts S D),
      Integrable (fun sw : ℝ × Ω => generator q (X sw.1 sw.2) n.val)
        ((volume.restrict (uIoc 0 t)).prod μ))
    (T : ℝ) (hT : 0≤T) (n : Counts S D) :
    forwardMoment μ X T n =
      ∑ y, (spatialChain D q hq).semigroup T n y * forwardMoment μ X 0 y :=
  finite_horizon_duality q hq μ X (dynkin_of_martingale q μ X ℱ hm hI hC hF) T hT n

end Rhone.Probability.StructuredFlemingViotHorizon
