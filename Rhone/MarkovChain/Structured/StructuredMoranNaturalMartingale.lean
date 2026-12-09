module
public import Rhone.MarkovChain.Structured.StructuredMoranDiffusionProblem
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal Matrix Function

namespace Rhone.Probability.StructuredMoranNaturalMartingale

open StructuredMoranCompactFDD StructuredMoranProductProcess StructuredMoranDiffusionProblem
open StructuredFlemingViotHorizon (Counts)

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Ω : Type*} [MeasurableSpace Ω]

def compensator (Y : ℝ≥0→Ω→Cube S) (G : C(Cube S,ℝ)) (a b : ℝ) (w : Ω) : ℝ :=
  ∫ t in a..b, G (Y t.toNNReal w)

theorem continuous_toNNReal : Continuous Real.toNNReal :=
  (continuous_id.max continuous_const).subtype_mk _

omit [DecidableEq S] in
theorem measurable_compensator (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t))
    (hC : ∀ w, Continuous (fun u => Y u w)) (G : C(Cube S,ℝ)) (a b : ℝ) :
    Measurable (compensator Y G a b) := by
  have hmeas : Measurable (fun z : ℝ×Ω => G (Y z.1.toNNReal z.2)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => (G.continuous.comp (hC p)).comp continuous_toNNReal)
      (fun t => G.continuous.measurable.comp (hY t.toNNReal))
  unfold compensator intervalIntegral
  exact (hmeas.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Set.Ioc a b))).measurable.sub
    (hmeas.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Set.Ioc b a))).measurable

omit [Fintype S] [DecidableEq S] [MeasurableSpace Ω] in
theorem norm_compensator (Y : ℝ≥0→Ω→Cube S) (G : C(Cube S,ℝ)) (a b : ℝ) (w : Ω) :
    ‖compensator Y G a b w‖ ≤ ‖G‖*|b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun _t _ => ContinuousMap.norm_coe_le_norm G _

def residual {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (n : Counts S D) (s t : ℝ≥0) (w : Ω) : ℝ :=
  atom n (Y t w)-atom n (Y s w)-compensator Y (generatorOn q hq n) (s:ℝ) (t:ℝ) w

theorem residual_integrable {D : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (n : Counts S D) (s t : ℝ≥0) : Integrable (residual q hq Y n s t) P := by
  let G := generatorOn q hq n
  have hg (u : ℝ≥0) : Measurable (fun w => atom n (Y u w)) :=
    (atom n).continuous.measurable.comp (hY u)
  refine ((Integrable.of_bound (hg t).aestronglyMeasurable ‖atom n‖
    (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm (atom n) _)).sub
    (Integrable.of_bound (hg s).aestronglyMeasurable ‖atom n‖
      (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm (atom n) _))).sub ?_
  exact Integrable.of_bound (measurable_compensator Y hY hC G _ _).aestronglyMeasurable _
    (Eventually.of_forall fun w => norm_compensator Y G _ _ w)

omit [DecidableEq S] in
theorem weighted_compensator (P : Measure Ω) [IsFiniteMeasure P] (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (W : Ω→ℝ) (hW : Measurable W) (C : ℝ) (hb : ∀ w, ‖W w‖≤C)
    (G : C(Cube S,ℝ)) (a b : ℝ) :
    (∫ w, W w*compensator Y G a b w ∂P)=
      ∫ t in a..b, weighted P Y W t.toNNReal G := by
  have hmeas : Measurable (fun z : ℝ×Ω => W z.2*G (Y z.1.toNNReal z.2)) :=
    (hW.comp measurable_snd).mul (measurable_uncurry_of_continuous_of_measurable
      (fun p => (G.continuous.comp (hC p)).comp continuous_toNNReal)
      (fun t => G.continuous.measurable.comp (hY t.toNNReal)))
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable (fun z : ℝ×Ω => W z.2*G (Y z.1.toNNReal z.2))
      ((volume.restrict (Set.uIoc a b)).prod P) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable (C*‖G‖)
    exact Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hb z.2) (ContinuousMap.norm_coe_le_norm G _) (norm_nonneg _) ((norm_nonneg _).trans (hb z.2))
  unfold weighted
  rw [intervalIntegral_integral_swap (f:=fun t w => W w*G (Y t.toNNReal w)) hInt]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => (intervalIntegral.integral_const_mul (W w) _).symm

theorem elapsed_translate {f : ℝ≥0→ℝ} (s t : ℝ≥0) (hst : s≤t) :
    (∫ r in (0:ℝ)..((t:ℝ)-(s:ℝ)), f (elapsed s r)) =
      ∫ r in (s:ℝ)..(t:ℝ), f r.toNNReal := by
  have hnon : (0:ℝ)≤(t:ℝ)-(s:ℝ) := sub_nonneg.mpr (show (s:ℝ)≤t from hst)
  have he : (∫ r in (0:ℝ)..((t:ℝ)-(s:ℝ)), f (elapsed s r)) =
      ∫ r in (0:ℝ)..((t:ℝ)-(s:ℝ)), f (Real.toNNReal ((s:ℝ)+r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hnon] at hr
    apply congrArg f
    apply NNReal.eq
    rw [elapsed_nonneg_coe s r hr.1, Real.coe_toNNReal]
    exact add_nonneg s.property hr.1
  rw [he]
  have hh := intervalIntegral.integral_comp_add_left (a:=0) (b:=(t:ℝ)-(s:ℝ)) (fun r => f r.toNNReal) (s:ℝ)
  simpa [add_comm] using hh

theorem weighted_residual_formula {D : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (n : Counts S D) (s t : ℝ≥0) (W : Ω→ℝ) (hW : Measurable W)
    (B : ℝ) (hB : ∀ w, ‖W w‖≤B) :
    (∫ w, W w*residual q hq Y n s t w ∂μ) =
      weighted μ Y W t (atom n)-weighted μ Y W s (atom n)-
      ∫ u in (s:ℝ)..(t:ℝ), weighted μ Y W u.toNNReal (generatorOn q hq n) := by
  let G := generatorOn q hq n
  have hAt (u : ℝ≥0) : Integrable (fun p => W p*atom n (Y u p)) μ := by
    apply Integrable.of_bound (hW.mul ((atom n).continuous.measurable.comp (hY u))).aestronglyMeasurable
      (B*‖atom n‖)
    exact Eventually.of_forall fun p => by
      simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
      exact mul_le_mul (hB p) (ContinuousMap.norm_coe_le_norm (atom n) _) (norm_nonneg _) ((norm_nonneg _).trans (hB p))
  have hCp : Integrable (fun p => W p*compensator Y G s t p) μ := by
    apply Integrable.of_bound (hW.mul (measurable_compensator Y hY hC G s t)).aestronglyMeasurable
      (B*(‖G‖*|(t:ℝ)-(s:ℝ)|))
    exact Eventually.of_forall fun p => by
      simp only [Pi.mul_apply,norm_mul]
      exact mul_le_mul (hB p) (norm_compensator Y G s t p) (norm_nonneg _) ((norm_nonneg _).trans (hB p))
  change (∫ w, W w*(atom n (Y t w)-atom n (Y s w)-compensator Y G s t w) ∂μ)=_
  simp_rw [mul_sub]
  have hInt1 := integral_sub ((hAt t).sub (hAt s)) hCp
  have hInt2 := integral_sub (hAt t) (hAt s)
  simp only [Pi.sub_apply] at hInt1 hInt2
  rw [hInt1,hInt2,weighted_compensator μ Y hY hC W hW B hB G]
  rfl

theorem finite_history_residual {D k : ℕ} (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (hD : HistoryDynkin q hq (P : Measure _) Y)
    (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v) (t : ℝ≥0) (hst : v (Fin.last k)≤t)
    (F : C(Cube (Fin (k+1) × S),ℝ)) :
    ∫ w, F (evalHistory Y v w)*residual q hq Y n (v (Fin.last k)) t w ∂(P : Measure _) = 0 := by
  let W := fun w => F (evalHistory Y v w)
  let s := v (Fin.last k)
  let G := generatorOn q hq n
  let μ := (P : Measure Ω)
  let r : ℝ := (t:ℝ)-(s:ℝ)
  have hr : 0≤r := sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) from hst)
  have hs : elapsed s r=t := by apply NNReal.eq; rw [elapsed_nonneg_coe s r hr]; dsimp [r]; ring
  have hW : Measurable W := F.continuous.measurable.comp (measurable_evalHistory Y hY v)
  have hWb (w : Ω) : ‖W w‖≤‖F‖ := ContinuousMap.norm_coe_le_norm F _
  have h := hD n v hv F r hr
  change weighted μ Y W (elapsed s r) (atom n)=weighted μ Y W s (atom n)+
    ∫ u in (0:ℝ)..r, weighted μ Y W (elapsed s u) G at h
  rw [hs,elapsed_translate (f:=fun u => weighted μ Y W u G) s t hst] at h
  change (∫ w, W w*residual q hq Y n s t w ∂μ)=0
  rw [weighted_residual_formula μ q hq Y hY hC n s t W hW ‖F‖ hWb]
  linarith

theorem zero_restricted_of_generators {B : Type*} [mB : MeasurableSpace B] (P : Measure Ω)
    (Z : Ω→ℝ) (hZ : Integrable Z P) (H : Ω→B) (hH : Measurable H)
    (C : Set (Set B)) (hGen : mB=MeasurableSpace.generateFrom C) (hPi : IsPiSystem C)
    (hunit : ∫ w, Z w ∂P=0)
    (h0 : ∀ A∈C, ∫ w in H ⁻¹' A, Z w ∂P=0)
    (A : Set B) (hA : MeasurableSet A) : ∫ w in H ⁻¹' A, Z w ∂P=0 := by
  induction A,hA using MeasurableSpace.induction_on_inter hGen hPi with
  | empty => simp
  | basic A hA => exact h0 A hA
  | compl A hA ih =>
    rw [preimage_compl, setIntegral_compl (hH hA) hZ, hunit, ih, sub_zero]
  | iUnion F hdis hmeas ih =>
    rw [preimage_iUnion, integral_iUnion (fun i => hH (hmeas i))
      (fun i j hij => (hdis hij).preimage H) hZ.integrableOn]
    simp only [ih,tsum_zero]

theorem zero_restricted_of_continuous_tests {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    (P : Measure Ω) (Z : Ω→ℝ) (hZ : Integrable Z P) (H : Ω→B) (hH : Measurable H)
    (h : ∀ F : C(B,ℝ), ∫ w, F (H w)*Z w ∂P=0) (A : Set B) (hA : MeasurableSet A) :
    ∫ w in H ⁻¹' A, Z w ∂P=0 := by
  apply zero_restricted_of_generators P Z hZ H hH {B | IsClosed B}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  · simpa using h 1
  · intro F hF
    let δ (n : ℕ) : ℝ := 1/(n+1)
    have hδ (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
    let f (n : ℕ) : C(B,ℝ) := ⟨fun z => (thickenedIndicator (hδ n) F z:ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous⟩
    have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hF' : IsClosed F := hF
    have ht := thickenedIndicator_tendsto_indicator_closure hδ hδ0 F
    have hlim (w : Ω) : Tendsto (fun n => f n (H w)*Z w) atTop
        (𝓝 ((H ⁻¹' F).indicator Z w)) := by
      have h₁ := NNReal.continuous_coe.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ht) (H w))
      have h₂ := h₁.mul (tendsto_const_nhds (x:=Z w))
      by_cases hw : H w∈F
      · simpa [f,hF'.closure_eq,Set.indicator,hw,Function.comp_def] using h₂
      · simpa [f,hF'.closure_eq,Set.indicator,hw,Function.comp_def] using h₂
    have hD := tendsto_integral_of_dominated_convergence (μ:=P)
      (F:=fun n w => f n (H w)*Z w) (f:=(H ⁻¹' F).indicator Z) (fun w => ‖Z w‖)
      (fun n => ((f n).continuous.measurable.comp hH).aestronglyMeasurable.mul hZ.aestronglyMeasurable)
      hZ.norm (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall hlim)
    · rw [integral_indicator (hH hF'.measurableSet)] at hD
      have h0 : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (∫ w in H ⁻¹' F, Z w ∂P)) :=
        hD.congr (fun n => h (f n))
      exact (tendsto_nhds_unique h0 tendsto_const_nhds)
    · rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) F (H w)
  · exact hA

theorem finite_history_event_residual {D k : ℕ} (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (hD : HistoryDynkin q hq (P : Measure _) Y)
    (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v) (t : ℝ≥0) (hst : v (Fin.last k)≤t)
    (A : Set (Cube (Fin (k+1) × S))) (hA : MeasurableSet A) :
    ∫ w in (evalHistory Y v) ⁻¹' A, residual q hq Y n (v (Fin.last k)) t w ∂(P : Measure _) = 0 :=
  zero_restricted_of_continuous_tests (P : Measure _) _ (residual_integrable _ q hq Y hY hC n _ _)
    _ (measurable_evalHistory Y hY v) (finite_history_residual P q hq Y hY hC hD n v hv t hst) A hA

def pastCode (Y : ℝ≥0→Ω→Cube S) (s : ℝ≥0) (w : Ω) : Set.Iic s→Cube S :=
  fun u => Y u.val w

theorem past_event_residual {D : ℕ} (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (hD : HistoryDynkin q hq (P : Measure _) Y)
    (n : Counts S D) (s t : ℝ≥0) (hst : s≤t)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.comap (pastCode Y s) inferInstance] A) :
    ∫ w in A, residual q hq Y n s t w ∂(P : Measure _) = 0 := by
  classical
  obtain ⟨B,hB,rfl⟩ := hA
  let H := pastCode Y s
  let Z := residual q hq Y n s t
  have hH : Measurable H := Measurable.of_eval fun j => hY j.val
  have hZ := residual_integrable (P : Measure _) q hq Y hY hC n s t
  let T := fun _ : Set.Iic s => Cube S
  apply zero_restricted_of_generators (P : Measure Ω) Z hZ H hH (measurableCylinders T)
    (generateFrom_measurableCylinders (α:=T)).symm isPiSystem_measurableCylinders
  · let v : Fin 1→ℝ≥0 := fun _ => s
    have h := finite_history_residual P q hq Y hY hC hD n v
      (fun _ _ _ => le_rfl) t hst (1 : C(Cube (Fin 1 × S),ℝ))
    simpa [v,Z] using h
  · intro E hE
    obtain ⟨I, C, hC₀, rfl⟩ := (mem_measurableCylinders E).mp hE
    let e := I.orderIsoOfFin rfl
    let v : Fin I.card→ℝ≥0 := fun a => (e a).val.val
    let w : Fin (I.card+1)→ℝ≥0 := Fin.snoc v s
    have hv : Monotone v := fun _ _ h => e.monotone h
    have hw : Monotone w := by
      intro i j hij
      induction j using Fin.lastCases with
      | cast j =>
        induction i using Fin.lastCases with
        | cast i => simpa only [w,Fin.snoc_castSucc] using hv (Fin.castSucc_le_castSucc_iff.mp hij)
        | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
      | last =>
        induction i using Fin.lastCases with
        | cast i => simpa only [w,Fin.snoc_castSucc,Fin.snoc_last] using (show v i≤s from (e i).val.property)
        | last => exact le_rfl
    let f (z : Cube (Fin (I.card+1) × S)) (a : I) : Cube S :=
      fun i => z ((e.symm a).castSucc,i)
    have hf : Measurable f := Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
    have he : H ⁻¹' cylinder I C = evalHistory Y w ⁻¹' (f ⁻¹' C) := by
      ext p
      change (fun a : I => Y a.val.val p) ∈ C ↔ f (evalHistory Y w p) ∈ C
      have heq : (fun a : I => Y a.val.val p) = f (evalHistory Y w p) := by
        funext a i
        simp [f,evalHistory,w,v]
      rw [heq]
    rw [he]
    have hlast : w (Fin.last I.card)=s := Fin.snoc_last _ _
    have h := finite_history_event_residual P q hq Y hY hC hD n w hw t
      (hlast.symm ▸ hst) (f ⁻¹' C) (hf hC₀)
    simpa only [hlast,Z] using h
  · exact hB

def naturalFiltration (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t)) : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
  Filtration.natural Y (fun t => (hY t).stronglyMeasurable)

def polynomialCompensated {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (Y : ℝ≥0→Ω→Cube S) (n : Counts S D) (t : ℝ≥0) (w : Ω) : ℝ :=
  atom n (Y t w)-compensator Y (generatorOn q hq n) 0 (t:ℝ) w

omit [DecidableEq S] in
theorem measurable_at_past (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t))
    (s u : ℝ≥0) (hu : u≤s) : Measurable[naturalFiltration Y hY s, _] (Y u) := by
  rw [naturalFiltration,Filtration.natural_eq_comap]
  intro A hA
  exact ⟨(fun p : Set.Iic s→Cube S => p ⟨u,hu⟩) ⁻¹' A, measurable_pi_apply _ hA,rfl⟩

theorem polynomialCompensated_stronglyAdapted {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (n : Counts S D) :
    StronglyAdapted (naturalFiltration Y hY) (polynomialCompensated q hq Y n) := by
  intro t
  let F := naturalFiltration Y hY
  have h₁ : Measurable[F t, _] (fun w => atom n (Y t w)) :=
    (atom n).continuous.measurable.comp (measurable_at_past Y hY t t le_rfl)
  let Z (u : ℝ≥0) (w : Ω) := Y (min u t) w
  have hZ (u : ℝ≥0) : Measurable[F t, _] (Z u) := measurable_at_past Y hY t (min u t) (min_le_right _ _)
  have hc (w : Ω) : Continuous (fun u => Z u w) := (hC w).comp (continuous_id.min continuous_const)
  have h₂ : Measurable[F t, _] (compensator Z (generatorOn q hq n) 0 t) :=
    @measurable_compensator S _ Ω (F t) Z hZ hc _ _ _
  have he : compensator Z (generatorOn q hq n) 0 t = compensator Y (generatorOn q hq n) 0 t := by
    funext w
    unfold compensator
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.property)] at hu
    have hle : Real.toNNReal u≤t := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hu.1]
      exact hu.2
    simp [Z,min_eq_left hle]
  rw [he] at h₂
  exact (h₁.sub h₂).stronglyMeasurable

omit [MeasurableSpace Ω] in
theorem residual_eq_compensated_sub {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (Y : ℝ≥0→Ω→Cube S) (hC : ∀ w, Continuous (fun u => Y u w))
    (n : Counts S D) (s t : ℝ≥0) (w : Ω) :
    residual q hq Y n s t w=polynomialCompensated q hq Y n t w-polynomialCompensated q hq Y n s w := by
  let G := generatorOn q hq n
  have hc : Continuous (fun u : ℝ => G (Y u.toNNReal w)) :=
    (G.continuous.comp (hC w)).comp continuous_toNNReal
  have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 s)
    (hc.intervalIntegrable (μ:=volume) s t)
  change compensator Y G 0 s w+compensator Y G s t w=compensator Y G 0 t w at h
  unfold residual polynomialCompensated
  change atom n (Y t w)-atom n (Y s w)-compensator Y G s t w =
    (atom n (Y t w)-compensator Y G 0 t w)-(atom n (Y s w)-compensator Y G 0 s w)
  linarith

theorem polynomialCompensated_integrable {D : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (n : Counts S D) (t : ℝ≥0) : Integrable (polynomialCompensated q hq Y n t) P := by
  let G := generatorOn q hq n
  exact (Integrable.of_bound ((atom n).continuous.measurable.comp (hY t)).aestronglyMeasurable
    ‖atom n‖ (Eventually.of_forall fun w => ContinuousMap.norm_coe_le_norm (atom n) _)).sub
    (Integrable.of_bound (measurable_compensator Y hY hC G 0 t).aestronglyMeasurable _
      (Eventually.of_forall fun w => norm_compensator Y G 0 t w))

theorem natural_martingale_of_historyDynkin {D : ℕ} (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (hD : HistoryDynkin q hq (P : Measure _) Y) (n : Counts S D) :
    Martingale (polynomialCompensated q hq Y n) (naturalFiltration Y hY) (P : Measure _) := by
  let F := naturalFiltration Y hY
  let X := polynomialCompensated q hq Y n
  have hAd := polynomialCompensated_stronglyAdapted q hq Y hY hC n
  have hi := polynomialCompensated_integrable (P : Measure _) q hq Y hY hC n
  refine ⟨hAd,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq
    (F.le s) (hi t) (fun _ _ _ => (hi s).integrableOn) ?_ (hAd s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hA' : MeasurableSet[MeasurableSpace.comap (pastCode Y s) inferInstance] A := by
    change MeasurableSet[naturalFiltration Y hY s] A at hA
    rw [naturalFiltration,Filtration.natural_eq_comap] at hA
    exact hA
  have hzero := past_event_residual P q hq Y hY hC hD n s t hst A hA'
  rw [show residual q hq Y n s t = X t-X s from funext (residual_eq_compensated_sub q hq Y hC n s t)] at hzero
  have he := integral_sub (hi t).integrableOn (hi s).integrableOn (μ:=(P : Measure Ω).restrict A)
  simp only [Pi.sub_apply,X] at hzero
  rw [he] at hzero
  exact (sub_eq_zero.mp hzero).symm

def SolvesPolynomialProblem (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t)) : Prop :=
  ∀ {D : ℕ} (n : Counts S D),
    Martingale (polynomialCompensated q hq Y n) (naturalFiltration Y hY) (P : Measure _)

theorem historyDynkin_of_natural_martingale (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w))
    (hM : SolvesPolynomialProblem P q hq Y hY) :
    HistoryDynkin q hq (P : Measure _) Y := by
  intro D k n v hv F r hr
  dsimp only
  let s := v (Fin.last k)
  let t := elapsed s r
  let W := fun w => F (evalHistory Y v w)
  let μ := (P : Measure Ω)
  let G := generatorOn q hq n
  let ℱ := naturalFiltration Y hY
  let X := polynomialCompensated q hq Y n
  have hst : s≤t := le_self_add
  have hEv : Measurable[ℱ s, _] (evalHistory Y v) :=
    @Measurable.of_eval _ _ _ (ℱ s) _ _ fun a => (measurable_pi_apply a.2).comp
      (measurable_at_past Y hY s (v a.1) (hv (Fin.le_last _)))
  have hWpast : Measurable[ℱ s, _] W := F.continuous.measurable.comp hEv
  have hW : Measurable W := hWpast.mono (ℱ.le s) le_rfl
  have hWb (w : Ω) : ‖W w‖≤‖F‖ := ContinuousMap.norm_coe_le_norm F _
  have hi := polynomialCompensated_integrable μ q hq Y hY hC n
  have hef := (hM n).2 s t hst
  have hmul : Integrable (W*X t) μ := (hi t).bdd_mul hW.aestronglyMeasurable (Eventually.of_forall hWb)
  have hp := condExp_mul_of_stronglyMeasurable_left hWpast.stronglyMeasurable hmul (hi t)
  have hprod : μ[W*X t | ℱ s] =ᵐ[μ] W*X s :=
    hp.trans (EventuallyEq.fun_mul EventuallyEq.rfl hef)
  have hx : (∫ w, W w*X t w ∂μ) = ∫ w, W w*X s w ∂μ := by
    have he := integral_congr_ae hprod
    rw [integral_condExp (ℱ.le s)] at he
    exact he
  have hmul' : Integrable (W*X s) μ := (hi s).bdd_mul hW.aestronglyMeasurable (Eventually.of_forall hWb)
  have hzero : ∫ w, W w*residual q hq Y n s t w ∂μ = 0 := by
    have he (w : Ω) : W w*residual q hq Y n s t w = ((W*X t)-(W*X s)) w := by
      rw [residual_eq_compensated_sub q hq Y hC n s t w]
      change W w*(X t w-X s w)=W w*X t w-W w*X s w
      ring
    rw [show (fun w => W w*residual q hq Y n s t w) = (W*X t)-(W*X s) from funext he]
    have hs' := integral_sub hmul hmul'
    change (∫ w, ((W*X t)-(W*X s)) w ∂μ) = _ at hs'
    rw [hs']
    exact sub_eq_zero.mpr hx
  rw [weighted_residual_formula μ q hq Y hY hC n s t W hW ‖F‖ hWb] at hzero
  have hEq : (t:ℝ)-(s:ℝ)=r := by dsimp [t]; rw [elapsed_nonneg_coe s r hr,add_sub_cancel_left]
  have ht := elapsed_translate (f:=fun u => weighted μ Y W u G) s t hst
  rw [hEq] at ht
  change weighted μ Y W t (atom n)=weighted μ Y W s (atom n)+
    ∫ u in (0:ℝ)..r, weighted μ Y W (elapsed s u) G
  rw [ht]
  linarith

theorem solvesPolynomialProblem_iff_historyDynkin (P : ProbabilityMeasure Ω)
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ w, Continuous (fun u => Y u w)) :
    SolvesPolynomialProblem P q hq Y hY ↔ HistoryDynkin q hq (P : Measure _) Y :=
  ⟨historyDynkin_of_natural_martingale P q hq Y hY hC,
    fun h => by intro D n; exact natural_martingale_of_historyDynkin P q hq Y hY hC h n⟩

theorem exists_polynomial_problem (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S) (hY : ∀ t, Measurable (Y t)),
      (∀ p, Continuous (fun t => Y t p)) ∧ Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      SolvesPolynomialProblem P q hq Y hY ∧ StructuredMoranSkorokhodLimit.realizes q hq x P Y := by
  obtain ⟨P,Y,hY,hC,h0,hD,hR⟩ := diffusion_identification q hq x
  exact ⟨P,Y,hY,hC,h0,(solvesPolynomialProblem_iff_historyDynkin P q hq Y hY hC).mpr hD,hR⟩

open Rhone.MarkovChain.External.RandomTrees.Skorokhod

theorem polynomial_problem_law_unique {Ω' : Type*} [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (P' : ProbabilityMeasure Ω')
    (Y : ℝ≥0→Ω→Cube S) (Y' : ℝ≥0→Ω'→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hY' : ∀ t, Measurable (Y' t))
    (hC : ∀ p, Continuous (fun t => Y t p)) (hC' : ∀ p, Continuous (fun t => Y' t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (hM : SolvesPolynomialProblem P q hq Y hY) (hM' : SolvesPolynomialProblem P' q hq Y' hY')
    (x : Cube S) (h0 : Y 0 =ᵐ[(P : Measure Ω)] fun _ => x)
    (h0' : Y' 0 =ᵐ[(P' : Measure Ω')] fun _ => x)
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    P.map (StructuredMoranSkorokhodLimit.continuousTrajectory (T:=T) Y hC)=
      P'.map (StructuredMoranSkorokhodLimit.continuousTrajectory (T:=T) Y' hC') :=
  continuous_law_unique P P' Y Y' hY hY' hC hC' q hq
    (historyDynkin_of_natural_martingale P q hq Y hY hC hM)
    (historyDynkin_of_natural_martingale P' q hq Y' hY' hC' hM') x h0 h0' hT

theorem finite_torus_polynomial_problem_and_limit {d L : ℕ} [NeZero L]
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube (Torus d L)))]
    [BorelSpace (D T (Cube (Torus d L)))] (m : ℝ) (hm : 0≤m) (x : Cube (Torus d L)) :
    ∃ (P : ProbabilityMeasure (Path (Torus d L))) (Y : ℝ≥0→Path (Torus d L)→Cube (Torus d L))
      (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p)),
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      SolvesPolynomialProblem P (torusRates m) (torusRates_nonneg m hm) Y hY ∧
      ∀ (census : ℕ→ℕ) (hN : ∀ n, 0<census n) (_hbig : Tendsto census atTop atTop)
        (k : ∀ n, StructuredMoranGrid.Grid (Torus d L) (census n))
        (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (StructuredMoranSkorokhodLimit.gridSourceLaw (hN n) (torusRates m)
            (torusRates_nonneg m hm) (k n)).map
          (StructuredMoranSkorokhodLimit.gridTrajectory (hN n) (torusRates m) (torusRates_nonneg m hm) hT))
          atTop (𝓝 (P.map (StructuredMoranSkorokhodLimit.continuousTrajectory (T:=T) Y hC))) := by
  obtain ⟨P,Y,hY,hC,h0,hM,hR⟩ := exists_polynomial_problem (torusRates m) (torusRates_nonneg m hm) x
  refine ⟨P,Y,hY,hC,h0,hM,?_⟩
  intro census hN hbig k hx
  exact StructuredMoranSkorokhodLimit.moran_tendsto_skorokhod hT
    (torusRates m) (torusRates_nonneg m hm) census hN hbig k x hx P Y hY hC hR

end Rhone.Probability.StructuredMoranNaturalMartingale
