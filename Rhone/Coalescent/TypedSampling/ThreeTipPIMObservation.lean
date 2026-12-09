/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeTipPIMMutation
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Label-invariant cherry selection for the three-tip mutation observation -/

public section

namespace Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory IntervalProcess Finset
open scoped ENNReal

abbrev ThreeTipTimes := Fin 3 → Fin 3 → ℝ≥0∞
abbrev ThreeTipTypes (K : ℕ) := Fin 3 → Fin K

structure IsFiniteThreeTipUltrametric (d : ThreeTipTimes) : Prop where
  finite : ∀ i j, d i j ≠ ⊤
  symmetric : ∀ i j, d i j = d j i
  ultrametric : ∀ i j k, d i k ≤ max (d i j) (d j k)

noncomputable def threeTipCherry (d : ThreeTipTimes) : Fin 3 :=
  if d 0 1 ≤ d 0 2 ∧ d 0 1 ≤ d 1 2 then 0 else if d 0 2 ≤ d 1 2 then 1 else 2

private theorem measurable_threeTipCherry : Measurable threeTipCherry := by
  have hm (i j : Fin 3) : Measurable (fun d : ThreeTipTimes => d i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact Measurable.ite ((measurableSet_le (hm 0 1) (hm 0 2)).inter
    (measurableSet_le (hm 0 1) (hm 1 2)))
    measurable_const
    (Measurable.ite (measurableSet_le (hm 0 2) (hm 1 2))
      measurable_const measurable_const)

private def chart (o : Fin 3) : Equiv.Perm (Fin 3) :=
  if o = 0 then Equiv.refl _ else if o = 1 then Equiv.swap 1 2 else Equiv.swap 0 2

private def chartHeights (e : Equiv.Perm (Fin 3)) (d : ThreeTipTimes) : ℝ × ℝ :=
  ((d (e 0) (e 1)).toReal, (d (e 0) (e 2)).toReal - (d (e 0) (e 1)).toReal)

private theorem measurable_chartHeights (e : Equiv.Perm (Fin 3)) :
    Measurable (chartHeights e) := by
  have hm (i j : Fin 3) : Measurable (fun d : ThreeTipTimes => (d i j).toReal) :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).ennreal_toReal
  exact (hm _ _).prodMk ((hm _ _).sub (hm _ _))

private def tupleOf {K : ℕ} (w : ThreeTipTypes K) : Fin K × Fin K × Fin K :=
  (w 0, w 1, w 2)

private def ofTuple {K : ℕ} (w : Fin K × Fin K × Fin K) : ThreeTipTypes K := ![w.1, w.2.1, w.2.2]

private theorem ofTuple_tupleOf {K : ℕ} (w : ThreeTipTypes K) : ofTuple (tupleOf w) = w := by
  funext i
  fin_cases i <;> simp [ofTuple, tupleOf]

private theorem tupleOf_ofTuple {K : ℕ} (w : Fin K × Fin K × Fin K) : tupleOf (ofTuple w) = w := by
  simp [ofTuple, tupleOf, Prod.mk.eta]

private noncomputable def orientedKernel {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (e : Equiv.Perm (Fin 3)) : Kernel ThreeTipTimes (ThreeTipTypes K) :=
  ((threeTipMutationKernel π θ).comap (chartHeights e) (measurable_chartHeights e)).map
    (fun w => ofTuple w ∘ e.symm)

private theorem orientedKernel_isMarkov {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) (θ : ℝ) (hθ : 0 ≤ θ) (e : Equiv.Perm (Fin 3)) :
    IsMarkovKernel (orientedKernel π θ e) := by
  let : IsMarkovKernel (threeTipMutationKernel π θ) := threeTipMutationKernel_isMarkov π hπ hs θ hθ
  unfold orientedKernel
  exact Kernel.IsMarkovKernel.map _ Measurable.of_discrete

private theorem orientedKernel_singleton {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (e : Equiv.Perm (Fin 3)) (d : ThreeTipTimes) (w : ThreeTipTypes K) :
    orientedKernel π θ e d {w} =
      ENNReal.ofReal (threeTipTreeWeight π θ (chartHeights e d) (tupleOf (w ∘ e))) := by
  have hpre : (fun z : Fin K × Fin K × Fin K => ofTuple z ∘ e.symm) ⁻¹' {w} =
      {tupleOf (w ∘ e)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have he : ofTuple z = w ∘ e := by
        funext i
        simpa [Function.comp_apply] using congrFun hz (e i)
      exact (tupleOf_ofTuple z).symm.trans (congrArg tupleOf he)
    · rintro rfl
      funext i
      simp [Function.comp_apply, ofTuple_tupleOf]
  rw [orientedKernel, Kernel.map_apply' _ Measurable.of_discrete _ (measurableSet_singleton w),
    Kernel.comap_apply, hpre, threeTipMutationKernel_singleton]

noncomputable def threeTipObservationKernel {K : ℕ} (π : Fin K → ℝ) (θ : ℝ) :
    Kernel ThreeTipTimes (ThreeTipTypes K) := by
  classical
  exact Kernel.piecewise (measurable_threeTipCherry (measurableSet_singleton 0))
    (orientedKernel π θ (chart 0))
    (Kernel.piecewise (measurable_threeTipCherry (measurableSet_singleton 1))
      (orientedKernel π θ (chart 1)) (orientedKernel π θ (chart 2)))

theorem threeTipObservationKernel_isMarkov {K : ℕ} (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsMarkovKernel (threeTipObservationKernel π θ) := by
  let : IsMarkovKernel (orientedKernel π θ (chart 0)) := orientedKernel_isMarkov π hπ hs θ hθ _
  let : IsMarkovKernel (orientedKernel π θ (chart 1)) := orientedKernel_isMarkov π hπ hs θ hθ _
  let : IsMarkovKernel (orientedKernel π θ (chart 2)) := orientedKernel_isMarkov π hπ hs θ hθ _
  unfold threeTipObservationKernel
  infer_instance

private theorem threeTipObservationKernel_apply {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (d : ThreeTipTimes) :
    threeTipObservationKernel π θ d = orientedKernel π θ (chart (threeTipCherry d)) d := by
  unfold threeTipObservationKernel
  simp only [Kernel.piecewise_apply, Set.mem_preimage, Set.mem_singleton_iff]
  generalize threeTipCherry d = c
  fin_cases c <;> simp

private def IsCherryChart (d : ThreeTipTimes) (e : Equiv.Perm (Fin 3)) : Prop :=
  d (e 0) (e 1) ≤ d (e 0) (e 2) ∧ d (e 0) (e 2) = d (e 1) (e 2)

private theorem min_pair_outgroup_eq {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d)
    (i j k : Fin 3) (h1 : d i j ≤ d i k) (h2 : d i j ≤ d j k) : d i k = d j k := by
  have h3 := hd.ultrametric i j k
  have h4 := hd.ultrametric j i k
  rw [max_eq_right h2] at h3
  rw [hd.symmetric j i, max_eq_right h1] at h4
  exact le_antisymm h3 h4

private theorem selected_chart_valid {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d) :
    IsCherryChart d (chart (threeTipCherry d)) := by
  unfold threeTipCherry
  by_cases h : d 0 1 ≤ d 0 2 ∧ d 0 1 ≤ d 1 2
  · rw [ite_eq_left h]
    exact ⟨h.1, min_pair_outgroup_eq hd 0 1 2 h.1 h.2⟩
  · rw [ite_eq_right h]
    by_cases h' : d 0 2 ≤ d 1 2
    · rw [ite_eq_left h']
      have h0 : d 0 2 ≤ d 0 1 := by
        by_contra hn
        have he := le_of_lt (lt_of_not_ge hn)
        exact h ⟨he, he.trans h'⟩
      have h12 : d 0 2 ≤ d 2 1 := h'.trans_eq (hd.symmetric _ _)
      have he := min_pair_outgroup_eq hd 0 2 1 h0 h12
      exact ⟨h0, he⟩
    · rw [ite_eq_right h']
      have h0 : d 1 2 ≤ d 0 1 := by
        by_contra hn
        have ha := le_of_lt (lt_of_not_ge hn)
        exact h ⟨ha.trans (le_of_lt (lt_of_not_ge h')), ha⟩
      have h1 := (hd.symmetric 2 1).le.trans
        ((le_of_lt (lt_of_not_ge h')).trans_eq (hd.symmetric 0 2))
      have h2 := (hd.symmetric 2 1).le.trans (h0.trans_eq (hd.symmetric 0 1))
      have he := min_pair_outgroup_eq hd 2 1 0 h1 h2
      exact ⟨h1, he⟩

private theorem valid_chart_times {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d)
    (e : Equiv.Perm (Fin 3)) (he : IsCherryChart d e) (i j : Fin 3) (hij : i ≠ j) :
    d i j = if i = e 2 ∨ j = e 2 then d (e 0) (e 2) else d (e 0) (e 1) := by
  have hab : ∀ a b : Fin 3, a ≠ b →
      d (e a) (e b) =
        if e a = e 2 ∨ e b = e 2 then d (e 0) (e 2) else d (e 0) (e 1) := by
    intro a b h
    have h01 : e 0 ≠ e 1 := fun heq => (by decide : (0 : Fin 3) ≠ 1) (e.injective heq)
    have h02 : e 0 ≠ e 2 := fun heq => (by decide : (0 : Fin 3) ≠ 2) (e.injective heq)
    have h12 : e 1 ≠ e 2 := fun heq => (by decide : (1 : Fin 3) ≠ 2) (e.injective heq)
    fin_cases a <;> fin_cases b <;> first
      | exact False.elim (h rfl)
      | change d (e 0) (e 1) = _
        simp [h02, h12]
      | change d (e 0) (e 2) = _
        simp
      | change d (e 1) (e 0) = _
        simpa [h02, h12] using hd.symmetric (e 1) (e 0)
      | change d (e 1) (e 2) = _
        simpa using he.2.symm
      | change d (e 2) (e 0) = _
        simpa using hd.symmetric (e 2) (e 0)
      | change d (e 2) (e 1) = _
        simpa using (hd.symmetric (e 2) (e 1)).trans he.2.symm
  simpa only [e.apply_symm_apply] using hab (e.symm i) (e.symm j)
    (fun h => hij (e.symm.injective h))

private theorem two_outgroup_labels_eq_or_star {d : ThreeTipTimes}
    (hd : IsFiniteThreeTipUltrametric d) {e f : Equiv.Perm (Fin 3)}
    (he : IsCherryChart d e) (hf : IsCherryChart d f) :
    e 2 = f 2 ∨ d (e 0) (e 1) = d (e 0) (e 2) := by
  by_cases h : e 2 = f 2
  · exact Or.inl h
  · right
    have hfo : f.symm (e 2) ≠ 2 := fun ht =>
      h ((f.apply_symm_apply (e 2)).symm.trans (congrArg f ht))
    have hposs : f 0 = e 2 ∨ f 1 = e 2 := by
      have ht : f.symm (e 2) = 0 ∨ f.symm (e 2) = 1 := by
        generalize heq : f.symm (e 2) = i at *
        fin_cases i <;> simp_all
      rcases ht with h0 | h1
      · exact Or.inl (by rw [← h0, f.apply_symm_apply])
      · exact Or.inr (by rw [← h1, f.apply_symm_apply])
    have h02 : f 0 ≠ f 2 := fun ht => (by decide : (0 : Fin 3) ≠ 2) (f.injective ht)
    have h12 : f 1 ≠ f 2 := fun ht => (by decide : (1 : Fin 3) ≠ 2) (f.injective ht)
    have h01 : f 0 ≠ f 1 := fun ht => (by decide : (0 : Fin 3) ≠ 1) (f.injective ht)
    have hA := valid_chart_times hd e he (f 0) (f 2) h02
    have hB := valid_chart_times hd e he (f 1) (f 2) h12
    rcases hposs with h0 | h1
    · have h1 : f 1 ≠ e 2 := h0 ▸ Ne.symm h01
      rw [ite_eq_left (Or.inl h0)] at hA
      rw [ite_eq_right (not_or.mpr ⟨h1, Ne.symm h⟩)] at hB
      exact hB.symm.trans (hf.2.symm.trans hA)
    · have h0 : f 0 ≠ e 2 := h1 ▸ h01
      rw [ite_eq_right (not_or.mpr ⟨h0, Ne.symm h⟩)] at hA
      rw [ite_eq_left (Or.inl h1)] at hB
      exact hA.symm.trans (hf.2.trans hB)

private theorem chart_cherry_prod (e : Equiv.Perm (Fin 3)) (g : Fin 3 → ℝ) :
    g (e 0) * g (e 1) = ∏ i ∈ (univ : Finset (Fin 3)).erase (e 2), g i := by
  have he : (univ : Finset (Fin 3)).erase (e 2) = {e 0, e 1} := by
    ext i
    rw [← e.apply_symm_apply i]
    have hiff (a b : Fin 3) : e a = e b ↔ a = b := e.injective.eq_iff
    simp only [mem_erase, mem_univ, and_true, mem_insert, mem_singleton, ne_eq, hiff]
    generalize e.symm i = j
    fin_cases j <;> decide
  rw [he, prod_pair]
  exact fun hh => (by decide : (0 : Fin 3) ≠ 1) (e.injective hh)

private theorem chartWeight_eq_of_same_outgroup {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    (d : ThreeTipTimes) (w : ThreeTipTypes K) {e f : Equiv.Perm (Fin 3)}
    (hout : e 2 = f 2) (hh : chartHeights e d = chartHeights f d) :
    threeTipTreeWeight π θ (chartHeights e d) (tupleOf (w ∘ e)) =
      threeTipTreeWeight π θ (chartHeights f d) (tupleOf (w ∘ f)) := by
  rw [hh]
  unfold threeTipTreeWeight threeTipPIMWeight
  simp only [tupleOf, Function.comp_apply, hout]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  let g : Fin 3 → ℝ := fun l =>
    pimEdge π (Real.exp (-(θ / 2) * max 0 (chartHeights f d).1)) j (w l)
  change g (e 0) * g (e 1) = g (f 0) * g (f 1)
  rw [chart_cherry_prod e g, chart_cherry_prod f g, hout]

private theorem treeWeight_star_perm {K : ℕ} (π : Fin K → ℝ) (θ u : ℝ)
    (e : Equiv.Perm (Fin 3)) (w : ThreeTipTypes K) :
    threeTipTreeWeight π θ (u,0) (tupleOf (w ∘ e)) =
      threeTipTreeWeight π θ (u,0) (tupleOf w) := by
  unfold threeTipTreeWeight
  simp only [max_self, mul_zero, Real.exp_zero, threeTipPIMWeight_star, tupleOf,
    Function.comp_apply]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have h := Equiv.prod_comp e (fun j => pimEdge π (Real.exp (-(θ/2) * max 0 u)) i (w j))
  simpa [Fin.prod_univ_three, mul_assoc] using h

private theorem orientedKernel_eq_of_charts {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d)
    {e f : Equiv.Perm (Fin 3)} (he : IsCherryChart d e) (hf : IsCherryChart d f) :
    orientedKernel π θ e d = orientedKernel π θ f d := by
  apply Measure.ext_of_singleton
  intro w
  rw [orientedKernel_singleton, orientedKernel_singleton]
  congr 1
  have h01 : f 0 ≠ f 1 := fun hx => (by decide : (0 : Fin 3) ≠ 1) (f.injective hx)
  have h02 : f 0 ≠ f 2 := fun hx => (by decide : (0 : Fin 3) ≠ 2) (f.injective hx)
  have h12 : f 1 ≠ f 2 := fun hx => (by decide : (1 : Fin 3) ≠ 2) (f.injective hx)
  have hA := valid_chart_times hd e he (f 0) (f 1) h01
  have hB := valid_chart_times hd e he (f 0) (f 2) h02
  rcases two_outgroup_labels_eq_or_star hd he hf with hout | hstar
  · rw [hout, ite_eq_right (not_or.mpr ⟨h02,h12⟩)] at hA
    rw [hout, ite_eq_left (Or.inr rfl)] at hB
    have hh : chartHeights e d = chartHeights f d := by simp [chartHeights, hA, hB, hout]
    exact chartWeight_eq_of_same_outgroup π θ d w hout hh
  · rw [hstar, ite_self] at hA hB
    have hE : chartHeights e d = ((d (e 0) (e 2)).toReal, 0) := by simp [chartHeights,hstar]
    have hF : chartHeights f d = ((d (e 0) (e 2)).toReal, 0) := by simp [chartHeights,hA,hB]
    rw [hE, hF, treeWeight_star_perm, treeWeight_star_perm]

private theorem threeTipObservationKernel_eq_of_valid_chart {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d)
    (e : Equiv.Perm (Fin 3)) (he : IsCherryChart d e) :
    threeTipObservationKernel π θ d = orientedKernel π θ e d := by
  rw [threeTipObservationKernel_apply]
  exact orientedKernel_eq_of_charts π θ hd (selected_chart_valid hd) he

def threeTipRelabelTimes (e : Equiv.Perm (Fin 3)) (d : ThreeTipTimes) : ThreeTipTimes :=
  fun i j => d (e i) (e j)

private theorem finiteUltrametric_relabel {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d)
    (e : Equiv.Perm (Fin 3)) : IsFiniteThreeTipUltrametric (threeTipRelabelTimes e d) :=
  ⟨fun i j => hd.finite (e i) (e j), fun i j => hd.symmetric (e i) (e j),
    fun i j k => hd.ultrametric (e i) (e j) (e k)⟩

noncomputable def threeTipSelectedOrder (d : ThreeTipTimes) : Equiv.Perm (Fin 3) :=
  chart (threeTipCherry d)

theorem threeTipSelectedOrder_valid {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d) :
    let e := threeTipSelectedOrder d
    d (e 0) (e 1) ≤ d (e 0) (e 2) ∧ d (e 0) (e 2) = d (e 1) (e 2) :=
  selected_chart_valid hd

theorem threeTipObservationKernel_relabel {K : ℕ} (π : Fin K → ℝ) (θ : ℝ)
    {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d) (τ : Equiv.Perm (Fin 3)) :
    (threeTipObservationKernel π θ d).map (fun w => w ∘ τ) =
      threeTipObservationKernel π θ (threeTipRelabelTimes τ d) := by
  let d' := threeTipRelabelTimes τ d
  let e := threeTipSelectedOrder d'
  let f := e.trans τ
  have he : IsCherryChart d' e := selected_chart_valid (finiteUltrametric_relabel hd τ)
  have hf : IsCherryChart d f := he
  rw [threeTipObservationKernel_eq_of_valid_chart π θ hd f hf,
    threeTipObservationKernel_eq_of_valid_chart π θ (finiteUltrametric_relabel hd τ) e he]
  apply Measure.ext_of_singleton
  intro w
  have hpre : (fun z : ThreeTipTypes K => z ∘ τ) ⁻¹' {w} = {w ∘ τ.symm} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simpa [Function.comp_apply] using congrFun h (τ.symm i)
    · rintro rfl
      funext i
      simp [Function.comp_apply]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), hpre,
    orientedKernel_singleton, orientedKernel_singleton]
  have hheight : chartHeights f d = chartHeights e d' := rfl
  have htypes : tupleOf ((w ∘ τ.symm) ∘ f) = tupleOf (w ∘ e) := by
    simp [tupleOf, f, Function.comp_apply]
  rw [hheight, htypes]

theorem threeTipObservationKernel_pair_restrictions {K : ℕ} (π : Fin K → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {d : ThreeTipTimes} (hd : IsFiniteThreeTipUltrametric d) (e : Equiv.Perm (Fin 3))
    (h0 : d (e 0) (e 1) ≤ d (e 0) (e 2)) (h1 : d (e 0) (e 2) = d (e 1) (e 2)) :
    (∀ a b : Fin K, (∑ c, threeTipObservationKernel π θ d {![a,b,c] ∘ e.symm}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (d (e 0) (e 1))) a b)) ∧
    (∀ a c : Fin K, (∑ b, threeTipObservationKernel π θ d {![a,b,c] ∘ e.symm}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (d (e 0) (e 2))) a c)) ∧
    (∀ b c : Fin K, (∑ a, threeTipObservationKernel π θ d {![a,b,c] ∘ e.symm}) =
      ENNReal.ofReal (pimPairWeight π (pimPairPersistence θ (d (e 1) (e 2))) b c)) := by
  let u := (d (e 0) (e 1)).toReal
  let v := (d (e 0) (e 2)).toReal - u
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hv : 0 ≤ v := sub_nonneg.mpr (ENNReal.toReal_mono (hd.finite _ _) h0)
  have h01 : ENNReal.ofReal u = d (e 0) (e 1) := ENNReal.ofReal_toReal (hd.finite _ _)
  have h02 : ENNReal.ofReal (u + v) = d (e 0) (e 2) := by
    rw [show u + v = (d (e 0) (e 2)).toReal by dsimp [v]; ring,
      ENNReal.ofReal_toReal (hd.finite _ _)]
  have hsing (a b c : Fin K) :
      threeTipObservationKernel π θ d {![a,b,c] ∘ e.symm} =
        threeTipMutationKernel π θ (u,v) {(a,b,c)} := by
    rw [threeTipObservationKernel_eq_of_valid_chart π θ hd e ⟨h0,h1⟩,
      orientedKernel_singleton, threeTipMutationKernel_singleton]
    have htype : tupleOf ((![a,b,c] ∘ e.symm) ∘ e) = (a,b,c) := by
      simp [tupleOf, Function.comp_apply]
    rw [htype]
    rfl
  refine ⟨fun a b => ?_, fun a c => ?_, fun b c => ?_⟩
  · simp_rw [hsing, threeTipMutationKernel_cherry π hπ hs hθ hu, h01]
  · simp_rw [hsing, threeTipMutationKernel_outgroup π hπ hs hθ hu hv, h02]
  · simp_rw [hsing, threeTipMutationKernel_outgroup_second π hπ hs hθ hu hv, h02, h1]

noncomputable def threeTipProbeObservationKernel {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (θ : ℝ) : Kernel (Genealogy 3) (ThreeTipTypes K) :=
  (threeTipObservationKernel π θ).comap (fun g => g q) (measurable_pi_apply q)

theorem threeTipProbeObservationKernel_apply {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (θ : ℝ) (g : Genealogy 3) :
    threeTipProbeObservationKernel q π θ g = threeTipObservationKernel π θ (g q) := by
  rw [threeTipProbeObservationKernel, Kernel.comap_apply]

theorem threeTipProbeObservationKernel_isMarkov {K : ℕ} (q : GenomicProbe)
    (π : Fin K → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsMarkovKernel (threeTipProbeObservationKernel q π θ) := by
  let : IsMarkovKernel (threeTipObservationKernel π θ) :=
    threeTipObservationKernel_isMarkov π hπ hs θ hθ
  unfold threeTipProbeObservationKernel
  infer_instance

noncomputable def threeTipTwoProbeMutationKernel {KA KB : ℕ} (x y : GenomicProbe)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (θA θB : ℝ) :
    Kernel (Genealogy 3) (ThreeTipTypes KA × ThreeTipTypes KB) :=
  (threeTipProbeObservationKernel x πA θA).prod (threeTipProbeObservationKernel y πB θB)

theorem threeTipTwoProbeMutationKernel_isMarkov {KA KB : ℕ} (x y : GenomicProbe)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) :
    IsMarkovKernel (threeTipTwoProbeMutationKernel x y πA πB θA θB) := by
  let : IsMarkovKernel (threeTipProbeObservationKernel x πA θA) :=
    threeTipProbeObservationKernel_isMarkov x πA hπA hsA θA hθA
  let : IsMarkovKernel (threeTipProbeObservationKernel y πB θB) :=
    threeTipProbeObservationKernel_isMarkov y πB hπB hsB θB hθB
  unfold threeTipTwoProbeMutationKernel
  infer_instance

open Rhone.Probability SmcBound in
theorem threeTipTwoProbeMutation_ARG_smcPrime_tv {KA KB : ℕ} (x y : GenomicProbe)
    (R : ℝ) (hR : 0 ≤ R) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ i, 0 ≤ πB i)
    (hsA : ∑ i, πA i = 1) (hsB : ∑ i, πB i = 1) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) :
    eventTV ((fullARGGenealogyLaw 3 R).bind (threeTipTwoProbeMutationKernel x y πA πB θA θB))
      ((smcPrimeGenealogyLaw 3 R).bind (threeTipTwoProbeMutationKernel x y πA πB θA θB)) ≤
      ENNReal.ofReal (min 1 (R ^ 2 * quadraticCoefficient 2)) := by
  let : IsMarkovKernel (threeTipTwoProbeMutationKernel x y πA πB θA θB) :=
    threeTipTwoProbeMutationKernel_isMarkov x y hπA hπB hsA hsB hθA hθB
  exact fullARG_smcPrime_observation_tv 3 (by norm_num) R hR _

end Rhone.Coalescent.SmcPrime
