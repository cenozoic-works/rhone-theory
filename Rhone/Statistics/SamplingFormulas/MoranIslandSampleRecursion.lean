/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.FiniteMutationStationary
public import Rhone.Statistics.SamplingFormulas.VariableSizeThreeAllelicIdentity

/-! # Exact finite structured Moran sample recursions for two demes of three copies -/

@[expose] public section
namespace Rhone.Statistics.MoranIslandEwens

open Finset Matrix Rhone.MarkovChain

abbrev Site := Fin 6
abbrev Sample := Finset Site
abbrev Event := (Site × Site) ⊕ Site

/-- The two groups of three positions are the two physical demes. -/
def sameDeme (i j : Site) : Bool := decide (i.val / 3 = j.val / 3)

/-- An unmutated event selects death uniformly and then a parent in the chosen
deme. A mutation selects a death uniformly and has no extant parent. -/
def weight : Event → ℚ
  | .inl (p, d) => if sameDeme p d then 3 / 80 else 1 / 80
  | .inr _ => 1 / 60

theorem weight_nonneg (event : Event) : 0 ≤ weight event := by
  cases event with
  | inl pd =>
    rcases pd with ⟨p, d⟩
    change 0 ≤ (if sameDeme p d then 3 / 80 else 1 / 80 : ℚ)
    split <;> norm_num
  | inr d => norm_num [weight]

theorem weight_sum : ∑ e : Event, weight e = 1 := by
  decide +kernel

/-- After observing agreement of two or more copies, a mutation in an active
position makes agreement impossible. A singleton is already an ancestor. -/
def trace (e : Event) (s : Sample) : Option Sample :=
  if s.card ≤ 1 then some s else
    match e with
    | .inl (p, d) => some (if d ∈ s then insert p (s.erase d) else s)
    | .inr d => if d ∈ s then none else some s

/-- Values of the pair and triple agreement recurrence. The values outside of
the samples of at most three physical positions play no role. -/
def agreement : Sample → ℚ := fun s =>
  match s.card with
  | 0 | 1 => 1
  | 2 => if (s.filter (fun i => i.val < 3)).card = 1 then 15 / 29 else 18 / 29
  | 3 => if (s.filter (fun i => i.val < 3)).card ∈ ({0, 3} : Finset ℕ)
         then 9 / 19 else 215 / 551
  | _ => 0

def expectedAgreement (s : Sample) : ℚ :=
  ∑ e : Event, weight e * ((trace e s).elim 0 agreement)

set_option maxRecDepth 10000 in
theorem agreement_recursion (s : Sample) (hs : s.card ≤ 3) :
    agreement s = expectedAgreement s := by
  revert s
  decide +kernel



/-- Six extant copies use at most six names. Every mutation may therefore
choose an absent name from a palette of seven. -/
abbrev Roster := Site → Fin 7

theorem exists_absent (z : Roster) : ∃ a, ∀ i, a ≠ z i := by
  by_contra! h
  have hp : Function.Surjective z := fun a => by
    obtain ⟨i, hi⟩ := h a
    exact ⟨i, hi.symm⟩
  have hc := Fintype.card_le_of_surjective z hp
  simp only [Fintype.card_fin] at hc
  omega

noncomputable def nextRoster : Event → Roster → Roster
  | .inl (p, d), z => Function.update z d (z p)
  | .inr d, z => Function.update z d (exists_absent z).choose

noncomputable def chain : FinChain Roster where
  P z y := ∑ e : Event, if nextRoster e z = y then (weight e : ℝ) else 0
  nonneg z y := sum_nonneg fun e _ => by
    split
    · exact_mod_cast weight_nonneg e
    · rfl
  row_sum z := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    exact_mod_cast weight_sum

theorem chain_exists_stationary :
    ∃ π : Roster → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧ π ᵥ* chain.P = π :=
  chain.exists_stationary_probability

theorem event_expectation (z : Roster) (f : Roster → ℝ) :
    chain.expect f z = ∑ e : Event, (weight e : ℝ) * f (nextRoster e z) := by
  rw [FinChain.expect_apply]
  change (∑ y, (∑ e : Event, if nextRoster e z = y then (weight e : ℝ) else 0) * f y) = _
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]

/-- All occupied sample positions carry the same allelic type. -/
def Agree {A : Type*} (z : Site → A) (s : Sample) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, z i = z j

local instance {A : Type*} [DecidableEq A] (z : Site → A) (s : Sample) : Decidable (Agree z s) :=
  by unfold Agree; infer_instance

theorem agree_of_small {A : Type*} (z : Site → A) (s : Sample) (hs : s.card ≤ 1) :
    Agree z s := fun i hi j hj => congrArg z (Finset.card_le_one.mp hs i hi j hj)

private theorem agree_copy {A : Type*} (z : Site → A) (s : Sample) (p d : Site) :
    Agree (Function.update z d (z p)) s ↔
      Agree z (if d ∈ s then insert p (s.erase d) else s) := by
  let ancestor : Site → Site := fun i => if i = d then p else i
  have hupdate (i : Site) : Function.update z d (z p) i = z (ancestor i) := by
    by_cases hi : i = d
    · subst i
      simp [ancestor]
    · simp [ancestor, hi]
  have himage : s.image ancestor = if d ∈ s then insert p (s.erase d) else s := by
    by_cases hd : d ∈ s
    · ext i
      simp only [ite_eq_left hd, mem_image, mem_insert, mem_erase, ancestor]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases h : j = d
        · exact Or.inl (ite_eq_left h)
        · simp [h, hj]
      · rintro (rfl | ⟨hne, hi⟩)
        · exact ⟨d, hd, ite_eq_left rfl⟩
        · exact ⟨i, hi, ite_eq_right hne⟩
    · ext i
      simp only [ite_eq_right hd, mem_image, ancestor]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [ite_eq_right (ne_of_mem_of_not_mem hj hd)]
        exact hj
      · intro hi
        exact ⟨i, hi, ite_eq_right (ne_of_mem_of_not_mem hi hd)⟩
  rw [← himage]
  constructor
  · intro h i hi j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    simpa only [hupdate] using h a ha b hb
  · intro h i hi j hj
    simp only [hupdate]
    exact h _ (mem_image_of_mem ancestor hi) _ (mem_image_of_mem ancestor hj)

/-- The ancestry update computes all agreement after a physical event for
any allele supply that gives a fresh name at a mutation. -/
theorem agree_event {A : Type*} (z : Site → A) (s : Sample) (e : Event)
    (fresh : A) (hfresh : ∀ i, fresh ≠ z i) :
    Agree (e.elim (fun pd => Function.update z pd.2 (z pd.1))
      (fun d => Function.update z d fresh)) s ↔ (trace e s).elim False (Agree z) := by
  by_cases hs : s.card ≤ 1
  · simp only [trace, ite_eq_left hs, Option.elim_some]
    exact ⟨fun _ => agree_of_small z s hs, fun _ => agree_of_small _ s hs⟩
  · simp only [trace, ite_eq_right hs]
    cases e with
    | inl pd => exact agree_copy z s pd.1 pd.2
    | inr d =>
      by_cases hd : d ∈ s
      · simp only [Sum.elim_inr, ite_eq_left hd, Option.elim_none, iff_false]
        intro h
        have hex : ∃ j ∈ s, j ≠ d := by
          by_contra! hnone
          exact hs (Finset.card_le_one.mpr fun i hi j hj => (hnone i hi).trans (hnone j hj).symm)
        obtain ⟨j, hj, hne⟩ := hex
        have he := h d hd j hj
        rw [Function.update_self, Function.update_of_ne hne] at he
        exact hfresh j he
      · simp only [Sum.elim_inr, ite_eq_right hd, Option.elim_some]
        have he (i : Site) (hi : i ∈ s) : Function.update z d fresh i = z i :=
          Function.update_of_ne (ne_of_mem_of_not_mem hi hd) _ _
        exact ⟨fun h i hi j hj => by simpa only [he i hi, he j hj] using h i hi j hj,
          fun h i hi j hj => by simpa only [he i hi, he j hj] using h i hi j hj⟩

noncomputable def indicator (z : Roster) (s : Option Sample) : ℝ :=
  s.elim 0 fun active => if Agree z active then 1 else 0

theorem indicator_event (z : Roster) (e : Event) (s : Sample) :
    indicator (nextRoster e z) (some s) = indicator z (trace e s) := by
  have he := agree_event z s e (exists_absent z).choose (exists_absent z).choose_spec
  have he' :
      Agree (nextRoster e z) s ↔ (trace e s).elim False (Agree z) := by
    cases e <;> exact he
  cases ht : trace e s with
  | none =>
    rw [ht] at he'
    exact ite_eq_right he'.mp
  | some active =>
    rw [ht] at he'
    change (if Agree (nextRoster e z) s then 1 else 0) = if Agree z active then 1 else 0
    by_cases ha : Agree z active <;> simp [he', ha]

noncomputable def equilibriumAgreement (π : Roster → ℝ) (s : Option Sample) : ℝ :=
  ∑ z, π z * indicator z s

theorem equilibrium_recursion (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (s : Sample) :
    equilibriumAgreement π (some s) =
      ∑ e : Event, (weight e : ℝ) * equilibriumAgreement π (trace e s) := by
  calc
    _ = ∑ z, π z * chain.expect (fun y => indicator y (some s)) z :=
      (WrightFisherFiniteMutation.expectation_stationary _ _ _ hπ).symm
    _ = _ := by
      simp_rw [event_expectation, indicator_event, equilibriumAgreement, mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext e
      congr 1
      ext z
      ring


/-- The ancestry of a sample grows neither when copies coalesce nor when their
positions change. -/
theorem trace_card_le (e : Event) (s t : Sample) (h : trace e s = some t) :
    t.card ≤ s.card := by
  by_cases hs : s.card ≤ 1
  · simp only [trace, ite_eq_left hs, Option.some.injEq] at h
    subst t
    rfl
  · cases e with
    | inl pd =>
      rcases pd with ⟨p, d⟩
      by_cases hd : d ∈ s
      · simp only [trace, ite_eq_right hs, ite_eq_left hd, Option.some.injEq] at h
        subst t
        calc
          (insert p (s.erase d)).card ≤ (s.erase d).card + 1 := card_insert_le p _
          _ = s.card := card_erase_add_one hd
      · simp only [trace, ite_eq_right hs, ite_eq_right hd, Option.some.injEq] at h
        subst t
        rfl
    | inr d =>
      by_cases hd : d ∈ s
      · simp [trace, hs, hd] at h
      · simp only [trace, ite_eq_right hs, ite_eq_right hd, Option.some.injEq] at h
        subst t
        rfl

private theorem trace_small (e : Event) (s : Sample) (hs : s.card ≤ 3)
    (t : Sample) (h : trace e s = some t) : t.card ≤ 3 :=
  (trace_card_le e s t h).trans hs

private theorem agreeValue_small (s : Sample) (hs : s.card ≤ 1) :
    agreement s = 1 := by
  unfold agreement
  have h : s.card = 0 ∨ s.card = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- Any normalized stationary roster law gives the same sample agreement.
Uniqueness follows from the positive one-step mutation chance at an active
sample position, which sends the discrepancy to zero. -/
theorem equilibriumAgreement_eq (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) (s : Sample) (hs : s.card ≤ 3) :
    equilibriumAgreement π (some s) = (agreement s : ℝ) := by
  let gap : Option Sample → ℝ :=
    fun active => equilibriumAgreement π active - (active.elim 0 agreement : ℚ)
  have hgap_none : gap none = 0 := by simp [gap, equilibriumAgreement, indicator]
  have hgap_small (t : Sample) (ht : t.card ≤ 1) : gap (some t) = 0 := by
    simp only [gap, Option.elim_some, agreeValue_small t ht, Rat.cast_one, equilibriumAgreement,
      indicator, ite_eq_left (agree_of_small _ t ht), mul_one, hsum, sub_self]
  have hrec (t : Sample) (ht : t.card ≤ 3) :
      gap (some t) = ∑ e : Event, (weight e : ℝ) * gap (trace e t) := by
    have hcast : (agreement t : ℝ) =
        ∑ e : Event, (weight e : ℝ) * (Option.elim (trace e t) (0 : ℚ) agreement : ℚ) := by
      exact_mod_cast agreement_recursion t ht
    simp only [gap, Option.elim_some, mul_sub, sum_sub_distrib]
    rw [← hcast, ← equilibrium_recursion π hπ]
  let domain := (univ : Finset Sample).filter fun t => t.card ≤ 3
  have hdomain : domain.Nonempty := ⟨∅, by simp [domain]⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image domain (fun t => |gap (some t)|) hdomain
  have hqcard : q.card ≤ 3 := (mem_filter.mp hq).2
  set M : ℝ := |gap (some q)| with hm
  have hM : 0 ≤ M := abs_nonneg _
  have hbound (e : Event) : |gap (trace e q)| ≤ M := by
    cases ht : trace e q with
    | none => simpa only [hgap_none, abs_zero] using hM
    | some t =>
      exact hmax t (mem_filter.mpr ⟨mem_univ _, trace_small e q hqcard t ht⟩)
  have hzero : M = 0 := by
    by_cases hsmall : q.card ≤ 1
    · rw [hm, hgap_small q hsmall, abs_zero]
    · obtain ⟨d, hd⟩ := card_pos.mp (show 0 < q.card by omega)
      let fatal : Event := .inr d
      have hkill : trace fatal q = none := by simp [trace, fatal, hsmall, hd]
      have hfatal : 0 < (weight fatal : ℝ) := by norm_num [fatal, weight]
      have hnorm : ∑ e : Event, (weight e : ℝ) = 1 := by exact_mod_cast weight_sum
      have hrest : ∑ e ∈ (univ : Finset Event).erase fatal, (weight e : ℝ) =
          1 - (weight fatal : ℝ) := by
        have he := sum_erase_add (univ : Finset Event) (fun e => (weight e : ℝ))
          (mem_univ fatal)
        rw [hnorm] at he
        linarith
      have hcontract : M ≤ (1 - (weight fatal : ℝ)) * M := calc
        M = |∑ e : Event, (weight e : ℝ) * gap (trace e q)| := by rw [← hrec q hqcard, hm]
        _ ≤ ∑ e : Event, (weight e : ℝ) * |gap (trace e q)| := by
          have hw (e : Event) : 0 ≤ (weight e : ℝ) := by exact_mod_cast weight_nonneg e
          have h := abs_sum_le_sum_abs (fun e : Event => (weight e : ℝ) * gap (trace e q)) univ
          simp_rw [abs_mul, abs_of_nonneg (hw _)] at h
          exact h
        _ = ∑ e ∈ (univ : Finset Event).erase fatal, (weight e : ℝ) * |gap (trace e q)| := by
          symm
          simpa only [hkill, hgap_none, abs_zero, mul_zero, add_zero] using
            sum_erase_add (univ : Finset Event)
              (fun e => (weight e : ℝ) * |gap (trace e q)|) (mem_univ fatal)
        _ ≤ ∑ e ∈ (univ : Finset Event).erase fatal, (weight e : ℝ) * M :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e)
            (by exact_mod_cast weight_nonneg e)
        _ = (1 - (weight fatal : ℝ)) * M := by rw [← sum_mul, hrest]
      by_contra hne
      have hp : 0 < (weight fatal : ℝ) * M :=
        mul_pos hfatal (lt_of_le_of_ne hM (Ne.symm hne))
      nlinarith [hcontract]
  have hle := hmax s (mem_filter.mpr ⟨mem_univ _, hs⟩)
  change |gap (some s)| ≤ M at hle
  rw [hzero, abs_nonpos_iff] at hle
  exact sub_eq_zero.mp hle


noncomputable def uniformAgreement (π : Roster → ℝ) (size : ℕ) : ℝ :=
  (∑ s ∈ (univ : Sample).powersetCard size, equilibriumAgreement π (some s)) /
    ((univ : Sample).powersetCard size).card

private def uniformCandidate (size : ℕ) : ℚ :=
  (∑ s ∈ (univ : Sample).powersetCard size, agreement s) /
    ((univ : Sample).powersetCard size).card

private theorem uniformAgreement_eq (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) (size : ℕ) (hn : size ≤ 3) :
    uniformAgreement π size = (uniformCandidate size : ℝ) := by
  unfold uniformAgreement uniformCandidate
  push_cast
  congr 1
  exact sum_congr rfl (fun s hs =>
    equilibriumAgreement_eq π hπ hsum s ((mem_powersetCard.mp hs).2 ▸ hn))

set_option maxRecDepth 10000 in
theorem uniform_pair (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    uniformAgreement π 2 = 81 / 145 := by
  rw [uniformAgreement_eq π hπ hsum 2 (by decide)]
  have h : uniformCandidate 2 = 81 / 145 := by decide +kernel
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem uniform_triple (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    uniformAgreement π 3 = 1098 / 2755 := by
  rw [uniformAgreement_eq π hπ hsum 3 (by decide)]
  have h : uniformCandidate 3 = 1098 / 2755 := by decide +kernel
  rw [h]
  norm_num

theorem same_split_pair (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    equilibriumAgreement π (some ({0, 1} : Sample)) = 18 / 29 ∧
    equilibriumAgreement π (some ({0, 3} : Sample)) = 15 / 29 := by
  constructor
  · rw [equilibriumAgreement_eq π hπ hsum _ (by decide)]
    have h : agreement ({0, 1} : Sample) = 18 / 29 := by decide +kernel
    rw [h]
    norm_num
  · rw [equilibriumAgreement_eq π hπ hsum _ (by decide)]
    have h : agreement ({0, 3} : Sample) = 15 / 29 := by decide +kernel
    rw [h]
    norm_num

/-- Uniform samples from the whole population contradict the one-parameter
Ewens law already at sample sizes two and three. -/
theorem no_common_ewens_parameter (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) :
    ¬ ∃ θ : ℝ, 0 ≤ θ ∧ uniformAgreement π 2 = 1 / (1 + θ) ∧
      uniformAgreement π 3 = 1 / (1 + θ) * (2 / (2 + θ)) := by
  rw [uniform_pair π hπ hsum, uniform_triple π hπ hsum]
  rintro ⟨θ, hθ, h₂, h₃⟩
  rw [Rhone.Statistics.VariableSizeThreeAllelicIdentity.ewens_three_from_pair θ hθ, ← h₂] at h₃
  norm_num at h₃

end Rhone.Statistics.MoranIslandEwens
