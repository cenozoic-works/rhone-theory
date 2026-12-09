module

public import Rhone.Coalescent.IslandPairLumping
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity
public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates

/-! # Island linked pair -/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.IslandLinkedPair

open Finset MeasureTheory
open Rhone.MarkovChain Rhone.MarkovChain.External.RandomTrees.Skorokhod

abbrev Site := Fin 2
abbrev Tip := Fin 2
abbrev Label := Fin 4

structure State (d : ℕ) where
  allocation : Site × Tip → Label
  deme : Label → Fin d
  deriving DecidableEq

instance (d : ℕ) : Fintype (State d) :=
  Fintype.ofEquiv ((Site × Tip → Label) × (Label → Fin d))
    ⟨fun x => ⟨x.1,x.2⟩, fun x => (x.1,x.2), fun _ => rfl, fun _ => rfl⟩

variable {d : ℕ}

def carrier (s : State d) (l : Site) (t : Tip) : Label := s.1 (l,t)
def location (s : State d) (i : Label) : Fin d := s.2 i
def used (s : State d) : Finset Label := univ.image s.1
def vacant (s : State d) : Finset Label := univ \ used s

theorem carrier_used (s : State d) (l : Site) (t : Tip) : carrier s l t ∈ used s := by
  simp [carrier, used, mem_image]

def carriesBoth (s : State d) (i : Label) : Prop :=
  (∃ a : Tip, carrier s 0 a = i) ∧ (∃ b : Tip, carrier s 1 b = i)
instance (s : State d) (i : Label) : Decidable (carriesBoth s i) :=
  inferInstanceAs (Decidable ((∃ a : Tip, carrier s 0 a = i) ∧ (∃ b : Tip, carrier s 1 b = i)))

def migration (s : State d) (i : Label) (z : Fin d) : State d :=
  ⟨s.1, Function.update s.2 i z⟩

def join (s : State d) (i j : Label) : State d :=
  ⟨fun x => if s.1 x = j then i else s.1 x, s.2⟩

def split (s : State d) (i j : Label) : State d :=
  ⟨fun x => if x.1 = 1 ∧ s.1 x = i then j else s.1 x, Function.update s.2 j (s.2 i)⟩

abbrev Event (d : ℕ) := (Label × Fin d) ⊕ ((Label × Label) ⊕ (Label × Label))

def update (s : State d) : Event d → State d
  | .inl (i,z) => migration s i z
  | .inr (.inl (i,j)) => join s i j
  | .inr (.inr (i,j)) => split s i j

def weight (m c ρ : ℝ) (s : State d) : Event d → ℝ
  | .inl (i,z) => if i ∈ used s ∧ location s i ≠ z then IslandPair.destinationRate d m else 0
  | .inr (.inl (i,j)) =>
      if i ∈ used s ∧ j ∈ used s ∧ i ≠ j ∧ location s i = location s j then c / 2 else 0
  | .inr (.inr (i,j)) =>
      if carriesBoth s i ∧ j ∈ vacant s then ρ / (2 * ((vacant s).card : ℝ)) else 0

theorem weight_nonneg (s : State d) (m c ρ : ℝ)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (e : Event d) : 0 ≤ weight m c ρ s e := by
  rcases e with ⟨i,z⟩ | (⟨i,j⟩ | ⟨i,j⟩)
  · exact ite_nonneg (div_nonneg hm (Nat.cast_nonneg _)) le_rfl
  · exact ite_nonneg (by positivity) le_rfl
  · exact ite_nonneg (by positivity) le_rfl

def generator (m c ρ : ℝ) (s t : State d) : ℝ :=
  (∑ e, weight m c ρ s e * (if update s e = t then 1 else 0)) -
    (if s = t then ∑ e, weight m c ρ s e else 0)

def chain (d : ℕ) (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) : RateChain (State d) where
  Q := generator m c ρ
  off_diag_nonneg s t h := by
    simp only [generator, h, ↓reduceIte, sub_zero]
    exact sum_nonneg fun e _ => mul_nonneg (weight_nonneg s m c ρ hm hc hρ e)
      (ite_nonneg zero_le_one le_rfl)
  row_sum s := by
    simp_rw [generator, sum_sub_distrib]
    rw [sum_comm]
    simp [mul_ite]

def observe (l : Site) (s : State d) : IslandPair.State d :=
  let a := carrier s l 0
  let b := carrier s l 1
  if a = b then none else some (location s a, location s b)

theorem migration_observe (s : State d) (l : Site) (i : Label) (z : Fin d) :
    observe l (migration s i z) =
      (observe l s).map fun p =>
        (if carrier s l 0 = i then z else p.1,
         if carrier s l 1 = i then z else p.2) := by
  by_cases h : s.1 (l,0) = s.1 (l,1) <;>
    simp [observe, carrier, location, migration, Function.update_apply, h]
  exact ⟨rfl,rfl⟩

theorem split_observe (s : State d) (l : Site) (i j : Label) (hj : j ∈ vacant s) :
    observe l (split s i j) = observe l s := by
  have hj0 : carrier s l 0 ≠ j := fun he => (mem_sdiff.mp hj).2 (he ▸ carrier_used s l 0)
  have hj1 : carrier s l 1 ≠ j := fun he => (mem_sdiff.mp hj).2 (he ▸ carrier_used s l 1)
  have h0 : s.1 (l,0) ≠ j := hj0
  have h1 : s.1 (l,1) ≠ j := hj1
  by_cases hl : l = 1
  · simp only [observe, carrier, split, location, hl, true_and, Function.update_apply]
    subst l
    by_cases a : s.1 (1,0) = i <;> by_cases b : s.1 (1,1) = i <;>
      simp [a, b, h0, h1, Ne.symm h1]
    exact Ne.symm b
  · by_cases hab : s.1 (l,0) = s.1 (l,1) <;>
      simp [observe, carrier, location, split, hl, h0, h1, hab]

private theorem join_labels_equal (i j a b : Label) (hij : i ≠ j) :
    (if a = j then i else a) = (if b = j then i else b) ↔
      a = b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  by_cases ha : a = j <;> by_cases hb : b = j <;>
    simp [ha, hb, Ne.symm hij, eq_comm]
  intro h
  exact (hb h.symm).elim

theorem join_observe (s : State d) (l : Site) (i j : Label)
    (hij : i ≠ j) (hijLoc : location s i = location s j) :
    observe l (join s i j) =
      if (carrier s l 0 = i ∧ carrier s l 1 = j) ∨
        (carrier s l 0 = j ∧ carrier s l 1 = i) then none else observe l s := by
  have hl (a : Label) : location s (if a = j then i else a) = location s a := by
    by_cases ha : a = j <;> simp [ha, hijLoc]
  have hj : ∀ a b : Label, (if a = j then i else a) = (if b = j then i else b) ↔
      a = b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) :=
    fun a b => join_labels_equal i j a b hij
  let a := carrier s l 0
  let b := carrier s l 1
  change (if (if a = j then i else a) = (if b = j then i else b) then none else
    some (location s (if a = j then i else a), location s (if b = j then i else b))) = _
  rw [if_congr (hj a b) rfl rfl, hl, hl]
  by_cases hab : a = b <;> by_cases hm : (a = i ∧ b = j) ∨ (a = j ∧ b = i) <;>
    simp [a, b, observe, hab, hm]

theorem generator_sum_mul (m c ρ : ℝ) (s : State d) (f : State d → ℝ) :
    ∑ t, generator m c ρ s t * f t =
      ∑ e, weight m c ρ s e * (f (update s e) - f s) := by
  have h : ∑ t, (∑ e, weight m c ρ s e * (if update s e = t then 1 else 0)) * f t =
      ∑ e, weight m c ρ s e * f (update s e) :=
    sum_weightedUpdate_mul (weight m c ρ s) update s f
  simp only [generator, sub_mul, sum_sub_distrib, h, mul_sub, ← sum_mul]
  simp [ite_mul]

private theorem migration_action (m c ρ : ℝ) (s : State d) (l : Site) (f : IslandPair.State d → ℝ)
    (hab : carrier s l 0 ≠ carrier s l 1) :
    (∑ e : Label × Fin d, weight m c ρ s (.inl e) *
      (f (observe l (migration s e.1 e.2)) - f (observe l s))) =
      IslandPair.destinationRate d m *
        (∑ z : Fin d,
          if location s (carrier s l 0) ≠ z then
            f (some (z, location s (carrier s l 1))) - f (observe l s) else 0) +
      IslandPair.destinationRate d m *
        (∑ z : Fin d,
          if location s (carrier s l 1) ≠ z then
            f (some (location s (carrier s l 0), z)) - f (observe l s) else 0) := by
  let a := carrier s l 0
  let b := carrier s l 1
  let A := location s a
  let B := location s b
  have hs : observe l s = some (A,B) := by simp [observe, hab, A, B, a, b]
  have h (i : Label) (z : Fin d) :
      weight m c ρ s (.inl (i,z)) *
        (f (observe l (migration s i z)) - f (observe l s)) =
      (if i = a then IslandPair.destinationRate d m *
        (if A ≠ z then f (some (z,B)) - f (observe l s) else 0) else 0) +
      (if i = b then IslandPair.destinationRate d m *
        (if B ≠ z then f (some (A,z)) - f (observe l s) else 0) else 0) := by
    rw [migration_observe, hs]
    by_cases hia : i = a
    · subst i
      by_cases haz : A = z <;>
        simp [weight, A, B, a, b, haz, hab, Ne.symm hab, carrier_used]
    · by_cases hib : i = b
      · subst i
        by_cases hbz : B = z <;>
          simp [weight, A, B, a, b, hbz, hab, Ne.symm hab, carrier_used]
      · have ha : carrier s l 0 ≠ i := Ne.symm hia
        have hb : carrier s l 1 ≠ i := Ne.symm hib
        simp [a, b, ha, hb, hia, hib]
  rw [Fintype.sum_prod_type]
  simp_rw [h, sum_add_distrib]
  have hsimp (k : Label) (g : Fin d → ℝ) :
      (∑ i : Label, ∑ z : Fin d, if i = k then g z else 0) = ∑ z, g z := by
    rw [sum_comm]
    simp
  rw [hsimp, hsimp, ← mul_sum, ← mul_sum]

private theorem join_action (m c ρ : ℝ) (s : State d) (l : Site) (f : IslandPair.State d → ℝ)
    (hab : carrier s l 0 ≠ carrier s l 1) :
    (∑ e : Label × Label, weight m c ρ s (.inr (.inl e)) *
      (f (observe l (join s e.1 e.2)) - f (observe l s))) =
    (if location s (carrier s l 0) = location s (carrier s l 1) then c else 0) *
      (f none - f (observe l s)) := by
  let a := carrier s l 0
  let b := carrier s l 1
  have hm : a ≠ b := hab
  let v := (if location s a = location s b then c / 2 else 0) * (f none - f (observe l s))
  have h (i j : Label) :
      weight m c ρ s (.inr (.inl (i,j))) *
        (f (observe l (join s i j)) - f (observe l s)) =
      (if i = a then if j = b then v else 0 else 0) +
        (if i = b then if j = a then v else 0 else 0) := by
    by_cases h₁ : i = a ∧ j = b
    · rcases h₁ with ⟨rfl, rfl⟩
      by_cases hh : location s a = location s b
      · rw [join_observe _ _ _ _ hab hh]
        simp [weight, a, b, v, hab, carrier_used]
      · simp [weight, a, b, v, hh, hab]
    · by_cases h₂ : i = b ∧ j = a
      · rcases h₂ with ⟨rfl,rfl⟩
        by_cases hh : location s a = location s b
        · rw [join_observe _ _ _ _ (Ne.symm hab) hh.symm]
          have hw : weight m c ρ s (.inr (.inl (b,a))) = c / 2 := by
            have hloc : location s b = location s a := hh.symm
            simp [weight, show b ∈ used s from carrier_used s l 1,
              show a ∈ used s from carrier_used s l 0, Ne.symm hm, hloc]
          rw [hw]
          simp [v, hm, Ne.symm hm, hh, a, b]
        · simp [weight, a, b, v, hh, Ne.symm hh, Ne.symm hab]
      · have htarget : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
          simp only [not_or]
          exact ⟨fun e => h₁ ⟨e.1.symm,e.2.symm⟩, fun e => h₂ ⟨e.2.symm,e.1.symm⟩⟩
        have hr : (if i = a then if j = b then v else 0 else 0) +
            (if i = b then if j = a then v else 0 else 0) = 0 := by
          by_cases hi : i = a
          · have hj : j ≠ b := fun e => h₁ ⟨hi,e⟩
            have hi' : i ≠ b := fun e => hab (hi.symm.trans e)
            simp [hi,hj,hm]
          · by_cases hi' : i = b
            · have hj : j ≠ a := fun e => h₂ ⟨hi',e⟩
              simp [hi',hj,Ne.symm hm]
            · simp [hi,hi']
        rw [hr]
        by_cases hij : i ≠ j
        · by_cases ht : location s i = location s j
          · rw [join_observe _ _ _ _ hij ht, ite_eq_right htarget, sub_self, mul_zero]
          · simp [weight, ht]
        · simp [weight, hij]
  rw [Fintype.sum_prod_type]
  simp_rw [h, sum_add_distrib]
  simp only [sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_univ, ↓reduceIte]
  change v + v = (if location s a = location s b then c else 0) * (f none - f (observe l s))
  by_cases ht : location s a = location s b
  · simp [v, ht]
    ring
  · simp [v, ht]

private theorem split_action (m c ρ : ℝ) (s : State d) (l : Site)
    (f : IslandPair.State d → ℝ) :
    (∑ e : Label × Label, weight m c ρ s (.inr (.inr e)) *
      (f (observe l (split s e.1 e.2)) - f (observe l s))) = 0 := by
  apply sum_eq_zero
  rintro ⟨i,j⟩ _
  by_cases hv : j ∈ vacant s
  · rw [split_observe _ _ _ _ hv, sub_self, mul_zero]
  · simp [weight, hv]

theorem generator_observe (m c ρ : ℝ) (s : State d) (l : Site)
    (f : IslandPair.State d → ℝ) :
    ∑ t, generator m c ρ s t * f (observe l t) =
      ∑ t, IslandPair.generator d m c (observe l s) t * f t := by
  let shift (t : IslandPair.State d) := f t - f (observe l s)
  have hs : (∑ t, IslandPair.generator d m c (observe l s) t * f t) =
      ∑ t, IslandPair.eventRate d m c (observe l s) t * shift t := by
    rw [IslandPair.generator_sum_mul]
    simp [shift, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [hs, generator_sum_mul]
  simp only [Fintype.sum_sum_type, update]
  rw [split_action]
  by_cases hab : carrier s l 0 = carrier s l 1
  · have hn : observe l s = none := by simp [observe, hab]
    have hj (e : Label × Label) : observe l (join s e.1 e.2) = none := by
      simp [observe, carrier, join, show s.1 (l,0) = s.1 (l,1) from hab]
    simp [hn, IslandPair.eventRate, migration_observe, hj]
  · rw [migration_action _ _ _ _ _ f hab, join_action _ _ _ _ _ f hab]
    have ho : observe l s = some (location s (carrier s l 0), location s (carrier s l 1)) := by
      simp [observe, hab]
    rw [ho, IslandPair.eventRate_sum_mul]
    dsimp [shift]
    simp only [ho]
    ring

theorem observation_lumps (d : ℕ) (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : Site) : (chain d m c ρ hm hc hρ).Lumps (observe l) (IslandPair.chain d m c hm hc) := by
  intro s t
  have h := generator_observe m c ρ s l (fun u => if u = t then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [show (univ.filter fun u => u = t) = {t} by ext u; simp, sum_singleton] at h
  exact h

theorem vacant_nonempty (s : State d) (i : Label) (h : carriesBoth s i) : (vacant s).Nonempty := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  have hinj : ¬ Set.InjOn s.1 (univ : Finset (Site × Tip)) := by
    intro hh
    have he : s.1 (0,a) = s.1 (1,b) := ha.trans hb.symm
    have hpair := hh (show (0,a) ∈ ((univ : Finset (Site × Tip)) : Set (Site × Tip)) by simp)
      (show (1,b) ∈ ((univ : Finset (Site × Tip)) : Set (Site × Tip)) by simp) he
    exact (by decide : (0 : Site) ≠ 1) (congrArg Prod.fst hpair)
  have hlt : (used s).card < 4 := by
    have hle := card_image_le (f := s.1) (s := (univ : Finset (Site × Tip)))
    have hne : ((univ : Finset (Site × Tip)).image s.1).card ≠
        (univ : Finset (Site × Tip)).card := fun he => hinj (card_image_iff.mp he)
    have h := lt_of_le_of_ne hle hne
    simpa [used] using h
  rw [← card_pos, vacant, card_sdiff_of_subset (subset_univ _)]
  simpa using (Nat.sub_pos_of_lt hlt)

theorem split_total (s : State d) (i : Label) (h : carriesBoth s i) (m c ρ : ℝ) :
    (∑ j : Label, weight m c ρ s (.inr (.inr (i,j)))) = ρ / 2 := by
  have hv : 0 < ((vacant s).card : ℝ) := by
    exact_mod_cast card_pos.mpr (vacant_nonempty s i h)
  simp only [weight, h, true_and, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

def initial (a b : Fin d) : State d :=
  ⟨fun x => if x.2 = 0 then 0 else 1,
    fun i => if i = 0 then a else b⟩

theorem initial_observe (a b : Fin d) (l : Site) : observe l (initial a b) = some (a,b) := by
  simp [initial, observe, carrier, location]

theorem locus_path (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : Site) (s : State d) {H : ℝ} (hH : 0 < H)
    [MetricSpace (State d)] [MetricSpace (IslandPair.State d)]
    [MeasurableSpace (State d)] [MeasurableSpace (IslandPair.State d)]
    [DiscreteMeasurableSpace (State d)] [DiscreteMeasurableSpace (IslandPair.State d)]
    [MeasurableSpace (D H (State d))]
    [BorelSpace (D H (State d))]
    [MeasurableSpace (D H (IslandPair.State d))]
    [BorelSpace (D H (IslandPair.State d))] :
    let A := chain d m c ρ hm hc hρ
    let C := IslandPair.chain d m c hm hc
    ((A.jumpHoldLaw s).map (A.uncappedJumpHoldPath hH id)).map
      (skorokhodStateMap (T := H) (continuous_of_discreteTopology : Continuous (observe l))) =
      (C.jumpHoldLaw (observe l s)).map (C.uncappedJumpHoldPath hH id) :=
  (observation_lumps d m c ρ hm hc hρ l).map_uncappedJumpHoldPath hH s

end Rhone.Coalescent.IslandLinkedPair
