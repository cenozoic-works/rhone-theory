module

public import Rhone.Coalescent.Structured.IsolatedMoranDuality
public import Rhone.Diffusion.TwoLocus.MoranRecombiningCoupling
public import Rhone.MarkovChain.Lumping
public import Rhone.MarkovChain.JumpProcesses.ExitJumpChain

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.IsolatedRecombiningMoranDuality

open MarkovChain Diffusion Finset Matrix MeasureTheory
open scoped Kronecker

variable {N KA KB : ℕ}

abbrev Event (N : ℕ) := (Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)
abbrev Carriers (N : ℕ) := Fin N × Fin N

def populationUpdate (x : MoranPopulation N KA KB) : Event N → MoranPopulation N KA KB
  | .inl (k,p) => moranRecombiningUpdate x (.inl (k,p,none))
  | .inr (k,p,q) => moranRecombiningUpdate x (.inr (k,p,q))

def ancestralUpdate (b : Carriers N) : Event N → Carriers N
  | .inl (k,p) => (if b.1 = k then p else b.1, if b.2 = k then p else b.2)
  | .inr (k,p,q) => (if b.1 = k then p else b.1, if b.2 = k then q else b.2)

def siteCylinder (f : Fin KA → Fin KB → ℝ) :
    Matrix (MoranPopulation N KA KB) (Carriers N) ℝ :=
  fun x ij => f (x ij.1).1 (x ij.2).2

theorem event_pullback (f : Fin KA → Fin KB → ℝ) (x : MoranPopulation N KA KB)
    (ij : Carriers N) (e : Event N) :
    siteCylinder f (populationUpdate x e) ij =
      siteCylinder f x (ancestralUpdate ij e) := by
  rcases e with ⟨k,p⟩ | ⟨k,p,q⟩
  all_goals
    by_cases ha : ij.1 = k <;> by_cases hb : ij.2 = k <;>
      simp [populationUpdate, ancestralUpdate, siteCylinder, moranRecombiningUpdate,
        moranSharedUpdate, moranMutate, ha, hb]

def eventWeight (N : ℕ) (r : ℝ) : Event N → ℝ
  | .inl _ => (1-r) / (N : ℝ)^2
  | .inr _ => r / (N : ℝ)^3

theorem eventWeight_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (e : Event N) :
    0 ≤ eventWeight N r e := by
  cases e <;> simp only [eventWeight]
  · exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
  · exact div_nonneg h0 (by positivity)

theorem eventWeight_total (hN : 0 < N) (r : ℝ) : ∑ e, eventWeight N r e = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Fintype.sum_sum_type, eventWeight]
  field_simp
  ring

def populationChain (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    FinChain (MoranPopulation N KA KB) :=
  FinChain.ofWeightedUpdate (eventWeight N r) (eventWeight_nonneg r h0 h1)
    (eventWeight_total hN r) populationUpdate

def carrierChain (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : FinChain (Carriers N) :=
  FinChain.ofWeightedUpdate (eventWeight N r) (eventWeight_nonneg r h0 h1)
    (eventWeight_total hN r) ancestralUpdate

theorem population_carrier_duality (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (f : Fin KA → Fin KB → ℝ) :
    (populationChain hN r h0 h1).MomentDuality (carrierChain hN r h0 h1) (siteCylinder f) := by
  refine FinChain.MomentDuality.of_step ?_
  ext x ij
  have h := FinChain.expect_ofWeightedUpdate (eventWeight N r) (eventWeight_nonneg r h0 h1)
    (eventWeight_total hN r) populationUpdate (fun y => siteCylinder f y ij) x
  have h' := FinChain.expect_ofWeightedUpdate (eventWeight N r) (eventWeight_nonneg r h0 h1)
    (eventWeight_total hN r) ancestralUpdate (fun y => siteCylinder f x y) ij
  calc
    _ = (populationChain hN r h0 h1).expect (fun y => siteCylinder f y ij) x := rfl
    _ = (carrierChain hN r h0 h1).expect (fun y => siteCylinder f x y) ij := by
      rw [populationChain, carrierChain, h, h']
      exact sum_congr rfl fun e _ => by rw [event_pullback]
    _ = _ := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro j _
      exact mul_comm _ _

def partitionOf (ij : Carriers N) : Bool := decide (ij.1 = ij.2)

def relabelCarrier (σ : Equiv.Perm (Fin N)) : Carriers N ≃ Carriers N := σ.prodCongr σ

def relabelEvent (σ : Equiv.Perm (Fin N)) : Event N ≃ Event N :=
  Equiv.sumCongr (σ.prodCongr σ) (σ.prodCongr (σ.prodCongr σ))

theorem partitionOf_relabel (σ : Equiv.Perm (Fin N)) (ij : Carriers N) :
    partitionOf (relabelCarrier σ ij) = partitionOf ij := by
  simp [partitionOf, relabelCarrier, σ.injective.eq_iff]

theorem relabel_ancestralUpdate (σ : Equiv.Perm (Fin N)) (ij : Carriers N) (e : Event N) :
    ancestralUpdate (relabelCarrier σ ij) (relabelEvent σ e) =
      relabelCarrier σ (ancestralUpdate ij e) := by
  rcases e with ⟨k,p⟩ | ⟨k,p,q⟩
  all_goals
    by_cases ha : ij.1 = k <;> by_cases hb : ij.2 = k <;>
      simp [ancestralUpdate, relabelCarrier, relabelEvent, σ.injective.eq_iff, ha, hb]
    all_goals cases ij
    all_goals rfl

theorem exists_relabelCarrier (ij kl : Carriers N) (h : partitionOf ij = partitionOf kl) :
    ∃ σ : Equiv.Perm (Fin N), relabelCarrier σ ij = kl := by
  rcases ij with ⟨i,j⟩
  rcases kl with ⟨k,l⟩
  change decide (i = j) = decide (k = l) at h
  by_cases hij : i = j
  · have hkl : k = l := by simpa [hij, eq_comm] using h.symm
    subst j
    subst l
    exact ⟨Equiv.swap i k, by simp [relabelCarrier]⟩
  · have hkl : k ≠ l := by simpa [hij, eq_comm] using h.symm
    let σ := Equiv.swap i k
    have hki : σ i = k := Equiv.swap_apply_left _ _
    have hkj : σ j ≠ k := fun e => hij (σ.injective (hki.trans e.symm))
    refine ⟨σ.trans (Equiv.swap (σ j) l), ?_⟩
    simp [relabelCarrier, hki, Equiv.swap_apply_of_ne_of_ne hkj.symm hkl]

theorem carrier_expect_relabel (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (σ : Equiv.Perm (Fin N)) (g : Carriers N → ℝ) (ij : Carriers N) :
    (carrierChain hN r h0 h1).expect g (relabelCarrier σ ij) =
      (carrierChain hN r h0 h1).expect (g ∘ relabelCarrier σ) ij := by
  rw [carrierChain, FinChain.expect_ofWeightedUpdate, FinChain.expect_ofWeightedUpdate]
  symm
  apply Fintype.sum_equiv (relabelEvent σ)
  intro e
  rw [Function.comp_apply, relabel_ancestralUpdate]
  congr 1
  cases e <;> rfl

theorem carrier_lumpable (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (carrierChain hN r h0 h1).IsLumpable partitionOf := by
  intro ij kl h b
  obtain ⟨σ, rfl⟩ := exists_relabelCarrier ij kl h
  have hm := carrier_expect_relabel hN r h0 h1 σ
    (fun y => if partitionOf y = b then 1 else 0) ij
  simp only [FinChain.expect_apply, Function.comp_apply, partitionOf_relabel,
    mul_ite, mul_one, mul_zero] at hm
  simpa [Finset.sum_filter] using hm.symm

def meanRelabel (g : Carriers N → ℝ) (ij : Carriers N) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), g (relabelCarrier σ ij)) / Fintype.card (Equiv.Perm (Fin N))

theorem meanRelabel_congr_partition (g : Carriers N → ℝ) (ij kl : Carriers N)
    (h : partitionOf ij = partitionOf kl) : meanRelabel g ij = meanRelabel g kl := by
  obtain ⟨σ, rfl⟩ := exists_relabelCarrier ij kl h
  unfold meanRelabel
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight σ⁻¹)
  intro τ
  rcases ij with ⟨i,j⟩
  simp [relabelCarrier]

theorem carrier_expect_meanRelabel (hN : 0 < N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (g : Carriers N → ℝ) (ij : Carriers N) :
    (carrierChain hN r h0 h1).expect (meanRelabel g) ij =
      meanRelabel ((carrierChain hN r h0 h1).expect g) ij := by
  simp only [meanRelabel, FinChain.expect_apply, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  exact (carrier_expect_relabel hN r h0 h1 σ g ij).symm

def representative (hN : 2 ≤ N) (p : Bool) : Carriers N :=
  (⟨0, by omega⟩, if p then ⟨0, by omega⟩ else ⟨1, by omega⟩)

theorem partitionOf_representative (hN : 2 ≤ N) (p : Bool) :
    partitionOf (representative hN p) = p := by
  cases p <;> simp [partitionOf, representative, Fin.ext_iff]

def partitionCylinder (hN : 2 ≤ N) (f : Fin KA → Fin KB → ℝ) :
    Matrix (MoranPopulation N KA KB) Bool ℝ :=
  fun x b => meanRelabel (siteCylinder f x) (representative hN b)

def partitionChain (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : FinChain Bool :=
  (carrierChain (N := N) (by omega) r h0 h1).lump partitionOf

theorem partitionCylinder_eq (hN : 2 ≤ N) (f : Fin KA → Fin KB → ℝ)
    (x : MoranPopulation N KA KB) (ij : Carriers N) :
    partitionCylinder hN f x (partitionOf ij) = meanRelabel (siteCylinder f x) ij :=
  meanRelabel_congr_partition _ _ _ (partitionOf_representative hN _)

theorem population_partition_duality (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (f : Fin KA → Fin KB → ℝ) :
    (populationChain (by omega) r h0 h1).MomentDuality (partitionChain hN r h0 h1)
      (partitionCylinder hN f) := by
  let C : FinChain (MoranPopulation N KA KB) := populationChain (by omega) r h0 h1
  let T := carrierChain (N := N) (by omega) r h0 h1
  have hL : T.Lumps partitionOf (partitionChain hN r h0 h1) :=
    (carrier_lumpable (by omega : 0 < N) r h0 h1).lumps_lump
  apply FinChain.MomentDuality.of_step
  ext x b
  have hs : ∀ ij, C.expect (fun y => siteCylinder f y ij) x =
      T.expect (siteCylinder f x) ij := by
    intro ij
    have h := (population_carrier_duality (by omega : 0 < N) r h0 h1 f).expectN_eq 1 x ij
    simpa only [FinChain.expectN_one] using h
  let ij := representative hN b
  let g : Bool → ℝ := partitionCylinder hN f x
  calc
    _ = C.expect (fun y => partitionCylinder hN f y b) x := rfl
    _ = meanRelabel (T.expect (siteCylinder f x)) ij := by
      simp only [partitionCylinder, meanRelabel, FinChain.expect_apply, ← mul_div_assoc,
        ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply congrArg (fun z : ℝ => z / Fintype.card (Equiv.Perm (Fin N)))
      exact Finset.sum_congr rfl fun σ _ => hs (relabelCarrier σ ij)
    _ = T.expect (g ∘ partitionOf) ij := by
      rw [← carrier_expect_meanRelabel (by omega : 0 < N) r h0 h1]
      congr 1
      funext k
      exact (partitionCylinder_eq hN f x k).symm
    _ = (partitionChain hN r h0 h1).expect g b := by
      rw [hL.expect_comp, Function.comp_apply, partitionOf_representative]
    _ = _ := by
      rw [FinChain.expect_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm
        ((partitionChain hN r h0 h1).P b k) (partitionCylinder hN f x k)

theorem partition_split_positive (hN : 2 ≤ N) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < (partitionChain hN r hr.le hr1).P true false := by
  classical
  let ij := representative hN true
  let kl := representative hN false
  let e : Event N := .inr (ij.1, kl.1, kl.2)
  have ha : ancestralUpdate ij e = kl := by
    simp [ij, kl, e, ancestralUpdate, representative]
  have hn : 0 < N := by omega
  have hL := (carrier_lumpable hn r hr.le hr1).lumps_lump ij false
  rw [partitionOf_representative] at hL
  change 0 < ((carrierChain hn r hr.le hr1).lump partitionOf).P true false
  rw [← hL]
  have hk : kl ∈ univ.filter (fun x : Carriers N => partitionOf x = false) := by
    simp [kl, partitionOf_representative]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun y _ => (carrierChain hn r hr.le hr1).nonneg ij y) hk)
  have hp : (carrierChain hn r hr.le hr1).expect (fun y => if y = kl then 1 else 0) ij =
      (carrierChain hn r hr.le hr1).P ij kl := by
    simp [FinChain.expect_apply, mul_ite, Finset.sum_ite_eq']
  rw [← hp, carrierChain, FinChain.expect_ofWeightedUpdate]
  have he : 0 < eventWeight N r e * (if ancestralUpdate ij e = kl then 1 else 0) := by
    simp only [ha, ↓reduceIte, mul_one, e, eventWeight]
    positivity
  refine lt_of_lt_of_le he (Finset.single_le_sum
    (f := fun j : Event N => eventWeight N r j *
      (if ancestralUpdate ij j = kl then (1 : ℝ) else 0))
    (fun j _ => ?_) (mem_univ e))
  exact mul_nonneg (eventWeight_nonneg r hr.le hr1 j) (by split_ifs <;> norm_num)

theorem isolated_carrier_duality {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hr1 : r ≤ 1) (hs1 : s ≤ 1)
    (f g : Fin KA → Fin KB → ℝ) :
    (IsolatedMoranDuality.independentPair (populationChain hN r hr.le hr1)
      (populationChain hM s hs.le hs1)).MomentDuality
      (IsolatedMoranDuality.independentPair (carrierChain hN r hr.le hr1)
        (carrierChain hM s hs.le hs1)) (siteCylinder f ⊗ₖ siteCylinder g) := by
  apply FinChain.MomentDuality.of_step
  unfold IsolatedMoranDuality.independentPair
  dsimp
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    (population_carrier_duality hN r hr.le hr1 f).step,
    (population_carrier_duality hM s hs.le hs1 g).step]

def independentCalendar {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (C : FinChain S) (D : FinChain T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RateChain (S × T) where
  Q := (a • C.discreteGenerator.Q) ⊗ₖ (1 : Matrix T T ℝ) +
    (1 : Matrix S S ℝ) ⊗ₖ (b • D.discreteGenerator.Q)
  off_diag_nonneg x y h := by
    change 0 ≤
      a * C.discreteGenerator.Q x.1 y.1 * (if x.2 = y.2 then 1 else 0) +
      (if x.1 = y.1 then 1 else 0) * (b * D.discreteGenerator.Q x.2 y.2)
    have hh : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra! he
      exact h (Prod.ext he.1 he.2)
    rcases hh with hx | hy
    · by_cases hy : x.2 = y.2
      · simpa [hx, hy] using mul_nonneg ha (C.discreteGenerator.off_diag_nonneg _ _ hx)
      · simp [hx, hy]
    · by_cases hx : x.1 = y.1
      · simpa [hx, hy] using mul_nonneg hb (D.discreteGenerator.off_diag_nonneg _ _ hy)
      · simp [hx, hy]
  row_sum x := by
    change (∑ y : S × T,
      (a * C.discreteGenerator.Q x.1 y.1 * (if x.2 = y.2 then 1 else 0) +
      (if x.1 = y.1 then 1 else 0) * (b * D.discreteGenerator.Q x.2 y.2))) = 0
    rw [Finset.sum_add_distrib]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    have hunit : (∑ y : T, if x.2 = y then (1 : ℝ) else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    simp [hunit, ← Finset.mul_sum, C.discreteGenerator.row_sum,
      D.discreteGenerator.row_sum]

private theorem discreteGenerator_duality {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (C : FinChain S) (D : FinChain T) (H : Matrix S T ℝ)
    (h : C.MomentDuality D H) :
    C.discreteGenerator.Q * H = H * D.discreteGenerator.Qᵀ := by
  change (C.P - 1) * H = H * (D.P - 1)ᵀ
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, h.step]

theorem independentCalendar_duality {S T U V : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (C : FinChain S) (D : FinChain T) (E : FinChain U) (F : FinChain V)
    (H : Matrix S U ℝ) (K : Matrix T V ℝ)
    (hH : C.MomentDuality E H) (hK : D.MomentDuality F K)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (independentCalendar C D a b ha hb).MomentDuality
      (independentCalendar E F a b ha hb) (H ⊗ₖ K) := by
  apply RateChain.MomentDuality.of_generator
  change ((a • C.discreteGenerator.Q) ⊗ₖ (1 : Matrix T T ℝ) +
    (1 : Matrix S S ℝ) ⊗ₖ (b • D.discreteGenerator.Q)) * (H ⊗ₖ K) =
    (H ⊗ₖ K) * ((a • E.discreteGenerator.Q) ⊗ₖ (1 : Matrix V V ℝ) +
      (1 : Matrix U U ℝ) ⊗ₖ (b • F.discreteGenerator.Q))ᵀ
  simp only [Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, discreteGenerator_duality C E H hH,
    discreteGenerator_duality D F K hK]

theorem isolated_partition_calendar_duality {M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hr1 : r ≤ 1) (hs1 : s ≤ 1)
    (f g : Fin KA → Fin KB → ℝ) :
    (independentCalendar (populationChain (by omega : 0 < N) r hr.le hr1)
      (populationChain (by omega : 0 < M) s hs.le hs1)
      N M (by positivity) (by positivity)).MomentDuality
      (independentCalendar (partitionChain hN r hr.le hr1) (partitionChain hM s hs.le hs1)
        N M (by positivity) (by positivity))
      (partitionCylinder hN f ⊗ₖ partitionCylinder hM g) :=
  independentCalendar_duality _ _ _ _ _ _
    (population_partition_duality hN r hr.le hr1 f)
    (population_partition_duality hM s hs.le hs1 g) _ _ _ _

theorem isolated_partition_calendar_sampling {M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hr1 : r ≤ 1) (hs1 : s ≤ 1)
    (f g : Fin KA → Fin KB → ℝ) (t : ℝ) (x : MoranPopulation N KA KB × MoranPopulation M KA KB)
    (z : Bool × Bool) :
    let C := independentCalendar (populationChain (by omega : 0 < N) r hr.le hr1)
      (populationChain (by omega : 0 < M) s hs.le hs1)
      N M (by positivity) (by positivity)
    let D := independentCalendar (partitionChain hN r hr.le hr1) (partitionChain hM s hs.le hs1)
      N M (by positivity) (by positivity)
    let H := partitionCylinder hN f ⊗ₖ partitionCylinder hM g
    (∑ y, C.semigroup t x y * H y z) = ∑ w, D.semigroup t z w * H x w :=
  (isolated_partition_calendar_duality hN hM r s hr hs hr1 hs1 f g).semigroup_apply t x z

end Rhone.Coalescent.IsolatedRecombiningMoranDuality
