import CriticalFK.P493Matching
import CriticalFK.P39Trace
import CriticalFK.S49DefsCut

/-! P1061, part 1: a bijection of occurrences over equal traces exists exactly if all fibres have the
same number of elements. Only the countably many traces which occur have to be tested, so this is Borel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1061
open ST3

/-- The number of the indices in `A` with the value `x`. -/
def cnt {X : Type} (A : ℕ → Prop) (a : ℕ → X) (x : X) : ℝ≥0∞ := ∑' n, if A n ∧ a n = x then 1 else 0

theorem cnt_eq {X : Type} (A : ℕ → Prop) (a : ℕ → X) (x : X) :
    cnt A a x = ((({n | A n ∧ a n = x} : Set ℕ).encard : ℕ∞) : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {n | A n ∧ a n = x} (fun _ => (1 : ℝ≥0∞))]
  exact tsum_congr fun n => by simp only [indicator_apply, mem_ofPred_eq]

def fibreEquiv {X : Type} (A : ℕ → Prop) (a : ℕ → X) (x : X) :
    {i : {n // A n} // a i = x} ≃ ({n | A n ∧ a n = x} : Set ℕ) where
  toFun i := ⟨i.1.1, i.1.2, i.2⟩
  invFun n := ⟨⟨n.1, n.2.1⟩, n.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nonempty_equiv {S T : Set ℕ} (h : S.encard = T.encard) : Nonempty (S ≃ T) := by
  have h1 : ENat.card S = ENat.card T := h
  rw [ENat.card, ENat.card] at h1
  refine Cardinal.eq.1 (Cardinal.toENat_injOn ?_ ?_ h1)
  · exact Cardinal.mk_le_aleph0
  · exact Cardinal.mk_le_aleph0

theorem equiv_iff {X : Type} (A B : ℕ → Prop) (a b : ℕ → X) :
    (∃ e : {n // B n} ≃ {n // A n}, ∀ j, a (e j) = b j) ↔
      ∀ n, (A n → cnt A a (a n) = cnt B b (a n)) ∧ (B n → cnt A a (b n) = cnt B b (b n)) := by
  constructor
  · rintro ⟨e, he⟩
    have h (x : X) : cnt A a x = cnt B b x := by
      rw [cnt_eq, cnt_eq]
      congr 1
      have e1 : {j : {n // B n} // b j = x} ≃ {i : {n // A n} // a i = x} :=
        e.subtypeEquiv fun j => by rw [he]
      exact (Set.encard_congr ((fibreEquiv B b x).symm.trans (e1.trans (fibreEquiv A a x)))).symm
    exact fun n => ⟨fun _ => h _, fun _ => h _⟩
  · intro h
    have h1 (x : X) : cnt A a x = cnt B b x := by
      by_cases hA : ∃ n, A n ∧ a n = x
      · obtain ⟨n, hn, rfl⟩ := hA; exact (h n).1 hn
      · by_cases hB : ∃ n, B n ∧ b n = x
        · obtain ⟨n, hn, rfl⟩ := hB; exact (h n).2 hn
        · rw [cnt, cnt]
          refine tsum_congr fun n => ?_
          rw [ite_eq_right fun q => hA ⟨n, q⟩, ite_eq_right fun q => hB ⟨n, q⟩]
    have h2 (x : X) : Nonempty ({j : {n // B n} // b j = x} ≃ {i : {n // A n} // a i = x}) := by
      have h3 := h1 x
      rw [cnt_eq, cnt_eq] at h3
      obtain ⟨e⟩ := nonempty_equiv (ENat.toENNReal_inj.1 h3).symm
      exact ⟨(fibreEquiv B b x).trans (e.trans (fibreEquiv A a x).symm)⟩
    let e := Equiv.ofFiberEquiv (f := fun j : {n // B n} => b j) (g := fun i : {n // A n} => a i)
      fun x => (h2 x).some
    exact ⟨e, fun j => Equiv.ofFiberEquiv_map (fun x => (h2 x).some) j⟩

theorem measurable_cnt {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableEq X]
    {A : Y → ℕ → Prop} {a : Y → ℕ → X} {x : Y → X} (hA : ∀ n, MeasurableSet {y | A y n})
    (ha : ∀ n, Measurable fun y => a y n) (hx : Measurable x) :
    Measurable fun y => cnt (A y) (a y) (x y) :=
  Measurable.tsum fun n => Measurable.ite ((hA n).inter (measurableSet_eq_fun (ha n) hx))
    measurable_const measurable_const

/-- **Matchings over equal values are a Borel event.** -/
theorem measurableSet_equiv {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableEq X]
    {A B : Y → ℕ → Prop} {a b : Y → ℕ → X} (hA : ∀ n, MeasurableSet {y | A y n})
    (hB : ∀ n, MeasurableSet {y | B y n}) (ha : ∀ n, Measurable fun y => a y n)
    (hb : ∀ n, Measurable fun y => b y n) :
    MeasurableSet {y | ∃ e : {n // B y n} ≃ {n // A y n}, ∀ j, a y (e j) = b y j} := by
  simp only [equiv_iff, ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.inter ?_ ?_
  · exact (hA n).imp (measurableSet_eq_fun (measurable_cnt hA ha (ha n)) (measurable_cnt hB hb (ha n)))
  · exact (hB n).imp (measurableSet_eq_fun (measurable_cnt hA ha (hb n)) (measurable_cnt hB hb (hb n)))

/-! ## The loops of a collection -/

abbrev present (Γ : LoopCollection) (n : ℕ) : Prop := S07.loopEnumerator Γ n ≠ none

theorem present_index {Γ : LoopCollection} (i : Occurrence Γ) : present Γ (P493.occurrenceIndex i) := by
  rw [present, P493.occurrenceIndex_spec]
  exact Option.some_ne_none _

/-- Occurrences are the used places of the enumeration. -/
def slots (Γ : LoopCollection) : Occurrence Γ ≃ {n // present Γ n} where
  toFun i := ⟨P493.occurrenceIndex i, present_index i⟩
  invFun n := P493.slotOccurrence Γ n.1 n.2
  left_inv _ := P493.occurrenceIndex_injective Γ (P493.index_slotOccurrence _ _ _)
  right_inv _ := Subtype.ext (P493.index_slotOccurrence _ _ _)

theorem slots_loop {Γ : LoopCollection} (i : Occurrence Γ) :
    P493.enumLoop Γ (slots Γ i) = occurrenceLoop i := P493.enumLoop_occurrenceIndex i

def slotsIn (Γ : LoopCollection) (U : Set Sphere) :
    {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ U} ≃
      {n // present Γ n ∧ (P493.enumLoop Γ n).trace ⊆ U} :=
  ((slots Γ).subtypeEquiv fun i => by rw [slots_loop]).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (present Γ) fun n => (P493.enumLoop Γ n).trace ⊆ U)

theorem slotsIn_loop {Γ : LoopCollection} {U : Set Sphere}
    (i : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ U}) :
    P493.enumLoop Γ (slotsIn Γ U i) = occurrenceLoop i.1 := P493.enumLoop_occurrenceIndex i.1

theorem loopsBy_iff {F : IGBlueprint.SphereMap} {A U : Set Sphere} {Γ Δ : LoopCollection} :
    S49.LoopsBy F A U Γ Δ ↔
      (∀ i : Occurrence Δ, (occurrenceLoop i).IsSimple) ∧
      (∀ n, present Δ n → (P493.enumLoop Δ n).trace ⊆ A) ∧
      ∃ e : {n // present Δ n} ≃ {n // present Γ n ∧ (P493.enumLoop Γ n).trace ⊆ U},
        ∀ j, (P493.enumLoop Γ (e j)).trace = F '' (P493.enumLoop Δ j).trace := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i => (hb i).1, fun n hn => ?_, (slots Δ).symm.trans (b.trans (slotsIn Γ U)), fun j => ?_⟩
    · rw [P493.enumLoop_slotOccurrence Δ n hn]; exact (hb _).2.1
    · obtain ⟨i, rfl⟩ := (slots Δ).surjective j
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [slotsIn_loop, slots_loop]
      exact (hb i).2.2
  · rintro ⟨h1, h2, e, he⟩
    refine ⟨(slots Δ).trans (e.trans (slotsIn Γ U).symm), fun i => ⟨h1 i, ?_, ?_⟩⟩
    · rw [← slots_loop]; exact h2 _ (slots Δ i).2
    · have h := he (slots Δ i)
      obtain ⟨k, hk⟩ := (slotsIn Γ U).surjective (e (slots Δ i))
      rw [← hk, slotsIn_loop, slots_loop] at h
      simp only [Equiv.trans_apply, ← hk, Equiv.symm_apply_apply]
      exact h

#print axioms measurableSet_equiv
#print axioms loopsBy_iff
end CriticalFK.P1061
