import CriticalFK.P493SmallJump
import CriticalFK.P493TreeArea

/-! Measurable small-jump selectors, with no exceptional choice on junk paths. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S07

def smallEligible (m : ℕ) (ε : ℝ) (v : CornerPath) (j : ℕ) : Prop :=
  m ≤ j ∧ 0 < jumpSize v j ∧ jumpSize v j < ε

def smallPick (m : ℕ) (ε : ℝ) (v : CornerPath) : Option ℕ :=
  if h : ∃ j, smallEligible m ε v j then some (Nat.find h) else none

theorem smallPick_some_iff (m : ℕ) (ε : ℝ) (v : CornerPath) (j : ℕ) :
    smallPick m ε v = some j ↔
      smallEligible m ε v j ∧ ∀ i < j, ¬ smallEligible m ε v i := by
  unfold smallPick
  split_ifs with h
  · simp only [Option.some.injEq, Nat.find_eq_iff]
  · simp only [reduceCtorEq, false_iff, not_and]
    exact fun hj => (h ⟨j, hj⟩).elim

theorem smallPick_none_iff (m : ℕ) (ε : ℝ) (v : CornerPath) :
    smallPick m ε v = none ↔ ¬ ∃ j, smallEligible m ε v j := by
  unfold smallPick
  split_ifs <;> simp_all

theorem measurableSet_smallEligible (m : ℕ) (ε : ℝ) (j : ℕ) :
    MeasurableSet {v | smallEligible m ε v j} :=
  (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (P156.measurable_jumpSize j)).inter
      (measurableSet_lt (P156.measurable_jumpSize j) measurable_const))

theorem measurableSet_has_small (m : ℕ) (ε : ℝ) :
    MeasurableSet {v | ∃ j, smallEligible m ε v j} := by
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_smallEligible m ε)

theorem measurable_smallPick (m : ℕ) (ε : ℝ) : Measurable (smallPick m ε) := by
  apply measurable_to_countable'
  intro j
  cases j with
  | none =>
    simp only [preimage, mem_singleton_iff, smallPick_none_iff]
    exact (measurableSet_has_small m ε).compl
  | some j =>
    simp only [preimage, mem_singleton_iff, smallPick_some_iff, ofPred_and]
    exact (measurableSet_smallEligible m ε j).inter
      (by simp only [ofPred_forall]; exact MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun _ => (measurableSet_smallEligible m ε i).compl)

theorem smallPick_valid (m : ℕ) (ε : ℝ) (v : CornerPath) (j : ℕ)
    (hj : smallPick m ε v = some j) : (jumpEnumeration v j).isSome := by
  have hp := ((smallPick_some_iff m ε v j).1 hj).1.2.1
  cases he : jumpEnumeration v j with
  | none => simp [jumpSize, he] at hp
  | some z => simp

theorem ae_has_small (h1 : S07.L5_1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v ∂uniformSplitLaw 1, ∃ j, smallEligible m ε v j := by
  change uniformSplitLaw 1 {v | ¬ ∃ j, smallEligible m ε v j} = 0
  have hm : Measurable (fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u))) :=
    (P165.measurable_cornerLaw h1).comp (P156.measurable_split 1)
  have hs : MeasurableSet {v | ¬ ∃ j, smallEligible m ε v j} :=
    (measurableSet_has_small m ε).compl
  rw [uniformSplitLaw, Measure.bind_apply hs hm.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hz := P156.split_mem (s := 1) one_pos hu
  let z : ℝ × ℝ := (1 * u, 1 * (1 - u))
  have hQ := (h1.2 z hz).1
  have ha : ∀ᵐ v ∂cornerLaw z, ∀ c : ℚ, (c : ℝ) ≠ z.1 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → sidePath v .left t ≠ c := by
    apply ae_all_iff.2
    intro c
    by_cases hc : (c : ℝ) = z.1
    · exact Eventually.of_forall fun _ h => (h hc).elim
    · filter_upwards [P145.corner_avoids_level h1.1 hQ hc] with v hv _
      exact hv
  have hg : ∀ᵐ v ∂cornerLaw z, ∃ j, smallEligible m ε v j := by
    filter_upwards [(h1.2 z hz).2.1, ha] with v hv ha
    exact exists_small_jump_label hv hz.1 ha m hε
  exact hg

theorem ae_smallPick (h1 : S07.L5_1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v ∂uniformSplitLaw 1, ∃ j, smallPick m ε v = some j ∧
      m ≤ j ∧ 0 < jumpSize v j ∧ jumpSize v j < ε := by
  filter_upwards [ae_has_small h1 m hε] with v hv
  refine ⟨Nat.find hv, ?_, Nat.find_spec hv⟩
  simp [smallPick, hv]

#print axioms measurable_smallPick
#print axioms ae_smallPick
end CriticalFK.P493
