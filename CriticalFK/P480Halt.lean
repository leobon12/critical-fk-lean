import CriticalFK.P480Atoms
import CriticalFK.P160Chain

/-! P480: the probability that no step is admissible. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

theorem filling_exists (p : ℕ) : ∃ D : S08.Filling, D.1 = p := by
  by_contra h
  push Not at h
  have := crit_sum p
  simp only [crit_other (h _), tsum_zero] at this
  exact zero_ne_one this

theorem crit_pos {D : S08.Filling} {p : ℕ} (h : D.1 = p) : crit p {D} ≠ 0 := by
  rw [crit_atom h]
  refine ENNReal.div_ne_zero.mpr ⟨?_, Z_ne_top p⟩
  rw [fWeight, S03.diskWeight]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (ENNReal.ofReal_pos.mpr P75.X_pos).ne')

/-- The disk with one coin. -/
def oneLaw (b : S08.SideLengths) : Measure (S08.Filling × unitInterval) := (crit b.perimeter).prod volume
instance (b) : IsProbabilityMeasure (oneLaw b) := by unfold oneLaw; infer_instance

def haltSet (b : S08.SideLengths) : Set (S08.Filling × unitInterval) := {z | Halts b z.1 z.2}

theorem haltSet_measurable (b) : MeasurableSet (haltSet b) := by
  refine countable_fst_measurable fun D => ?_
  convert! haltS_measurable b D using 1
  ext u; exact halts_iff b D u

/-- The step `a` with the pieces `C`, `E` is admissible. -/
def stepSet (b : S08.SideLengths) (q : Step × S08.Filling × S08.Filling) : Set (S08.Filling × unitInterval) :=
  {D | D.1 = b.perimeter ∧ S08.lengthStep b q.1 ≠ none ∧ FAttach D q.1 q.2.1 q.2.2} ×ˢ fitSet q.1

theorem stepSet_measurable (b q) : MeasurableSet (stepSet b q) :=
  MeasurableSet.prod .of_discrete (fitSet_measurable q.1)

theorem stepSet_mass (b : S08.SideLengths) (a : Step) :
    S08.peelStepMass b a ≤ ∑' p : S08.Filling × S08.Filling, oneLaw b (stepSet b (a, p)) := by
  cases hc : S08.lengthStep b a with
  | none => rw [P160.mass_none hc]; exact bot_le
  | some c =>
    have h : ∀ p : S08.Filling × S08.Filling,
        S08.peelStepMass b a * (crit a.child {p.1} * crit c.perimeter {p.2}) ≤ oneLaw b (stepSet b (a, p)) := by
      rintro ⟨C, E⟩
      by_cases hC : C.1 = a.child
      · by_cases hE : E.1 = c.perimeter
        · obtain ⟨D, hD, hA⟩ := fatt_exists hc C E hC hE
          rw [← step_atom hD hc hA, oneLaw, stepSet, Measure.prod_prod]
          refine mul_le_mul_left (measure_mono ?_) _
          rintro _ rfl
          exact ⟨hD, by simp [hc], hA⟩
        · rw [crit_other hE, mul_zero, mul_zero]; exact bot_le
      · rw [crit_other hC, zero_mul, mul_zero]; exact bot_le
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum h)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, crit_sum, mul_one]

theorem stepLaw_univ (b : S08.SideLengths) : S08.peelStepLaw b univ = ∑' a, S08.peelStepMass b a := by
  rw [S08.peelStepLaw, Measure.sum_apply _ .univ]; simp

theorem halt_add_le (b : S08.SideLengths) : oneLaw b (haltSet b) + S08.peelStepLaw b univ ≤ 1 := by
  have hd : Pairwise (Function.onFun Disjoint (stepSet b)) := by
    rintro ⟨a, C, E⟩ ⟨a', C', E'⟩ hne
    refine disjoint_left.mpr ?_
    rintro ⟨D, u⟩ ⟨⟨h1, h2, h3⟩, h4⟩ ⟨⟨h1', h2', h3'⟩, h4'⟩
    obtain ⟨rfl, rfl, rfl⟩ := h3.unique h1 h3' h4 h4' h2 h2'
    exact hne rfl
  have h1 : S08.peelStepLaw b univ ≤ oneLaw b (⋃ q, stepSet b q) := by
    rw [measure_iUnion hd (stepSet_measurable b), stepLaw_univ, ENNReal.tsum_prod']
    exact ENNReal.tsum_le_tsum (stepSet_mass b)
  have h2 : Disjoint (haltSet b) (⋃ q, stepSet b q) := by
    refine disjoint_left.mpr ?_
    rintro ⟨D, u⟩ h h'
    obtain ⟨⟨a, C, E⟩, ⟨-, h2, h3⟩, h4⟩ := mem_iUnion.mp h'
    exact h2 ((halts_iff b D u).mp h a C E h3 h4)
  calc _ ≤ oneLaw b (haltSet b) + oneLaw b (⋃ q, stepSet b q) := by gcongr
    _ = oneLaw b (haltSet b ∪ ⋃ q, stepSet b q) := (measure_union h2 (.iUnion (stepSet_measurable b))).symm
    _ ≤ 1 := prob_le_one

theorem halt_le (b : S08.SideLengths) : oneLaw b (haltSet b) ≤ 1 - S08.peelStepLaw b univ :=
  ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (halt_add_le b))) (halt_add_le b)

theorem halt_pos (b : S08.SideLengths) : oneLaw b (haltSet b) ≠ 0 := by
  obtain ⟨C₀, hC⟩ := filling_exists b.left
  obtain ⟨E₀, hE⟩ := filling_exists b.right
  obtain ⟨D, hD, hB⟩ := brJ_exists C₀ E₀
  have hp : D.1 = b.perimeter := by rw [hD, hC, hE]; rfl
  have hs : ∀ u, Halts b D u := by
    intro u
    rw [halts_iff]
    intro a C E hA _
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hq := step_perimeter hc
    rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩ <;> dsimp only [S08.SideLengths.get] at hq
    · obtain ⟨h1, E₁, -, -, h4⟩ := (fatt_left D C E j).mp hA
      obtain ⟨rfl, rfl⟩ := hB.pieces_unique h4
      omega
    · obtain ⟨h1, E₁, -, -, h4⟩ := (fatt_right D C E j).mp hA
      obtain ⟨rfl, rfl⟩ := hB.pieces_unique h4
      omega
    · obtain ⟨h0, h1, E₁, -, h3, h4⟩ := (fatt_face D C E t runs).mp hA
      obtain ⟨w, hw⟩ := reads_runs t runs h0 _ h1
      exact not_both hB h4 h0 (h4.bound h3) hw
  have h1 : ({D} : Set S08.Filling) ×ˢ (univ : Set unitInterval) ⊆ haltSet b := by
    rintro ⟨_, u⟩ ⟨rfl, -⟩; exact hs u
  have h2 := measure_mono (μ := oneLaw b) h1
  rw [oneLaw, Measure.prod_prod, measure_univ, mul_one] at h2
  exact fun h0 => crit_pos hp (le_antisymm (h2.trans h0.le) bot_le)

theorem haltLaw_eq (b : S08.SideLengths) :
    haltLaw b = (ProbabilityTheory.cond (oneLaw b) (haltSet b)).map Prod.fst := rfl

instance (b : S08.SideLengths) : IsProbabilityMeasure (haltLaw b) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (halt_pos b)
  exact ⟨by rw [haltLaw_eq, Measure.map_apply measurable_fst .univ, preimage_univ]; exact measure_univ⟩

theorem haltMass_le (b : S08.SideLengths) (E : S08.Filling) :
    haltMass b E ≤ (1 - S08.peelStepLaw b univ) * haltLaw b {E} := by
  have h1 : haltLaw b {E} = (oneLaw b (haltSet b))⁻¹ * haltMass b E := by
    rw [haltLaw_eq, Measure.map_apply measurable_fst (measurableSet_singleton _),
      ProbabilityTheory.cond_apply (haltSet_measurable b)]
    congr 1
    rw [haltMass, ← Measure.prod_prod, oneLaw]
    congr 1
    ext ⟨D, u⟩
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, (halts_iff b _ u).mp h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(halts_iff b _ u).mpr h, rfl⟩
  calc haltMass b E = oneLaw b (haltSet b) * haltLaw b {E} := by
        rw [h1, ← mul_assoc, ENNReal.mul_inv_cancel (halt_pos b) (measure_ne_top _ _), one_mul]
    _ ≤ _ := by gcongr; exact halt_le b

end CriticalFK.P480
