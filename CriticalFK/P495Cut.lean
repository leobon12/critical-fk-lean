import CriticalFK.S48StatementsSphere

/-! P495: the cut kernel is a probability kernel supported on actual ring cuts. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open ST1 S03 S09 S48

theorem cutDirac_univ (hRing : CriticalFK.S03.U3_ring) {n : ℕ+} (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2) (t : Flag n) :
    P191.cutDirac M L t univ = if t ∈ P85.starts (representative M) L then 1 else 0 := by
  by_cases h : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧
      t.2 = false
  · obtain ⟨q, hq⟩ := P85.selected_exists hRing (m := ⟨M, L, t, h.1⟩) h.2 rfl rfl
    have ht : t ∈ P85.starts (representative M) L := by simp [P85.starts, h]
    rw [P191.cutDirac, dite_eq_left h, hq, ite_eq_left ht]
    simp [P191.cutPoint]
  · have ht : t ∉ P85.starts (representative M) L := by simpa [P85.starts] using h
    rw [P191.cutDirac, dite_eq_right h, ite_eq_right ht]
    rfl

theorem cutLaw_probability (hRing : CriticalFK.S03.U3_ring) {n : ℕ+} (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2) :
    IsProbabilityMeasure (P191.cutLaw M L) := by
  have hp := P70.interface_perimeter_positive (representative M) L
  have hsum : (∑ t : Flag n, P191.cutDirac M L t univ) =
      ((bluePerimeter (representative M) L + redPerimeter (representative M) L : ℕ) : ℝ≥0∞) := by
    simp_rw [cutDirac_univ hRing]
    simp [P85.starts_card]
  constructor
  rw [P191.cutLaw, Measure.smul_apply, Measure.finsetSum_apply, hsum, smul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hp), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by finiteness)

/-- The existential darts do not add a measurability requirement: the code space is discrete. -/
def FiniteCut (x : FiniteMarked) (c : P191.CutCode) : Prop :=
  ∃ (t : Flag x.1.1)
    (e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2), CutDarts x t c e

theorem cutDirac_actual (x : FiniteMarked) (t : Flag x.1.1) :
    ∀ᵐ c ∂P191.cutDirac x.1.2.1 x.2.1 t, FiniteCut x c := by
  unfold P191.cutDirac
  split_ifs with h
  · cases hc : selectedCut ⟨x.1.2.1, x.2.1, t, h.1⟩
        (bluePerimeter (representative x.1.2.1) x.2.1)
        (redPerimeter (representative x.1.2.1) x.2.1) with
    | none => simp [P191.cutPoint]
    | some q =>
      simp only [P191.cutPoint]
      apply (ae_dirac_iff MeasurableSet.of_discrete).2
      obtain ⟨e, he⟩ := cutDarts_of_ringCut (x := x) (t := t) h.2 h.1
        ⟨(bluePerimeter (representative x.1.2.1) x.2.1,
          redPerimeter (representative x.1.2.1) x.2.1), q⟩
        (P85.selected_spec hc)
      exact ⟨t, e, he⟩
  · simp

theorem cutLaw_actual (x : FiniteMarked) :
    ∀ᵐ c ∂P191.cutLaw x.1.2.1 x.2.1, FiniteCut x c := by
  unfold P191.cutLaw
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.2
  intro t _
  exact cutDirac_actual x t

#print axioms cutLaw_probability
#print axioms cutLaw_actual
end CriticalFK.P495
