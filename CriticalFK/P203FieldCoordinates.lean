import CriticalFK.P203LocalLaw
import CriticalFK.P206Coding
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_2FieldSequence

/-! A countable measurable code for one scalar field class. The code retains
the common phase; it does not choose independent constants on the balls. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10

def fieldBall (n : ℕ) : Window := win (Metric.ball (0 : ℂ) ((n : ℝ) + 1))

theorem points_fieldBall (n : ℕ) :
    points (fieldBall n) = Metric.ball 0 ((n : ℝ) + 1) :=
  Lib.N25_2.points_ballWin _ _

theorem fieldBall_nonempty (n : ℕ) : (points (fieldBall n)).Nonempty := by
  rw [points_fieldBall]
  exact ⟨0, Metric.mem_ball_self (by positivity)⟩

theorem fieldBall_mono {n m : ℕ} (h : n ≤ m) : fieldBall n ≤ fieldBall m := by
  change points (fieldBall n) ⊆ points (fieldBall m)
  simp only [points_fieldBall]
  exact Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right h 1)

theorem test_support_in_fieldBall (φ : PlaneTest) :
    ∃ n : ℕ, tsupport φ ⊆ points (fieldBall n) := by
  obtain ⟨r, _, hs⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, ?_⟩
  rw [points_fieldBall]
  exact hs.trans (Metric.ball_subset_ball (by linarith))

theorem local_auxiliary_standardBorel (U : Window) (hU : (points U).Nonempty) :
    StandardBorelSpace (LocalAuxiliaryField U) := by
  let : Fact (points U).Nonempty := ⟨hU⟩
  let : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  exact P206.standardBorel_retract
    (Lib.N21_2Fin.measurable_rep commonPeriod_pos)
    (Lib.N21_2Fin.measurable_reduce _) (Lib.N21_2Fin.reduce_rep commonPeriod_pos)

theorem measurable_localField (U : Window) : Measurable (localField U) :=
  (Lib.N21_2Fin.measurable_reduce _).comp
    ((Lib.N25_2.measurable_restrictField le_top).comp
      (Lib.N21_2.measurable_rep commonPeriod_pos))

def fieldCoordinates (J : AuxiliaryField) (n : ℕ) :
    LocalAuxiliaryField (fieldBall n) := localField (fieldBall n) J

theorem measurable_fieldCoordinates : Measurable fieldCoordinates :=
  Measurable.of_eval fun n => measurable_localField (fieldBall n)

theorem fieldCoordinates_injective : Function.Injective fieldCoordinates := by
  intro J K hJK
  let : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  have he : (Measure.dirac J : Measure AuxiliaryField) = Measure.dirac K := by
    apply Lib.N21_2.modField_unique_of_characters commonPeriod_pos
      Lib.N21_2.mass_unitTest
    intro φ hφ
    simp only [integral_dirac]
    obtain ⟨n, hs⟩ := test_support_in_fieldBall φ
    rw [← character_localField (fieldBall_nonempty n) hφ hs J,
      ← character_localField (fieldBall_nonempty n) hφ hs K]
    exact congrArg (fun L => L.character
      (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test (fieldBall n)))
      (congrFun hJK n)
  by_contra hne
  have hv := congrArg (fun μ : Measure AuxiliaryField => μ {J}) he
  simp [Ne.symm hne] at hv

theorem fieldCoordinates_embedding : MeasurableEmbedding fieldCoordinates := by
  let : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  let (n : ℕ) : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) :=
    local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  exact measurable_fieldCoordinates.measurableEmbedding fieldCoordinates_injective

def fieldDecode : (∀ n, LocalAuxiliaryField (fieldBall n)) → AuxiliaryField :=
  fieldCoordinates_embedding.invFun

theorem measurable_fieldDecode : Measurable fieldDecode :=
  fieldCoordinates_embedding.measurable_invFun

theorem fieldDecode_coordinates (J : AuxiliaryField) :
    fieldDecode (fieldCoordinates J) = J :=
  fieldCoordinates_embedding.leftInverse_invFun J

theorem localField_trans {U V : Window} (hVU : V ≤ U)
    (hU : (points U).Nonempty) (J : AuxiliaryField) :
    (localField U J).part V = localField V J := by
  let : Fact (points U).Nonempty := ⟨hU⟩
  change (reduceField commonPeriod (restrictField U J.rep)).part V = _
  rw [Lib.N21_2.part_reduce commonPeriod_pos hVU (Lib.N21_2Fin.mass_unitTest),
    Lib.N21_2.restrictField_trans hVU le_top]
  rfl

theorem fieldCoordinates_compatible (J : AuxiliaryField) (n m : ℕ) (h : n ≤ m) :
    (fieldCoordinates J m).part (fieldBall n) = fieldCoordinates J n :=
  localField_trans (fieldBall_mono h) (fieldBall_nonempty m) J

end CriticalFK.P203
