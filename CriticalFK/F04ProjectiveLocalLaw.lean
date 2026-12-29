import CriticalFK.F04LocalLawConsistency
import IGBlueprint.Lib.N21_2Projective

/-! # A probability law on compatible compactly stopped Cauchy paths. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def exitLevel (z : ℝ × ℝ) (n : ℕ) : CadlagPath → ℝ≥0 :=
  boxExit z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)

def levelLaw (P : Measure CadlagPath) (z : ℝ × ℝ) (n : ℕ) : Measure StoppedPath :=
  stoppedLocalLaw P z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)

def levelRestriction (z : ℝ × ℝ) (n : ℕ) : StoppedPath → StoppedPath :=
  restrictStopped z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)

lemma coreBox_mono {m n : ℕ} (hmn : m ≤ n) : coreBox m ⊆ coreBox n := by
  have h : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
  have hi : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) h
  exact Set.prod_mono (Icc_subset_Icc hi h) (Icc_subset_Icc hi h)

lemma exitLevel_mono (z : ℝ × ℝ) {m n : ℕ} (hmn : m ≤ n) (w : CadlagPath) :
    exitLevel z m w ≤ exitLevel z n w := by
  have h : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
  exact boxExit_mono z (one_div_le_one_div_of_le (by positivity) h) h
    (by exact_mod_cast Nat.add_le_add_right hmn 1) w

theorem levelLaw_probability {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {n : ℕ} (hz : z ∈ coreBox n) : IsProbabilityMeasure (levelLaw P z n) :=
  stoppedLocalLaw_probability hP (by positivity) hz _

theorem levelLaw_consistency {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {m n : ℕ} (hz : z ∈ coreBox m) (hmn : m ≤ n) :
    (levelLaw P z n).map (levelRestriction z m) = levelLaw P z m :=
  stoppedLocalLaw_consistency hP (by positivity) (by positivity) hz (coreBox_mono hmn hz)
    _ _ (exitLevel_mono z hmn)

theorem exists_local_path_sequence {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) :
    ∃ Q : Measure (ℕ → StoppedPath), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun v => v n) = levelLaw P z (N + n)) ∧
      (∀ᵐ v ∂Q, ∀ n, levelRestriction z (N + n) (v (n + 1)) = v n) := by
  haveI : Nonempty StoppedPath := ⟨0, ⟨fun _ => 0, IsCadlag.const⟩⟩
  haveI : ∀ n, IsProbabilityMeasure (levelLaw P z (N + n)) :=
    fun n => levelLaw_probability hP (coreBox_mono (Nat.le_add_right N n) hz)
  apply IGBlueprint.Lib.N21_2.exists_compatible_sequence
    (fun n => levelLaw P z (N + n)) (fun n => levelRestriction z (N + n))
  · exact fun n => measurable_restrictStopped hP z _ _ _
  · intro n
    exact levelLaw_consistency hP (coreBox_mono (Nat.le_add_right N n) hz)
      (by omega)

theorem exists_initial_coreBox {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∃ N : ℕ, z ∈ coreBox N := by
  obtain ⟨N, hN⟩ := (eventually_contains_box (lt_min hz.1 hz.2) (max z.1 z.2)).exists
  exact ⟨N, hN ⟨⟨min_le_left _ _, le_max_left _ _⟩,
    ⟨min_le_right _ _, le_max_right _ _⟩⟩⟩

#print axioms IGBlueprint.Lib.N21_2.exists_compatible_sequence
#print axioms exists_local_path_sequence

end CriticalFK.F04.Localization
