import CriticalFK.F04KilledPower
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth interior cutoffs exhausting the positive quadrant. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

def coreBox (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)

def outerBox (n : ℕ) : Set (ℝ × ℝ) :=
  Ioo (1 / ((n : ℝ) + 3)) ((n : ℝ) + 3) ×ˢ Ioo (1 / ((n : ℝ) + 3)) ((n : ℝ) + 3)

def closedOuterBox (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (1 / ((n : ℝ) + 3)) ((n : ℝ) + 3) ×ˢ Icc (1 / ((n : ℝ) + 3)) ((n : ℝ) + 3)

lemma core_subset_outer (n : ℕ) : coreBox n ⊆ outerBox n := by
  have hn : (n : ℝ) + 2 < (n : ℝ) + 3 := by linarith
  have hi : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) hn
  rintro z ⟨hx, hy⟩
  exact ⟨⟨hi.trans_le hx.1, hx.2.trans_lt hn⟩, ⟨hi.trans_le hy.1, hy.2.trans_lt hn⟩⟩

lemma closedOuterBox_positive (n : ℕ) : closedOuterBox n ⊆ positiveQuadrant := by
  rintro z ⟨hx, hy⟩
  have hp : 0 < 1 / ((n : ℝ) + 3) := by positivity
  exact ⟨hp.trans_le hx.1, hp.trans_le hy.1⟩

theorem exists_interior_cutoff (n : ℕ) :
    ∃ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z ∈ coreBox n, φ z = 1) ∧ tsupport φ ⊆ positiveQuadrant := by
  obtain ⟨φ, hd, hr, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (s := outerBox n) (t := coreBox n) (isOpen_Ioo.prod isOpen_Ioo)
    (isClosed_Icc.prod isClosed_Icc) (core_subset_outer n)
  have ht : tsupport φ ⊆ closedOuterBox n := by
    rw [tsupport, hs]
    apply closure_minimal
    · rintro z ⟨hx, hy⟩
      exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
    · exact isClosed_Icc.prod isClosed_Icc
  have hc : HasCompactSupport φ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure ht
  exact ⟨φ, hd, hc, fun z => hr (mem_range_self z), fun z hz => (he z).mp hz,
    ht.trans (closedOuterBox_positive n)⟩

def interiorCutoff (n : ℕ) : (ℝ × ℝ) → ℝ := (exists_interior_cutoff n).choose

lemma interiorCutoff_spec (n : ℕ) :
    ContDiff ℝ 2 (interiorCutoff n) ∧ HasCompactSupport (interiorCutoff n) ∧
      (∀ z, interiorCutoff n z ∈ Icc 0 1) ∧
      (∀ z ∈ coreBox n, interiorCutoff n z = 1) ∧
      tsupport (interiorCutoff n) ⊆ positiveQuadrant :=
  (exists_interior_cutoff n).choose_spec

def powerApprox (k n : ℕ) (z : ℝ × ℝ) : ℝ := interiorCutoff n z * killedPower k z

lemma powerApprox_contDiff (k n : ℕ) : ContDiff ℝ 2 (powerApprox k n) :=
  cutoff_power_contDiff (interiorCutoff_spec n).1 (interiorCutoff_spec n).2.2.2.2 k

lemma powerApprox_compact (k n : ℕ) : HasCompactSupport (powerApprox k n) :=
  cutoff_power_compact (interiorCutoff_spec n).2.1 k

lemma powerApprox_bounds (k n : ℕ) (z : ℝ × ℝ) :
    0 ≤ powerApprox k n z ∧ powerApprox k n z ≤ killedPower k z :=
  cutoff_power_le (interiorCutoff_spec n).2.2.1 k z

lemma powerApprox_eq_on_core (k n : ℕ) {z : ℝ × ℝ} (hz : z ∈ coreBox n) :
    powerApprox k n z = killedPower k z := by
  rw [powerApprox, (interiorCutoff_spec n).2.2.2.1 z hz, one_mul]

#print axioms exists_interior_cutoff
#print axioms powerApprox_contDiff

end CriticalFK.F04.Localization
