import CriticalFK.P207PairDomains
import CriticalFK.P206UniformProjection
import IGBlueprint.Lib.N25_1FinGridB
import IGBlueprint.Lib.N30_5FinMkCov
import IGBlueprint.Lib.N25_3FinAdm

/-! Countable, buffered approximations of the actual doubly cut domain.
The definitions apply to all records; admissibility is used only on valid
records. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF
open N25_1Fin

def gridInterior (A : Window) (n : ℕ) : Window := out ⊤ A n

def gridCollar (A : Window) (n : ℕ) : Window := grid ⊤ (points A)ᶜ n

theorem gridInterior_points (A : Window) (n : ℕ) :
    points (gridInterior A n) = (gset (points A)ᶜ n)ᶜ := by
  ext z
  change z ∈ (out ⊤ A n : Set ℂ) ↔ _
  rw [mem_out]
  simp [points, compl_eq_univ_sdiff]

theorem gridCollar_points (A : Window) (n : ℕ) :
    points (gridCollar A n) = interior (gset (points A)ᶜ n) := by
  simp [gridCollar, grid_eq, points, win]

theorem gridCollar_outside (A : Window) (n : ℕ) :
    gridCollar A n = outsideOpens (gridInterior A n) ⊤ := by
  apply TopologicalSpace.Opens.ext
  change points (gridCollar A n) = _
  rw [gridCollar_points]
  change _ = Set.univ ∩ (closure (points (gridInterior A n)))ᶜ
  rw [gridInterior_points, univ_inter, closure_compl, compl_compl]

theorem gridCollar_contains (A : Window) (n : ℕ) :
    (points A)ᶜ ⊆ points (gridCollar A n) := by
  simpa [gridCollar, points] using sub_grid ⊤ (points A)ᶜ n

theorem gridCollar_nonempty {A : Window} (hA : (points A)ᶜ.Nonempty) (n : ℕ) :
    (points (gridCollar A n)).Nonempty := hA.mono (gridCollar_contains A n)

theorem admissible_compl_nonempty {A : Window} (hA : ZBAdmissible A) :
    (points A)ᶜ.Nonempty := by
  by_contra h
  have he : A = ⊤ := TopologicalSpace.Opens.ext
    (compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp h))
  rw [he] at hA
  exact N25_3Fin.not_adm_top hA

theorem gridCollar_antitone (A : Window) : Antitone (gridCollar A) := by
  intro n m hnm
  change points (gridCollar A m) ⊆ points (gridCollar A n)
  rw [gridCollar_points, gridCollar_points]
  exact interior_mono (gset_anti _ hnm)

theorem gridInterior_buffer (A : Window) {n m : ℕ} (hnm : n + 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.thickening ε (points (gridInterior A m))ᶜ ⊆ points (gridCollar A n) := by
  obtain ⟨ε, hε, he⟩ := gset_thick ⊤ (points A)ᶜ hnm
  refine ⟨ε, hε, ?_⟩
  rw [gridInterior_points, compl_compl]
  simpa [gridCollar, points] using he

theorem gridInterior_admissible {A : Window} (hA : ZBAdmissible A) (n : ℕ) :
    ZBAdmissible (gridInterior A n) := zbAdmissible_mono (out_le ⊤ A n) hA

theorem gridInterior_green_limit {A : Window} (hA : ZBAdmissible A) (φ : PlaneTest) :
    Tendsto (fun n => greenCov (points (gridInterior A n)) φ φ) atTop
      (𝓝 (greenCov (points A) φ φ)) :=
  N30_5FinMkCov.tendsto_green_mono hA (out_mono ⊤ A)
    (out_le ⊤ A) (out_sup le_top) φ

theorem pair_gridInterior_admissible {r : PairRecord} {s : Side}
    (hr : ValidPair r s) (n : ℕ) :
    ZBAdmissible (gridInterior (pairDomain (r.1, r.2.1) s) n) :=
  gridInterior_admissible (P207.pairDomain_admissible hr) n

theorem pair_grid_selection_measurable (s : Side) (n : ℕ) (D : Fam) :
    MeasurableSet {r : PairRecord | pk (points (pairDomain (r.1, r.2.1) s))ᶜ n = D} := by
  simpa [points, compl_eq_univ_sdiff] using
    (P207.measurable_pairDomain s) (measurableSet_pk ⊤ n D)

end CriticalFK.P206
