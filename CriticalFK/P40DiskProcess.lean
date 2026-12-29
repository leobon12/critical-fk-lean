import CriticalFK.P40Patch
import IGBlueprint.Lib.N76_1FinDirLaw
import MoT.S03A1AP

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric
open IGBlueprint.Lib

namespace CriticalFK.P40

lemma disk_admissible (a : ℂ) (R : ℝ) : ZBAdmissible (S01.diskWindow a R) :=
  zbAdmissible_of_isBounded isBounded_ball

lemma disk_zeroGFF (a : ℂ) (R : ℝ) :
    IsZeroBoundaryGFF (S01.diskWindow a R) id (S01.diskLaw a R) :=
  N25_2.isZeroBoundaryGFF_gffLaw_zero (disk_admissible a R)

lemma disk_test_cov (a : ℂ) (R : ℝ) (p q : Test (S01.diskWindow a R)) :
    QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R)) p q =
      MoT.S03F1.pair (MoT.S03A1A.zbK a R) p q := by
  change QuantumZipper.zeroGFFTestCov (S01.diskWindow a R : Set ℂ) p q = _
  rw [← (disk_zeroGFF a R).process.covariance_eq p q]
  exact (MoT.S03F1.isGauss_iff_gau.mp (MoT.S03A1A.zb_gauss (disk_zeroGFF a R))).cov
    (MoT.S03A1A.split_zb a R).ker (Submodule.mem_top) (Submodule.mem_top)

lemma measurable_circle (U : Window) (x : ℂ) (r : ℝ) :
    Measurable (fun h : Fld U => quantumCircle h x r) :=
  (N76_1Readings.measurable_quantumCircle U).comp
    (measurable_id.prodMk (measurable_const (a := (x, r))))

lemma disk_circle_cov_limit (a : ℂ) (R : ℝ) {x y : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : closedBall x r ⊆ points (S01.diskWindow a R))
    (hy : closedBall y s ⊆ points (S01.diskWindow a R)) :
    Tendsto (fun n => QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R))
      (circleTest (U := S01.diskWindow a R) x r n) (circleTest (U := S01.diskWindow a R) y s n)) atTop
      (𝓝 cov[fun h => quantumCircle h x r, fun h => quantumCircle h y s; S01.diskLaw a R]) := by
  let p : Bool → ℂ × ℝ := fun b => if b then (x, r) else (y, s)
  have hv : ∀ b, 0 < (p b).2 ∧ closedBall (p b).1 (p b).2 ⊆ points (S01.diskWindow a R) := by
    intro b; cases b
    · exact ⟨hs, hy⟩
    · exact ⟨hr, hx⟩
  have h := N76_1ProcessLaw.actual_process_limit (disk_admissible a R)
    (fun n b => circleTest (U := S01.diskWindow a R) (p b).1 (p b).2 n)
    (fun b h => quantumCircle h (p b).1 (p b).2)
    (fun b => measurable_circle _ _ _) (fun b =>
      (disk_rawGood a R).mono fun h hh => hh _ _ (hv b))
  exact h.2.2 true false

lemma disk_increment_square_limit (a : ℂ) (R : ℝ) {x y : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : closedBall x r ⊆ points (S01.diskWindow a R))
    (hy : closedBall y s ⊆ points (S01.diskWindow a R)) :
    Tendsto (fun n => QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R))
      (circleTest (U := S01.diskWindow a R) x r n - circleTest y s n : Test (S01.diskWindow a R))
      (circleTest (U := S01.diskWindow a R) x r n - circleTest y s n : Test (S01.diskWindow a R)))
      atTop (𝓝 (∫ h, |quantumCircle h x r - quantumCircle h y s| ^ 2 ∂S01.diskLaw a R)) := by
  let X : Unit → Fld (S01.diskWindow a R) → ℝ := fun _ h => quantumCircle h x r - quantumCircle h y s
  have hm : ∀ u, Measurable (X u) := fun _ => (measurable_circle _ _ _).sub (measurable_circle _ _ _)
  have hl : ∀ u, ∀ᵐ h ∂S01.diskLaw a R, Tendsto (fun n => h
      (circleTest (U := S01.diskWindow a R) x r n - circleTest y s n : Test (S01.diskWindow a R)))
      atTop (𝓝 (X u h)) := by
    intro u
    filter_upwards [disk_rawGood a R] with h hh
    exact ((hh _ _ ⟨hr, hx⟩).sub (hh _ _ ⟨hs, hy⟩)).congr fun n => (map_sub h _ _).symm
  have hg := N76_1ProcessLaw.actual_process_limit (disk_admissible a R)
    (fun n (_ : Unit) => (circleTest (U := S01.diskWindow a R) x r n - circleTest y s n :
      Test (S01.diskWindow a R))) X hm hl
  have hc := hg.2.2 () ()
  simp only [covariance, hg.2.1 (), sub_zero, ← pow_two, sq_abs, X] at hc ⊢
  exact hc

end CriticalFK.P40
