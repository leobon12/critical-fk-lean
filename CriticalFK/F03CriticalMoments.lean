import CriticalFK.F03MomentConvergence
import CriticalFK.F03Endpoints

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The limiting cut gives the disk moments at criticality. -/
theorem critical_moment_limit {A B c : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hAB : ∀ n, A n < B n) (hc : ∀ n, 0 < c n)
    (hmean : ∀ n, moment (A n) (B n) 1 = c n)
    (hnorm : ∀ n, c n ^ 2 - A n * B n * moment (A n) (B n) (-1) ^ 2 = 8)
    (hlim : Tendsto c atTop (𝓝 cStar)) (p : ℕ) :
    Tendsto (fun n => diskMoment (A n) (B n) (c n) p) atTop
      (𝓝 (diskMoment 0 ((π * cStar / 2) ^ 2) cStar p)) := by
  obtain ⟨ha, hb, _⟩ := critical_cut_limit hA hAB hc hmean hnorm hlim
  have ha' : Tendsto A atTop (𝓝 0) := by
    have he : (fun n => sqrt (A n) ^ 2) = A := by
      funext n
      exact sq_sqrt (hA n).le
    simpa only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ha.pow 2
  have hb' : Tendsto B atTop (𝓝 ((π * cStar / 2) ^ 2)) := by
    have he : (fun n => sqrt (B n) ^ 2) = B := by
      funext n
      exact sq_sqrt ((hA n).trans (hAB n)).le
    simpa only [he] using hb.pow 2
  apply diskMoment_tendsto hA hAB ha' hb' hlim le_rfl _ p
  unfold cStar
  positivity

end CriticalFK.F03
