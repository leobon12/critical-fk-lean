import CriticalFK.P02Length
import PositiveQMetric.Appendix.A9Weighted

/-! The endpoint lower sums in P02 are the library's weighted arclength. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

private theorem infAlong_extend {U : Window} (w : U → ℝ)
    (p : C(unitInterval, U)) (a b : unitInterval) :
    HigherDimLQGMetric.infAlong w (extendCurve p) a b =
      ⨅ s ∈ Icc a b, ENNReal.ofReal (w (p s)) := by
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun hs => ?_
    simpa only [extendCurve_coe] using
      (HigherDimLQGMetric.infAlong_le (w := w) (P := extendCurve p)
        (show (s : ℝ) ∈ Icc (a : ℝ) (b : ℝ) from hs))
  · apply HigherDimLQGMetric.le_infAlong
    intro s hs
    let t : unitInterval := ⟨s, a.2.1.trans hs.1, hs.2.trans b.2.2⟩
    have ht : t ∈ Icc a b := hs
    change _ ≤ ENNReal.ofReal (w (extendCurve p (t : ℝ)))
    simpa only [extendCurve_coe] using
      (iInf_le_of_le t (iInf_le_of_le ht le_rfl) :
        (⨅ s ∈ Icc a b, ENNReal.ofReal (w (p s))) ≤ ENNReal.ofReal (w (p t)))

theorem weightedLength_eq_library {U : Window} (ξ : ℝ) (f : ℂ → ℝ)
    (d : Distance U) (p : C(unitInterval, U)) :
    weightedLength ξ f d p = HigherDimLQGMetric.weightedLengthWith
      (fun x y => d (x, y)) (fun x : U => Real.exp (ξ * f x)) (extendCurve p) 0 1 := by
  rw [PositiveQMetric.Appendix.weightedLength_eq_partitionSup]
  let w : U → ℝ := fun x => Real.exp (ξ * f x)
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun h0 => iSup_le fun hn => ?_
    let q : HigherDimLQGMetric.IccPartition 0 1 :=
      ⟨n, fun i => t i, (fun i _ j _ hij => ht hij),
        congrArg Subtype.val h0, congrArg Subtype.val hn⟩
    simpa [HigherDimLQGMetric.IccPartition.sum, q, infAlong_extend, w] using
      (HigherDimLQGMetric.le_partitionSup
        (g := fun s t => HigherDimLQGMetric.infAlong w (extendCurve p) s t *
          d (extendCurve p s, extendCurve p t)) q)
  · refine HigherDimLQGMetric.partitionSup_le fun q => ?_
    let t : ℕ → unitInterval := fun i => ⟨q.t (min i q.n), q.mem_Icc (min_le_right _ _)⟩
    have ht : Monotone t := fun i j hij =>
      q.le_t (min_le_min_right _ hij) (min_le_right _ _)
    have h0 : t 0 = 0 := Subtype.ext (by simp [t, q.zero])
    have hn : t q.n = 1 := Subtype.ext (by simp [t, q.last])
    refine le_iSup_of_le q.n <| le_iSup_of_le t <| le_iSup_of_le ht <|
      le_iSup_of_le h0 <| le_iSup_of_le hn ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q.n := Finset.mem_range.mp hi
    have he (j : ℕ) (hj : j ≤ q.n) : q.t j = (t j : ℝ) := by
      simp [t, min_eq_left hj]
    simp only [he i hi'.le, he (i + 1) hi', infAlong_extend, extendCurve_coe, w]

end CriticalFK.P02
