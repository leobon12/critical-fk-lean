import CriticalFK.P02Definitions
import HigherDimLQGMetric.Metric.Partition
import LQGMetric.Metric.InternalLimit

/-! The partition convention in P02 agrees with the library's path length.
These bridges are deterministic and do not require a connected window. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

def extendCurve {U : Window} (p : C(unitInterval, U)) : ℝ → U :=
  fun t => p (projIcc 0 1 zero_le_one t)

@[simp] theorem extendCurve_coe {U : Window} (p : C(unitInterval, U))
    (t : unitInterval) : extendCurve p t = p t := by
  simp [extendCurve]

theorem continuous_extendCurve {U : Window} (p : C(unitInterval, U)) :
    Continuous (extendCurve p) :=
  p.continuous.comp continuous_projIcc

theorem curveLength_eq_curveLengthWith {U : Window} (d : Distance U)
    (p : C(unitInterval, U)) :
    curveLength d p = HigherDimLQGMetric.curveLengthWith
      (fun x y => d (x, y)) (extendCurve p) 0 1 := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun h0 => iSup_le fun hn => ?_
    let q : HigherDimLQGMetric.IccPartition 0 1 :=
      ⟨n, fun i => t i, (fun i _ j _ hij => ht hij),
        congrArg Subtype.val h0, congrArg Subtype.val hn⟩
    simpa [HigherDimLQGMetric.IccPartition.sum, HigherDimLQGMetric.curveLengthWith, q] using
      (HigherDimLQGMetric.le_partitionSup
        (g := fun s t => d (extendCurve p s, extendCurve p t)) q)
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
    have he (j : ℕ) (hj : j ≤ q.n) :
        extendCurve p (q.t j) = p (t j) := by
      change p (projIcc 0 1 zero_le_one (q.t j)) = p (t j)
      congr 1
      apply Subtype.ext
      simp [t, min_eq_left hj, projIcc_of_mem zero_le_one (q.mem_Icc hj)]
    exact congrArg₂ (fun x y => d (x, y)) (he i hi'.le) (he (i + 1) hi')

abbrev metricSpace {U : Window} (d : Distance U) (hd : IsLocalLengthMetric d) :
    EMetricSpace U := by
  let m : EMetricSpace U :=
    { PseudoEMetricSpace.ofEDist (fun x y => d (x, y)) hd.metric.1
        hd.metric.2.2.1 hd.metric.2.2.2 with
      eq_of_edist_eq_zero := hd.metric.2.1 _ _ }
  apply m.replaceTopology
  apply TopologicalSpace.ext
  funext A
  apply propext
  rw [hd.topology A, @EMetric.isOpen_iff U A m.toPseudoEMetricSpace]
  change (∀ x ∈ A, ∃ ε : ℝ≥0∞, 0 < ε ∧ {y | d (x, y) < ε} ⊆ A) ↔
    (∀ x ∈ A, ∃ ε : ℝ≥0∞, 0 < ε ∧ {y | d (y, x) < ε} ⊆ A)
  simp only [hd.metric.2.2.1]

theorem curveLength_eq_library {U : Window} (d : Distance U)
    (hd : IsLocalLengthMetric d) (p : C(unitInterval, U)) :
    curveLength d p = @LQGMetric.MetricGeometry.curveLength U
      (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) 0 1 := by
  rw [curveLength_eq_curveLengthWith]
  exact @HigherDimLQGMetric.curveLengthWith_edist U (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) 0 1

theorem internalDistance_eq_internalWith {U : Window} (d : Distance U)
    (A : Set U) (x y : U) :
    internalDistance d A x y =
      HigherDimLQGMetric.internalWith (fun x y => d (x, y)) A x y := by
  apply le_antisymm
  · refine HigherDimLQGMetric.le_internalWith fun P hc h0 h1 hA => ?_
    let p : C(unitInterval, U) := ⟨fun t => P t, continuousOn_iff_continuous_domRestrict.mp hc⟩
    refine (iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le (fun t => hA t.2) le_rfl).trans_eq ?_
    rw [curveLength_eq_curveLengthWith]
    apply HigherDimLQGMetric.partitionSup_congr
    intro s t hs hst ht
    have hPs : extendCurve p s = P s := by
      change P (projIcc 0 1 zero_le_one s) = P s
      rw [projIcc_of_mem zero_le_one ⟨hs, hst.trans ht⟩]
    have hPt : extendCurve p t = P t := by
      change P (projIcc 0 1 zero_le_one t) = P t
      rw [projIcc_of_mem zero_le_one ⟨hs.trans hst, ht⟩]
    rw [hPs, hPt]
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
    rw [curveLength_eq_curveLengthWith]
    apply HigherDimLQGMetric.internalWith_le (continuous_extendCurve p).continuousOn
    · simpa [extendCurve] using h0
    · simpa [extendCurve] using h1
    · exact fun _ _ => hA _

theorem internalDistance_eq_library {U : Window} (d : Distance U)
    (hd : IsLocalLengthMetric d) (A : Set U) (x y : U) :
    internalDistance d A x y = @LQGMetric.MetricGeometry.internalEDist U
      (metricSpace d hd).toPseudoEMetricSpace A x y := by
  rw [internalDistance_eq_internalWith]
  exact @HigherDimLQGMetric.internalWith_edist U (metricSpace d hd).toPseudoEMetricSpace A x y

end CriticalFK.P02
