import CriticalFK.P206SideDomains
import CriticalFK.P207Admissible
import IGBlueprint.Lib.N14_1FinTrcMea
import MoT.S05M2A

/-! Borel domains for the joint observation. These statements hold on all
records, including invalid records and arcs passing through infinity. -/

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P207
open S10

theorem pairDomain_points_all (r : PairRecord) (s : Side) :
    points (pairDomain (r.1, r.2.1) s) =
      points (sideWindow r.1 s) \ r.2.1.arc.finiteTrace :=
  ((sideWindow r.1 s).isOpen.sdiff
    (Lib.ChartChoice.isClosed_finiteTrace r.2.1.arc)).interior_eq

theorem measurableSet_compact_misses_arc {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {a : ArcData | Disjoint K a.arc.finiteTrace} := by
  have hm := P206.measurable_arcCode.fst
    (Lib.N14_1FinTrc.measurableSet_in
      (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl)
  convert hm using 1
  ext a
  change Disjoint K a.arc.finiteTrace ↔ a.arc.trace ⊆ (pt '' K)ᶜ
  constructor
  · intro h z hz ⟨w, hw, he⟩
    apply Set.disjoint_left.mp h hw
    change pt w ∈ a.arc.trace
    rwa [he]
  · intro h
    exact Set.disjoint_left.mpr fun z hz ha => h ha ⟨z, hz, rfl⟩

theorem measurableSet_compact_subset_pairDomain {K : Set ℂ}
    (hK : IsCompact K) (s : Side) :
    MeasurableSet {r : PairRecord | K ⊆ points (pairDomain (r.1, r.2.1) s)} := by
  have hs : MeasurableSet {r : PairRecord | K ⊆ points (sideWindow r.1 s)} :=
    measurable_fst (P206.measurableSet_side hK s)
  have ha : MeasurableSet {r : PairRecord | Disjoint K r.2.1.arc.finiteTrace} :=
    measurable_snd.fst (measurableSet_compact_misses_arc hK)
  convert hs.inter ha using 1
  ext r
  rw [mem_ofPred_eq, pairDomain_points_all]
  change K ⊆ points (sideWindow r.1 s) \ r.2.1.arc.finiteTrace ↔
    K ⊆ points (sideWindow r.1 s) ∧ Disjoint K r.2.1.arc.finiteTrace
  simp only [subset_sdiff, disjoint_iff_inter_eq_empty]

theorem measurable_pairDomain (s : Side) :
    Measurable (fun r : PairRecord => pairDomain (r.1, r.2.1) s) :=
  MoT.S05M2.window_iff.mpr fun _ _ _ =>
    measurableSet_compact_subset_pairDomain (isCompact_closedBall _ _) s

theorem measurable_green_pairDomain (s : Side) (φ ψ : ℂ → ℝ) :
    Measurable (fun r : PairRecord =>
      greenCov (points (pairDomain (r.1, r.2.1) s)) φ ψ) :=
  Lib.N21_2Fin.measurable_greenCov_open
    (fun r : PairRecord => (pairDomain (r.1, r.2.1) s).isOpen)
    (fun _ hK => measurableSet_compact_subset_pairDomain hK s) φ ψ

theorem pairDomain_admissible {r : PairRecord} {s : Side}
    (hr : ValidPair r s) : LQGMetric.ZBAdmissible (pairDomain (r.1, r.2.1) s) := by
  apply admissible_of_avoids_curve hr.2.2.1
  intro z hz
  exact ((pairDomain_points_all r s).subset hz).2

end CriticalFK.P207
