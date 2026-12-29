import CriticalFK.P207Gaussian
import IGBlueprint.Lib.N78_MyeAdm
import IGBlueprint.Lib.Hydro
import SupercriticalConformalCovariance.ZBConformal.Covariance

/-! Admissibility follows from the actual geometric data. The old domain
misses the observed nontrivial arc; the target is uniformized by the half-plane.
The observed arc may pass through infinity. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open InteractingSLE.GFF IGBlueprint.Lib.N25_2

namespace CriticalFK.P207
open S10

theorem admissible_of_avoids_curve {V : Window} {c : Curve}
    (hc : c.Nontrivial) (hV : ∀ z ∈ points V, pt z ∉ c.trace) :
    ZBAdmissible V := by
  classical
  by_cases hp : pole ∈ c.trace
  · obtain ⟨q, hq, hqp⟩ := hc.exists_ne pole
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hqp
    exact Lib.N78_Mye.zbAdmissible_of_connected
      (Lib.N78_Mye.isPreconnected_trace c) hq hp hV
  · exact Lib.N79_1Cut.zbAdmissible_of_curve hp hc.not_subsingleton hV

theorem oldDomain_admissible {r : PairRecord} {d : ProtectedChange}
    (hd : ValidChange r d) : ZBAdmissible (oldDomain r d) := by
  apply admissible_of_avoids_curve hd.1.2.2.1
  intro z hz
  exact (interior_subset hz).2

theorem chordChart_admissible {T : Window} {f : SphereMap} {a b : Sph}
    (hf : ChordChart f (onSphere T) a b) : ZBAdmissible T := by
  have hconf := Lib.Hydro.isConformalBijection_localCoord hf.1.1
  have hinv := InteractingSLE.isConformalBijection_invFunOn
    hWin.isOpen hconf
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (U := T) (V := hWin) hinv (zbAdmissible_of_subset_H subset_rfl)

theorem targetDomain_admissible {r : PairRecord} {d : ProtectedChange}
    (hd : ValidChange r d) : ZBAdmissible d.targetDomain :=
  chordChart_admissible hd.2.1

/-- The repaired geometry alone gives the needed centered Gaussian
equivalence, including shared slit boundaries and unbounded old domains. -/
theorem validChange_zero_equivalent {r : PairRecord} {d : ProtectedChange}
    (hd : ValidChange r d) :
    Equivalent
      ((gffLaw (oldDomain r d) (fun _ => 0)).map
        (restrictField (comparisonWindow r d)))
      ((gffLaw d.targetDomain (fun _ => 0)).map
        (restrictField (comparisonWindow r d))) :=
  buffered_zero_equivalent (bufferedChange_iff_validChange.mpr hd)
    (oldDomain_admissible hd) (targetDomain_admissible hd)

end CriticalFK.P207
