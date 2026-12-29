import CriticalFK.P38PairwiseCoupling
import CriticalFK.P38WeakCoupling

/-! The exact local coupling with the whole-plane law follows directly from
the two-disk coupling. No measurable whole-plane field reader is needed for
this implication. The weak limit is the one already specified by S43. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem wholePlaneLocalCoupling_of_overlap (h : S43.U6_1a)
    (ho : OverlapRecognition) (hs : UniformAnnularSeparation) :
    S43.WholePlaneLocalCoupling := by
  intro ν hν r ε hr hε
  obtain ⟨R₀, hR₀, hcouple⟩ := large_disk_local_coupling h ho hs r ε hr hε
  obtain ⟨M, hM⟩ := exists_nat_ge R₀
  have ht := (s43_wholePlane_iff_exhaustion h ν).1 hν
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR νR hνR
  apply local_coupling_of_tendsto
    (μn := fun _ : ℕ => νR) (νn := fun n => s43ExhaustionLaw h (n + M))
    tendsto_const_nhds (ht.comp (tendsto_add_atTop_nat M))
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball) (ENNReal.ofReal ε)
  intro n
  have hS : R₀ ≤ ((n + M : ℕ) : ℝ) + 1 := hM.trans (by
    exact_mod_cast (by omega : M ≤ n + M + 1))
  exact hcouple R hR _ hS νR (s43ExhaustionLaw h (n + M)) hνR
    (s43ExhaustionLaw_spec h (n + M))

#print axioms wholePlaneLocalCoupling_of_overlap

end CriticalFK.P38
