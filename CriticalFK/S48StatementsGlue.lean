import CriticalFK.S48StatementsSphere
import CriticalFK.P191SideCoupling
import CriticalFK.P191Uniformized

/-! S48, compiled end of the coupling step: `SidesAlong` gives the marked comparison of Proposition 5.18. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48
open S09

/-- **The marked comparison from the statements of this file.** -/
theorem fixedSize_of_sides (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.ST4.FiniteSetup) (h8 : SidesAlong) : CriticalFK.S09.FixedSizeMarkedComparison := by
  intro a b ha hab hend
  refine ⟨P191.windowMass_tendsto h1 h2 h3 h4 h5 ha hab, fun h0 r hr => ?_⟩
  obtain ⟨s, hs, Q, hQ, e1, e2, hg⟩ := h8 a b ha hab hend h0 r hr
  refine ⟨s, hs, Q, hQ, e1, e2, ?_⟩
  have hreg : ∀ᵐ y ∂normalizedFinite (sphereWindowLaw a b), P191.RegularLoop y ∧
      y.1.1.2.IsSimpleDisjoint ∧ ∃ j : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop j = y.2.1 := by
    have h : ∀ᵐ y ∂sphereWindowLaw a b, P191.RegularLoop y ∧
        y.1.1.2.IsSimpleDisjoint ∧ ∃ j : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop j = y.2.1 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [P191.regular_ae h3 h6, P192.marked_is_loop, P191.disjoint_loops_ae h6] with y h ⟨i, hi⟩ hd
      exact ⟨h i hi, hd, i, hi⟩
    exact Measure.ae_smul_measure h _
  have h9 := ae_of_ae_map measurable_snd.aemeasurable (e2 ▸ hreg)
  filter_upwards [h9, hg] with x ⟨hx, hd, hj⟩ hxg
  refine P191.comparison_of_near (P191.everySamplePlaced_of (P191.FinitePlacement_of h7)) hx fun ε hε => ?_
  obtain ⟨δ, hδ, h10⟩ := P191.near_of_sides hx hd hj hε
  exact (hxg δ hδ).mono fun n hn => h10 _ hn

end CriticalFK.S48
