import CriticalFK.P191SidesNear
import CriticalFK.P191Placement

/-! **The marked comparison from a coupling which treats the two sides of the marked loop separately.**
This replaces `SizeCoupling`: no placement of the whole sphere has to be found, only one for each side,
with seams which agree. `SideCoupling` is NOT proved here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- **The missing step, side by side.** For large `n` the normalized window laws have a coupling for
which, outside of an event of probability `ε`, the two sides of the marked loop are `ε`-close. -/
def SideCoupling : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨
      intrinsicLength y.1.1.1 y.2.1 = b} = 0 →
    sphereWindowLaw a b univ ≠ 0 → ∀ ε > 0, ∀ᶠ n in atTop,
      CoupledUpTo ε (normalizedFinite (finiteWindowLaw a b n))
        (normalizedFinite (sphereWindowLaw a b)) (SidesNear ε)

theorem disjoint_loops_ae (h : CriticalFK.S02.CLE4SphereLaw) :
    ∀ᵐ m ∂sphereMarkedLaw, m.1.1.2.IsSimpleDisjoint :=
  marked_of_sampling (P := (ST2.Pcrit : Measure ST2.State)) (ν := (ST3.cle4Law : Measure ST3.LoopCollection))
    (q := fun y => y.1.2.IsSimpleDisjoint) (sampling_of_loops h.2.2.2.1)

theorem comparison_of_sideCoupling (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : P192.FinitePlacement) (h8 : SideCoupling) : CriticalFK.S09.FixedSizeMarkedComparison := by
  intro a b ha hab hend
  refine ⟨windowMass_tendsto h1 h2 h3 h4 h5 ha hab, fun h0 r hr => ?_⟩
  obtain ⟨s, hs, Q, hQ, e1, e2, N, hN, hN0, hg⟩ := couple_sequence
    (p := SidesNear) (fun ε δ x y h => SidesNear.mono h) (h8 a b ha hab hend h0) hr
  refine ⟨s, hs, Q, hQ, e1, e2, ?_⟩
  have hreg : ∀ᵐ y ∂normalizedFinite (sphereWindowLaw a b), RegularLoop y ∧
      y.1.1.2.IsSimpleDisjoint ∧ ∃ j : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop j = y.2.1 := by
    have h : ∀ᵐ y ∂sphereWindowLaw a b, RegularLoop y ∧
        y.1.1.2.IsSimpleDisjoint ∧ ∃ j : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop j = y.2.1 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [regular_ae h3 h6, P192.marked_is_loop, disjoint_loops_ae h6] with y h ⟨i, hi⟩ hd
      exact ⟨h i hi, hd, i, hi⟩
    exact Measure.ae_smul_measure h _
  have h9 := ae_of_ae_map measurable_snd.aemeasurable (e2 ▸ hreg)
  filter_upwards [h9, measure_eq_zero_iff_ae_notMem.1 hN0] with x ⟨hx, hd, hj⟩ hxN
  refine comparison_of_near (everySamplePlaced_of h7) hx fun ε hε => ?_
  obtain ⟨δ, hδ, h10⟩ := near_of_sides hx hd hj hε
  exact (hg x hxN δ hδ).mono fun n hn => h10 _ hn

#print axioms comparison_of_sideCoupling
end CriticalFK.P191
