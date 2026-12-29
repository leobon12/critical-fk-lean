import CriticalFK.P191Couple
import CriticalFK.P191Near
import CriticalFK.P191MassLimit
import CriticalFK.P191Regular
import CriticalFK.P192Standard
import CriticalFK.P192Limit

/-! The marked comparison from couplings of ONE size at a time, good up to probability `ε`.
The two hypotheses `EverySamplePlaced` and `SizeCoupling` are not proved here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- Every finite sample (typical or not) has a placement of positive orientation, and its interfaces
are traced by simple tours: uniformization of the finite flag surface, page 3. -/
def EverySamplePlaced : Prop := ∀ x : FiniteSample, ∃ H η, Placed x H η

/-- **The step which the skeleton lacks, for one size at a time.** For large `n` the normalized window
laws have a coupling which is `ε`-close outside an event of probability `ε`. -/
def SizeCoupling : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨
      intrinsicLength y.1.1.1 y.2.1 = b} = 0 →
    sphereWindowLaw a b univ ≠ 0 → ∀ ε > 0, ∀ᶠ n in atTop,
      CoupledUpTo ε (normalizedFinite (finiteWindowLaw a b n))
        (normalizedFinite (sphereWindowLaw a b)) (Near ε)

theorem comparison_of_sizes (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : EverySamplePlaced) (h8 : SizeCoupling) : CriticalFK.S09.FixedSizeMarkedComparison := by
  intro a b ha hab hend
  refine ⟨windowMass_tendsto h1 h2 h3 h4 h5 ha hab, fun h0 r hr => ?_⟩
  obtain ⟨s, hs, Q, hQ, e1, e2, N, hN, hN0, hg⟩ := couple_sequence
    (p := Near) (fun ε δ x y h => Near.mono h) (h8 a b ha hab hend h0) hr
  refine ⟨s, hs, Q, hQ, e1, e2, ?_⟩
  -- the marked loop is an occurrence, and all occurrences are regular
  have hreg : ∀ᵐ y ∂normalizedFinite (sphereWindowLaw a b), RegularLoop y := by
    have h : ∀ᵐ y ∂sphereWindowLaw a b, RegularLoop y := by
      refine ae_restrict_of_ae ?_
      filter_upwards [regular_ae h3 h6, P192.marked_is_loop] with y h ⟨i, hi⟩
      exact h i hi
    exact Measure.ae_smul_measure h _
  have h9 : ∀ᵐ x ∂Q, RegularLoop x.2 := ae_of_ae_map measurable_snd.aemeasurable (e2 ▸ hreg)
  filter_upwards [h9, measure_eq_zero_iff_ae_notMem.1 hN0] with x hx hxN
  exact comparison_of_near h7 hx (hg x hxN)

#print axioms comparison_of_sizes
end CriticalFK.P191
