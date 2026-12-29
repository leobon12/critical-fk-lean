import CriticalFK.P754Side
import CriticalFK.P471FixedGeometry
import CriticalFK.P466Ae
import CriticalFK.P460LoopsMain
import CriticalFK.P460Meet
import CriticalFK.P201Loops

/-! P754, part 5: at a prescribed label almost every sample is a true exploration of a field with good loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S05 S44 P471

theorem ae_tour_lps (hcrit : CritMap_exists) : ∀ᵐ h ∂zeroLaw, IsTour h (crit h) ∧ P470.Lps h :=
  (crit_spec hcrit).2.2.and
    (P470.ae_lps (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new))

theorem fixed_real (hcrit : CritMap_exists) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), Real (labelSample c u w).1 (labelSample c u w).2 := by
  have := K_probability hs
  have hY : Measurable fun x : S05.D => S04.boundaryLabel x.1.2.2 x.2 u :=
    measurable_snd.comp (P91.measurable_mark u)
  have hg : ∀ᵐ x ∂K 2 s, GoodMarks x.2 (S04.boundaryLabel x.1.2.2 x.2 u) := by
    filter_upwards [K_parent_boundary hs] with x hx
    exact label_goodMarks hs hx.2.2.1 hx.2.2.2 hu
  filter_upwards [fixed_marks hs hu c,
    P466.ae_field' (ν := K 2 s) (X := fun x : S05.D => x.2) (htransport.2.1 c) measurable_snd hY hg
      (ae_tour_lps hcrit)] with w hd hw
  refine ⟨hd, _, ?_, hw.2⟩
  have e : (labelSample c u w).2 = crit (chordField c w.1.2 (S04.boundaryLabel w.1.1.2.2 w.1.2 u) w.2) :=
    geometry_eq c _ _ w.2 hd
  rw [e]; exact hw.1

#print axioms fixed_real
end CriticalFK.P754
