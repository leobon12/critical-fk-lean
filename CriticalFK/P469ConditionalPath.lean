import CriticalFK.P469LinkedLaw
import CriticalFK.P469Disintegrate

/-! Conditional laws of the nested-length decoder at almost every split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

theorem signedInput_probability {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    IsProbabilityMeasure (S07.signedInputLaw z c) := by
  let : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) := disk_field_probability c
  let : IsProbabilityMeasure (S05.J 2 z) :=
    P101.J_prob P158.l44 (Or.inr rfl) (add_pos hz.1 hz.2) _
  change IsProbabilityMeasure ((S05.J 2 z).prod (gffLaw dWin (fun _ => c)))
  infer_instance

def inputKernel (c : ℝ) : Kernel (ℝ × ℝ) DiskInput :=
  ⟨fun z => if z ∈ F04.positiveQuadrant then S07.signedInputLaw z c else 0,
    (measurable_input_law c).ite measurableSet_quadrant measurable_const⟩

theorem inputKernel_eq (c : ℝ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    inputKernel c z = S07.signedInputLaw z c := ite_eq_left hz

theorem inputKernel_mass (c : ℝ) (z : ℝ × ℝ) : inputKernel c z univ ≤ 1 := by
  by_cases hz : z ∈ F04.positiveQuadrant
  · rw [inputKernel_eq c hz]
    have := signedInput_probability hz c
    exact measure_univ.le
  · change (if z ∈ F04.positiveQuadrant then S07.signedInputLaw z c else 0) univ ≤ 1
    simp only [ite_eq_right hz, Measure.coe_zero, Pi.zero_apply, zero_le]

instance (c : ℝ) : IsFiniteKernel (inputKernel c) :=
  ⟨⟨1, ENNReal.one_lt_top, inputKernel_mass c⟩⟩

def inputPathKernel (c : ℝ) (q : DiskInput → S07.CornerPath) (hq : Measurable q) :
    Kernel (ℝ × ℝ) S07.CornerPath :=
  ⟨fun z => (inputKernel c z).map q, (Measure.measurable_map q hq).comp (inputKernel c).measurable⟩

instance (c : ℝ) (q : DiskInput → S07.CornerPath) (hq : Measurable q) :
    IsFiniteKernel (inputPathKernel c q hq) := ⟨⟨1, ENNReal.one_lt_top, fun z => by
  change (inputKernel c z).map q univ ≤ 1
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
  exact inputKernel_mass c z⟩⟩

theorem input_path_law_of_tests (c : ℝ) {q : DiskInput → S07.CornerPath}
    (hq : Measurable q) {k : ℝ≥0∞} (hk : k < ⊤)
    (htests : ∀ F : (ℝ × ℝ) × S07.CornerPath → ℝ≥0∞, Measurable F →
      ∫⁻ z, ∫⁻ w, F (z, q w) ∂S07.signedInputLaw z c ∂splitMix =
        k * ∫⁻ z, ∫⁻ v, F (z, v) ∂S07.cornerLaw z ∂splitMix) :
    k = 1 ∧ ∀ᵐ z ∂splitBase, (S07.signedInputLaw z c).map q = S07.cornerLaw z := by
  have hpos : ∀ᵐ z ∂splitMix, z ∈ F04.positiveQuadrant :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quadrant)
  have hp : ∀ᵐ z ∂splitMix,
      inputPathKernel c q hq z univ = 1 ∧ cornerKernel z univ = 1 := by
    filter_upwards [hpos] with z hz
    have := signedInput_probability hz c
    have := (P149.L5_1_of.2 z hz).1.1
    change (inputKernel c z).map q univ = 1 ∧ S07.cornerLaw z univ = 1
    rw [inputKernel_eq c hz, Measure.map_apply hq MeasurableSet.univ, preimage_univ]
    exact ⟨measure_univ, measure_univ⟩
  have he := kernel_eq_of_proportional_tests splitMix (inputPathKernel c q hq) cornerKernel
    (P165.cornerLaw_mass P149.L5_1_of) hp hk (fun F hF => ?_)
  · refine ⟨he.1, ?_⟩
    filter_upwards [splitBase_ac_mix.ae_le he.2, ae_restrict_mem measurableSet_quadrant] with z hz hpos
    change (inputKernel c z).map q = S07.cornerLaw z at hz
    rwa [inputKernel_eq c hpos] at hz
  · refine (Eq.trans ?_ (htests F hF))
    apply lintegral_congr_ae
    filter_upwards [hpos] with z hz
    change (∫⁻ v, F (z, v) ∂(inputKernel c z).map q) = _
    rw [inputKernel_eq c hz]
    exact lintegral_map (show Measurable (fun v => F (z, v)) from
      hF.comp measurable_prodMk_left) hq

/-- A measurable decoder of the actual nested lengths has the corner law at
almost every split. This does not yet identify the exploration readout. -/
theorem exists_input_decoder (hL : Q14_link) (hB : Q14_beads)
    (hF : Q14_family) (h12 : S42.Q12_pair) (c : ℝ) :
    ∃ q : DiskInput → S07.CornerPath, Measurable q ∧
      ∀ᵐ z ∂splitBase,
        (S07.signedInputLaw z c).map q = S07.cornerLaw z ∧
        ∀ᵐ w ∂S07.signedInputLaw z c, FitsNests (duoNests (duoOf c w)) (q w) := by
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  obtain ⟨g, hgm, ⟨k, _, hk, hlaw⟩, hfits⟩ := exists_gauge_path hB hF h12 hG hg hGa
  let q : DiskInput → S07.CornerPath := fun w => g (gaugeDuo G (borelDuo c w))
  have hq : Measurable q := hgm.comp ((measurable_gaugeDuo hG).comp (measurable_borelDuo c))
  have hl := (input_path_law_of_tests c hq hk (fun F hFm =>
    linked_path_tests hL c hG hg hGa hi hgm hlaw hFm)).2
  have ht := link_ae_gauge hL c hG hg hi
    (P := fun x => FitsNests (duoNests x) (g x)) hfits
  have hn := input_nests_eq_gauge hL hB hF h12 c hG hg hGa hi
  refine ⟨q, hq, ?_⟩
  filter_upwards [hl, ht, hn, ae_restrict_mem measurableSet_quadrant] with z hzl hzf hzn hz
  refine ⟨hzl, ?_⟩
  filter_upwards [hzf, hzn, borelDuo_ae_eq hz c] with w hw hn he
  have heq : duoNests (duoOf c w) = duoNests (gaugeDuo G (duoOf c w)) :=
    funext fun s => hn (ofSide7 s)
  dsimp only [q]
  rw [he, heq]
  exact hw

end CriticalFK.P469

#print axioms CriticalFK.P469.input_path_law_of_tests
#print axioms CriticalFK.P469.exists_input_decoder
