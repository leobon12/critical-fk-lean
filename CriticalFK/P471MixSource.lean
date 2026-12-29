import CriticalFK.P471AlmostLaw
import CriticalFK.P471Approach
import CriticalFK.S44Glue
import CriticalFK.P155Push

/-! A standard Borel source for arbitrary mixtures of critical cuts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

def markedKernel : Kernel (ℝ × ℝ) MarkedD :=
  ⟨J 2, P101.measurable_J (Or.inr rfl)⟩

instance : IsFiniteKernel markedKernel := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun z => ?_⟩⟩
  change S05.J 2 z univ ≤ 1
  unfold S05.J S04.prescribedTargetLaw
  rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ, preimage_univ]
  exact P101.K_le (Or.inr rfl) _

def markedMix (ρ : Measure (ℝ × ℝ)) : Measure MarkedD := ρ.bind (J 2)

theorem markedMix_probability {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    IsProbabilityMeasure (markedMix ρ) := by
  have := hρ.1
  constructor
  rw [markedMix, Measure.bind_apply MeasurableSet.univ
    (P101.measurable_J (Or.inr rfl)).aemeasurable]
  calc
    (∫⁻ z, J 2 z univ ∂ρ) = ∫⁻ _, (1 : ℝ≥0∞) ∂ρ :=
      lintegral_congr_ae (hρ.2.mono fun z hz => @measure_univ _ _ _ (J_probability hz))
    _ = 1 := by simp

theorem bind_prod_const {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : Kernel A B) [IsSFiniteKernel κ]
    (ν : Measure C) [SFinite ν] :
    (μ.bind κ).prod ν = μ.bind fun a => (κ a).prod ν := by
  let κ' := κ.prod (Kernel.const A ν)
  have he : ∀ a, κ' a = (κ a).prod ν := fun a => Kernel.prod_apply _ _ a
  ext W hW
  rw [Measure.prod_apply hW, Measure.lintegral_bind κ.measurable.aemeasurable
    (measurable_measure_prodMk_left hW).aemeasurable]
  simp_rw [← he]
  rw [Measure.bind_apply hW κ'.measurable.aemeasurable]
  exact lintegral_congr fun a => by rw [he]; exact (Measure.prod_apply hW).symm

theorem cutMix_prod (ρ : Measure (ℝ × ℝ)) :
    cutMix ρ = (markedMix ρ).prod critLaw := by
  have := critLaw_prob
  exact (bind_prod_const ρ markedKernel critLaw).symm

def mixedField (ρ : Measure (ℝ × ℝ)) : Measure (MarkedD × HField) :=
  (markedMix ρ).prod zeroLaw

def fieldSample (w : MarkedD × HField) : S07.CutSample := (w.1, crit w.2)

theorem measurable_fieldSample : Measurable fieldSample :=
  measurable_fst.prodMk (measurable_crit.comp measurable_snd)

theorem mixedField_probability {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    IsProbabilityMeasure (mixedField ρ) := by
  have := markedMix_probability hρ
  exact inferInstanceAs (IsProbabilityMeasure ((markedMix ρ).prod zeroLaw))

theorem mixedField_map {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    (mixedField ρ).map fieldSample = cutMix ρ := by
  have := markedMix_probability hρ
  rw [cutMix_prod]
  exact MoT.Sk13.prod_map_snd (μ := markedMix ρ) (ν := zeroLaw) measurable_crit

theorem measurableSet_marks : MeasurableSet {d : MarkedD | P112.Marks d} :=
  measurableSet_goodMarks.preimage (measurable_fst.snd.prodMk measurable_snd)

theorem J_marks {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ d ∂J 2 z, P112.Marks d := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hu : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  apply (ae_map_iff (P91.measurable_mark _).aemeasurable measurableSet_marks).2
  filter_upwards [P91.sampled_good hs (P149.critical_boundary_good hs)] with d hd
  exact label_goodMarks hs hd.1 hd.2 hu

theorem markedMix_marks {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ d ∂markedMix ρ, P112.Marks d := by
  rw [ae_iff]
  change (ρ.bind (J 2)) {d | P112.Marks d}ᶜ = 0
  rw [Measure.bind_apply measurableSet_marks.compl
    (P101.measurable_J (Or.inr rfl)).aemeasurable]
  exact (lintegral_congr_ae (hρ.2.mono fun z hz => ae_iff.1 (J_marks hz))).trans
    lintegral_zero

#print axioms mixedField_map
#print axioms markedMix_marks
end CriticalFK.P471
