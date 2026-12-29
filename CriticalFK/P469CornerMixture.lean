import CriticalFK.P469Pair
import CriticalFK.P459Law
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The corner mixture in the two split coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

def splitWeight (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ))

abbrev splitBase : Measure (ℝ × ℝ) := volume.restrict F04.positiveQuadrant

def splitMix : Measure (ℝ × ℝ) := splitBase.withDensity splitWeight

theorem measurable_splitWeight : Measurable splitWeight :=
  (measurable_fst.add measurable_snd).pow_const _ |>.ennreal_ofReal

theorem measurableSet_quadrant : MeasurableSet F04.positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem splitWeight_pos {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    0 < splitWeight z :=
  ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (add_pos hz.1 hz.2) _)

instance : SigmaFinite splitMix := by
  unfold splitMix splitWeight
  infer_instance

theorem splitBase_ac_mix : splitBase ≪ splitMix :=
  withDensity_absolutelyContinuous' measurable_splitWeight.aemeasurable
    ((ae_restrict_mem measurableSet_quadrant).mono fun _ hz => (splitWeight_pos hz).ne')

instance : NeZero splitMix := ⟨by
  intro h
  have hp : 0 < (volume : Measure (ℝ × ℝ)) F04.positiveQuadrant :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).measure_pos volume
        ⟨(1, 1), by constructor <;> norm_num⟩
  have hz := splitBase_ac_mix (s := univ) (by rw [h]; rfl)
  exact hp.ne' (by simpa only [Measure.restrict_apply_univ] using hz)⟩

def cornerKernel : Kernel (ℝ × ℝ) CornerPath :=
  ⟨cornerLaw, P165.measurable_cornerLaw P149.L5_1_of⟩

instance : IsFiniteKernel cornerKernel :=
  ⟨⟨1, ENNReal.one_lt_top, P165.cornerLaw_mass P149.L5_1_of⟩⟩

def sidePair (z : Side → ℝ) : ℝ × ℝ := (z .left, z .right)

theorem measurable_sidePair : Measurable sidePair :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem sidePair_both (z : ℝ × ℝ) : sidePair (P459.both z) = z := rfl

theorem measurable_sideMarkedCorner : Measurable
    (fun z : Side → ℝ => (cornerLaw (sidePair z)).map (Prod.mk z)) := by
  let κ := cornerKernel.comap sidePair measurable_sidePair
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he : (fun z : Side → ℝ => ((cornerLaw (sidePair z)).map (Prod.mk z)) s) =
      fun z => κ z (Prod.mk z ⁻¹' s) :=
    funext fun z => Measure.map_apply measurable_prodMk_left hs
  rw [he]
  exact Kernel.measurable_kernel_prodMk_left hs

theorem cornerMix_lintegral {F : (ℝ × ℝ) × CornerPath → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F (sidePair q.1, q.2) ∂S42.cornerMix =
      ∫⁻ z, ∫⁻ v, F (z, v) ∂cornerLaw z ∂splitMix := by
  have hF' : Measurable fun q : (Side → ℝ) × CornerPath => F (sidePair q.1, q.2) :=
    hF.comp ((measurable_sidePair.comp measurable_fst).prodMk measurable_snd)
  have hin : Measurable fun z : ℝ × ℝ => ∫⁻ v, F (z, v) ∂cornerLaw z :=
    hF.lintegral_kernel_prod_right' (κ := cornerKernel)
  have hinside : Measurable fun z : Side → ℝ =>
      ∫⁻ v, F (sidePair z, v) ∂cornerLaw (sidePair z) := hin.comp measurable_sidePair
  have hw : Measurable fun z : Side → ℝ => splitWeight (sidePair z) :=
    measurable_splitWeight.comp measurable_sidePair
  change (∫⁻ q, F (sidePair q.1, q.2) ∂
    (((volume : Measure (Side → ℝ)).restrict (univ.pi fun _ => Ioi (0 : ℝ))).withDensity
      fun z => splitWeight (sidePair z)).bind
        (fun z => (cornerLaw (sidePair z)).map (Prod.mk z))) = _
  rw [Measure.lintegral_bind measurable_sideMarkedCorner.aemeasurable hF'.aemeasurable]
  simp_rw [lintegral_map hF' measurable_prodMk_left]
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hinside,
    P459.lintegral_side (hw.mul hinside)]
  rw [splitMix, lintegral_withDensity_eq_lintegral_mul _ measurable_splitWeight hin]
  change (∫⁻ z, splitWeight z * ∫⁻ v, F (z, v) ∂cornerLaw z ∂P459.half.prod P459.half) = _
  rw [← P459.quadrant_eq]
  rfl

end CriticalFK.P469

#print axioms CriticalFK.P469.cornerMix_lintegral
