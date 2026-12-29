import CriticalFK.P112Parent
import CriticalFK.P112Access
import CriticalFK.P91Marking
import CriticalFK.S05Statements5

/-! P112: **`PinchAccessSpecification`** from the measurability clause of `U4_4_exploration`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P112
open CriticalFK.S05

theorem bessel_zero (δ : ℝ) : ∀ᵐ w ∂squaredBessel δ, w 0 = 0 := by
  unfold squaredBessel
  split_ifs with h
  · exact h.choose_spec.2.1.mono fun w hw => hw.1
  · simp

theorem measurable_full : Measurable fun g : Geometry => g.full := by
  have hm : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) :=
    comap_measurable _
  exact measurable_fst.comp hm

/-- Almost every branch is tame and starts at the origin; only the measurability of the
branch geometry is used (without it the image law is an arbitrary point mass). -/
theorem ae_branch {κ : ℝ} (hm : AEMeasurable (branchGeometry κ) (branchSampleLaw κ)) :
    ∀ᵐ g ∂branchLaw κ, P103.Tame g ∧ g.full 0 = 0 := by
  have hS : MeasurableSet {g : Geometry | P103.Tame g ∧ g.full 0 = 0} :=
    P103.measurableSet_tame.inter
      (((measurable_pi_apply 0).comp measurable_full) (measurableSet_singleton (0 : ℂ)))
  rw [branchLaw, ae_map_iff hm hS]
  have hP : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have : SFinite fairSigns := by unfold fairSigns; infer_instance
  have h0 : ∀ᵐ b ∂branchSampleLaw κ, b.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (bessel_zero _)
  filter_upwards [h0] with b hb
  show (Continuous (fullTrace κ b) ∧ ∀ t, 0 ≤ (fullTrace κ b t).im) ∧ fullTrace κ b 0 = 0
  unfold fullTrace
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨⟨h1, InteractingSLE.Theorem14.GW2aPiece.trace_mem_Hbar h2 (P103.driver_continuous h2)
      (P103.driver_zero κ hb)⟩, h2.1⟩
  · exact ⟨⟨continuous_const, fun _ => le_rfl⟩, rfl⟩

theorem ae_marks {γ : ℝ} (hγ : Subcritical γ) {z : Split} (hz : z ∈ positiveSplits) :
    ∀ᵐ d ∂J γ z, Marks d := by
  have hs : 0 < total z := add_pos hz.1 hz.2
  have hγ' : S04.Subcritical γ := ⟨(Real.sqrt_lt' hγ.1).2 hγ.2.1, hγ.2.2⟩
  have ht : z.1 / total z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have hS : MeasurableSet {d : MarkedD | Marks d} := by
    refine (P91.measurableSet_circle.preimage measurable_fst.snd).inter
      ((P91.measurableSet_circle.preimage measurable_snd).inter ?_)
    exact (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl
  show ∀ᵐ d ∂S04.prescribedTargetLaw γ (total z) (z.1 / total z), Marks d
  rw [S04.prescribedTargetLaw, ae_map_iff (P91.measurable_mark _).aemeasurable hS]
  filter_upwards [P91.sampled_good hs (P91.diskLaw_good hγ' hs)] with p hp
  refine ⟨hp.2, P91.label_mem _ hp.2 _, fun k => ?_⟩
  have h1 := P91.turn_label hs hp.1 hp.2 ⟨ht.1.le, ht.2⟩
  rw [← show p.2 = S04.boundaryLabel p.1.2.2 p.2 (z.1 / total z) from k] at h1
  have h2 : S04.turn p.2 p.2 = 0 := by
    simp [S04.turn, div_self (P91.circle_ne hp.2)]
  rw [h2, P91.cdf_zero] at h1
  exact ht.1.ne h1

/-- The pinch access from the measurability of the branch geometry alone. -/
theorem pinch_of_measurable
    (hm : ∀ γ, Subcritical γ → AEMeasurable (branchGeometry (kappa γ)) (branchSampleLaw (kappa γ))) :
    CriticalFK.S05.PinchAccessSpecification := by
  intro γ hγ z hz
  have hP : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have : SFinite fairSigns := by unfold fairSigns; infer_instance
  have : SFinite (squaredBessel (3 - 8 / kappa γ)) := by
    unfold squaredBessel
    split_ifs with h
    · have := h.choose_spec.1; infer_instance
    · infer_instance
  have : SFinite (branchLaw (kappa γ)) := by unfold branchLaw branchSampleLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_marks hγ hz),
    Measure.quasiMeasurePreserving_snd.ae (ae_branch (hm γ hγ))] with p h1 h2 n c hc
  exact pinch_run h1 h2.1 h2.2 hc

/-- **The pinch access specification.** Used: only the clause `AEMeasurable (branchGeometry ..)`. -/
theorem PinchAccessSpecification_of (h1 : CriticalFK.S05.U4_4_exploration) :
    CriticalFK.S05.PinchAccessSpecification :=
  pinch_of_measurable fun γ hγ => (h1.2.2 γ hγ).2.2.1

end CriticalFK.P112
