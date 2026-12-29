import CriticalFK.P1079Interfaces
import CriticalFK.P1079Transport

/-! Assembly: exact records, product fibres, and finite wall exhaustion. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1079
open S10 P801 P1013

/-- Joint measurability only; there is no conditional-law assertion here.
Induct on generationLayer, generalizing P201.meas_fillL to moving windows
using the readouts of P202Measurable and jointly measurable twoValuedFamily.
Use P206.measurable_sideWindow, P202.measurable_layerMean, and
IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open for the integrals.
The exterior flag is measurable by testing the open side on rational balls. -/
def Gap1 : Prop := S43.U6_1a → ∀ (s : Side) (n : ℕ),
  jointPast s n ≤ (inferInstance : MeasurableSpace Joint) ∧
    ∀ φ : PlaneTest, Measurable (character s n φ)

/-- A test vanishing on one Jordan side is flat on its boundary. Approximate
it in the test-function topology by tests compactly supported in the other
side. Thus its value under any distribution is determined by that restriction.
Use MoT.S13K.tendsto_test (S13KC) for convergence in the ambient plane;
take a totalized limit of LQGMetric.measurable_distOn_apply evaluations.
This is deterministic and independent of the GFF identities. -/
def Gap2 : Prop := ∀ (W : S10.Wall), W.Valid → ∀ (s : Side) (φ : PlaneTest),
  Disjoint (tsupport φ) (points (sideWindow W s)) →
    ∃ R : Fld (sideWindow W s.opp) → ℝ, Measurable R ∧
      ∀ h : PlaneField, R (restrictField (sideWindow W s.opp) h) = h φ

/-- Pure fixed-wall product transport, with the opposite restriction already
retained explicitly. Push to the product of the two GFF laws. Extract a
product-measurable event from pairPast and apply FixedFresh to its sections,
then Fubini. Use P203.generationLayer and P201 measurability on fixed windows.
No exterior tests, moving-wall event, or Campbell exhaustion occurs here. -/
def Gap3 : Prop := S43.U6_1a → FixedFresh →
  ∀ (W : S10.Wall), W.Valid → pole ∉ W.loop.trace →
  ∀ (M : Measure PlaneField), IsProbabilityMeasure M →
    M.map (fun h => (restrictField (sideWindow W .left) h,
      restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right)) →
  ∀ (s : Side) (n : ℕ) (E : Set PlaneField),
    MeasurableSet[pairPast W s n] E → ∀ φ : PlaneTest,
      tsupport φ ⊆ points (sideWindow W s) →
      (∫ h in E, cis (h φ) ∂M) = ∫ h in E, character s n φ (W, h) ∂M


theorem ae_joint_valid {Q : Measure WallSample}
    [SigmaFinite ((wallCampbell Q).map Prod.snd)]
    {L : PalmSample → PlaneField} (hJ : JointSideLaws Q L) :
    ∀ᵐ x ∂wallCampbell Q, x.2.Valid ∧ pole ∉ x.2.loop.trace := by
  apply ae_of_wall_windows measurable_snd
  intro B hB hfin
  obtain ⟨K, hK, hj, hgood⟩ := hJ B hB hfin
  have hv : ∀ᵐ W ∂(wallWindow Q B).map Prod.snd,
      W.Valid ∧ pole ∉ W.loop.trace :=
    hgood.mono fun W hW => ⟨hW.1, hW.2.1⟩
  exact ae_of_ae_map measurable_snd.aemeasurable hv

/-- The original target follows from three independent, smaller obligations.
The finite-window and sigma-finite transports are proved, not gap premises. -/
theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1013.Gap5 := by
  intro hF _hDisk _hRemoval hFixed p Q hQ L hL _hLift hJoint s n E hE hfin φ hφ
  let M := wallCampbell Q
  letI : SigmaFinite (M.map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  obtain ⟨D, hD, hDE⟩ := exists_record_event hE
  let A := D ∩ supports s φ
  have hA : MeasurableSet[jointPast s n] A := hD.inter (supports_mem_past s n φ)
  have hAm : MeasurableSet A := (h1 hF s n).1 _ hA
  have hAE : readout L ⁻¹' A = E := by
    change (readout L ⁻¹' D) ∩ (readout L ⁻¹' supports s φ) = E
    rw [hDE]
    exact inter_eq_left.mpr fun x hx => hφ x hx
  have hEm : MeasurableSet E := hAE ▸ hAm.preimage (measurable_readout hL)
  let f : Joint → ℂ := fun y => cis (y.2 φ)
  let g : Joint → ℂ := fun y => cap (character s n φ y)
  have hfm : Measurable f := Lib.N27_1Fin.cis_cont.measurable.comp
    ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
  have hgm : Measurable g := measurable_cap.comp ((h1 hF s n).2 φ)
  have hf1 : ∀ y, ‖f y‖ ≤ 1 := fun y => (Lib.N27_1Fin.norm_cis_one _).le
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => norm_cap _
  have hbounded : (∫ x in E, f (readout L x) ∂M) =
      ∫ x in E, g (readout L x) ∂M := by
    letI : IsFiniteMeasure (M.restrict E) := ⟨by simpa using hfin⟩
    have hfi : IntegrableOn (fun x => f (readout L x)) E M :=
      Integrable.of_bound (hfm.comp (measurable_readout hL)).aestronglyMeasurable 1
        (ae_of_all _ fun x => hf1 _)
    have hgi : IntegrableOn (fun x => g (readout L x)) E M :=
      Integrable.of_bound (hgm.comp (measurable_readout hL)).aestronglyMeasurable 1
        (ae_of_all _ fun x => hg1 _)
    apply integral_eq_of_wall_windows measurable_snd hEm hfi hgi
    intro B hB hBfin
    obtain ⟨K, hK, hj, hgood⟩ := hJoint B hB hBfin
    letI := hK
    letI : IsFiniteMeasure (M.restrict (Prod.snd ⁻¹' B)) :=
      ⟨by simpa using hBfin⟩
    letI : IsFiniteMeasure (wallWindow Q B) :=
      inferInstanceAs (IsFiniteMeasure (M.restrict (Prod.snd ⁻¹' B)))
    have hlocal : ∀ᵐ W ∂(M.restrict (Prod.snd ⁻¹' B)).map Prod.snd,
        (∫ h in {h | (W, h) ∈ A}, f (W, h) ∂K W) =
          ∫ h in {h | (W, h) ∈ A}, g (W, h) ∂K W := by
      filter_upwards [hgood] with W hW
      by_cases hs : tsupport φ ⊆ points (sideWindow W s)
      · have hsec := (fieldPast_le h2 hW.1 s n) _ (section_mem_past hA W)
        have hh := h3 hF hFixed W hW.1 hW.2.1 (K W) inferInstance
          hW.2.2 s n {h | (W, h) ∈ A} hsec φ hs
        refine hh.trans ?_
        apply integral_congr_ae
        exact ae_of_all _ fun h => (cap_eq
          (character_norm_le hW.1 hW.2.1 s n φ hs h)).symm
      · have hz : {h | (W, h) ∈ A} = ∅ := by
          ext h
          simp only [mem_setOf_eq, A, mem_inter_iff, supports, mem_setOf_eq,
            hs, and_false, mem_empty_iff_false]
        simp only [hz, Measure.restrict_empty, integral_zero_measure]
    have ht := finite_transport measurable_snd hL K hj hAm hfm hgm hf1 hg1 hlocal
    change (∫ x in readout L ⁻¹' A, f (readout L x) ∂wallWindow Q B) =
      ∫ x in readout L ⁻¹' A, g (readout L x) ∂wallWindow Q B at ht
    rw [hAE] at ht
    exact ht
  refine hbounded.trans ?_
  apply setIntegral_congr_ae hEm
  filter_upwards [ae_joint_valid hJoint] with x hx hxE
  exact cap_eq (character_norm_le hx.1 hx.2 s n φ (hφ x hxE) (L x))

#print axioms Gap5_plan

end CriticalFK.P1079
