import CriticalFK.P11CircleBase
import CriticalFK.P11CircleCover
import MoT.S15O3D

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P11

attribute [local irreducible] chg pullAdd regular restrictField

/-- The simultaneous chart property is local in the source field. -/
theorem circleRule_cover {γ : ℝ} {U : Window} {h : Fld U} {W : ℕ → Window}
    (hW : ∀ i, W i ≤ U) (hcov : points U ⊆ ⋃ i, points (W i))
    (harea : AreaRule γ U h) (hl : ∀ i, CircleRule γ (W i) (restrictField (W i) h)) :
    CircleRule γ U h := by
  intro u hu V F hF g hg
  let A : ℕ → Window := fun i => ⟨points V ∩ F ⁻¹' points (W i),
    hF.diff.continuousOn.isOpen_inter_preimage V.isOpen (W i).isOpen⟩
  have hAV : ∀ i, A i ≤ V := fun _ => inter_subset_left
  have hFA : ∀ i, Conf F (A i) (W i) := fun i =>
    ⟨hF.diff.mono (hAV i), hF.inj.mono (hAV i), fun _ hz => hz.2⟩
  have hc : points V ⊆ ⋃ i, points (A i) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hF.maps hz))
    exact mem_iUnion.2 ⟨i, hz, hi⟩
  have hlim := (harea u hu V F hF).1
  rw [← hg] at hlim
  apply circleWindow_cover hAV hc hlim
  intro i
  apply hl i u (hu.mono (hW i)) (A i) F (hFA i) g
  have he := congrArg (restrictField (A i)) hg
  rw [S03S2.rest_rest (hAV i) le_top, S03S2.rest_chg γ hF (hAV i)] at he
  rw [← S03S2.rest_reg (hW i) (S03S2.loc_cont hu), ← S03S2.rest_add (hW i),
    S03S2.chg_rest γ (hFA i) (hW i)]
  exact he

/-- Locally a GFF plus a random continuous function suffices; the event
still holds for every subsequent chart and continuous addition at once. -/
theorem circleRule_class {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window}
    {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, CircleRule γ U h := by
  obtain ⟨z, r, hz, hcov, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => ball_subset_closedBall.trans (hz i)
  have hl : ∀ i, ∀ᵐ h ∂μ, CircleRule γ (ballW (z i) (r i))
      (restrictField (ballW (z i) (r i)) h) := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable
      (dom_ball_circleRule hγ (hd i))
  filter_upwards [ae_all_iff.2 hl, GEN.area_rule hγ ⟨z, r, hz, hcov, hd⟩] with h hh ha
  exact circleRule_cover hW hcov ha hh

/-- The pinned normalized whole-plane field is the base event needed for
rooting the sphere. -/
theorem normalized_circleRule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂(gaussField ⊤ Pf.S17_N4.K).map Pf.S23_I1r.nrm, CircleRule γ ⊤ h := by
  have hloc : LocGFF ⊤ (gaussField ⊤ Pf.S17_N4.K) :=
    (Sk03.text_fields hγ).1 ⊤ S03F1.kerC S03F1.circ S03F1.Flat.plane Pf.S17_N4.isPin_circ
  apply S15O3.ae_map_law Pf.S23_I1r.measurable_nrm.aemeasurable
  filter_upwards [circleRule_class hγ hloc] with h hh
  exact circleRule_add hh continuousOn_const

end CriticalFK.P11
