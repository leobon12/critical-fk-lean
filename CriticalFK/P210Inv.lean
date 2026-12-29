import CriticalFK.P210Barrier
import CriticalFK.P210Meas
import CriticalFK.P210Limit
import IGBlueprint.Lib.N14_1FinTrcMea

/-! P210 (Lemma 6.5): the inversion at a real point, and the curves whose image stays in an open set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem trans_pt (a w : ℂ) : IGBlueprint.translate a (pt w) = pt (w + a) := rfl
theorem trans_pole (a : ℂ) : IGBlueprint.translate a pole = pole := rfl

theorem trans_cht (a : ℝ) : Cht (IGBlueprint.translate (a : ℂ)) where
  cont := (((Homeomorph.addRight (a : ℂ)).onePointCongr).continuous : Continuous (IGBlueprint.translate (a : ℂ))).continuousOn
  inj := fun p _ q _ e => by
    induction p using OnePoint.rec <;> induction q using OnePoint.rec
    · rfl
    · exact absurd e (OnePoint.infty_ne_coe _)
    · exact absurd e (OnePoint.coe_ne_infty _)
    · exact congrArg _ (add_right_cancel (OnePoint.coe_injective e))
  maps := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w + a, ?_, rfl⟩
    show 0 < (w + (a : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  hol := (differentiableOn_id.add (differentiableOn_const _)).congr fun _ _ => rfl

/-- The inversion at the real point `a`. -/
def invc (a : ℝ) : SphereMap := exchange ∘ IGBlueprint.translate ((-a : ℝ) : ℂ)

theorem invc_cht (a : ℝ) : Cht (invc a) := Cht.exch.comp (trans_cht (-a))

theorem exch_pt {w : ℂ} (hw : w ≠ 0) : exchange (pt w) = pt (-w⁻¹) := by
  rw [N17_2Raw.exchange_pt hw]; congr 1; push_cast; ring

theorem invc_pt {a : ℝ} {w : ℂ} (hw : w ≠ a) : invc a (pt w) = pt (-(w - a)⁻¹) := by
  show exchange (pt (w + ((-a : ℝ) : ℂ))) = _
  rw [show w + ((-a : ℝ) : ℂ) = w - a by push_cast; ring]
  exact exch_pt (sub_ne_zero.2 hw)

theorem invc_self (a : ℝ) : invc a (pt a) = pole := by
  show exchange (pt ((a : ℂ) + ((-a : ℝ) : ℂ))) = _
  rw [show (a : ℂ) + ((-a : ℝ) : ℂ) = 0 by push_cast; ring]; exact ex_zero'
where ex_zero' : exchange (pt 0) = pole := by
        have h1 := N17_2Ends.exchange_pole
        rw [← h1, N3_2.exchange_exchange]

theorem invc_pole (a : ℝ) : invc a pole = pt 0 := N17_2Ends.exchange_pole

/-- Close to `a` the inversion is far out. -/
theorem invc_far {a r : ℝ} {p : Sph} (hr : 0 < r) (hp : p ∈ pt '' ball (a : ℂ) r) : invc a p ∉ pt '' ball (0 : ℂ) r⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := hp
  by_cases h : w = a
  · rw [h, invc_self]; rintro ⟨v, -, e⟩; exact OnePoint.coe_ne_infty v e
  · rw [invc_pt h]
    rintro ⟨v, hv, e⟩
    rw [OnePoint.coe_injective e, mem_ball_zero_iff, norm_neg, norm_inv] at hv
    have h1 : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have h2 : r < ‖w - a‖ := (inv_lt_inv₀ h1 hr).1 hv
    rw [mem_ball_iff_norm] at hw; linarith

/-- Far from `a` it is close to zero. -/
theorem invc_near {a r : ℝ} {p : Sph} (hr : 0 < r) (hp : p ∉ pt '' ball (a : ℂ) r) : invc a p ∈ pt '' closedBall (0 : ℂ) r⁻¹ := by
  induction p using OnePoint.rec with
  | infty => exact ⟨0, mem_closedBall_self (by positivity), (invc_pole a).symm⟩
  | coe w =>
    have hw : ¬ ‖w - a‖ < r := fun h => hp ⟨w, mem_ball_iff_norm.2 h, rfl⟩
    push Not at hw
    have h : w ≠ a := by rintro rfl; simp at hw; linarith
    refine ⟨_, ?_, (invc_pt h).symm⟩
    rw [mem_closedBall_zero_iff, norm_neg, norm_inv]
    exact inv_anti₀ hr hw

/-- The inverse map. -/
def binv (a : ℝ) (w : ℂ) : ℂ := a - w⁻¹

theorem measurable_binv (a : ℝ) : Measurable (binv a) := measurable_const.sub measurable_inv

theorem invc_reg (a : ℝ) {S : Set ℂ} (hS : S ⊆ H) : localCoord (invc a) '' S = binv a ⁻¹' S := by
  have h0 : ∀ v ∈ H, v ≠ (a : ℂ) := by
    rintro _ hv rfl; exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa using (show 0 < ((a : ℝ) : ℂ).im from hv))
  have h1 : ∀ v ∈ H, localCoord (invc a) v = -(v - a)⁻¹ := fun v hv => by
    show value (invc a (pt v)) = _; rw [invc_pt (h0 v hv)]; rfl
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    show (a : ℂ) - (localCoord (invc a) v)⁻¹ ∈ S
    rw [h1 v (hS hv), inv_neg, inv_inv]
    rwa [show (a : ℂ) - -(v - a) = v by ring]
  · intro hw
    refine ⟨_, hw, ?_⟩
    rw [h1 _ (hS hw)]
    show -((a : ℂ) - w⁻¹ - a)⁻¹ = w
    rw [show (a : ℂ) - w⁻¹ - a = -w⁻¹ by ring, inv_neg, inv_inv, neg_neg]

theorem invc_null (a : ℝ) {S : Set ℂ} (hS : S ⊆ H) (h : volume S = 0) : volume (binv a ⁻¹' S) = 0 := by
  rw [← invc_reg a hS]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (((invc_cht a).hol.mono hS).restrictScalars ℝ) h

/-- The curves whose image under a chart code stays in an open set. -/
theorem stay_meas {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {q : BankMap × Curve | q.2.trace ⊆ closure half ∧ ∀ w : N42_1ChartRead.K, w.1 ∈ q.2.trace → q.1 w ∈ O} := by
  let b := TopologicalSpace.countableBasis Sph
  let I := {T : Set (Set Sph) | T.Finite ∧ T ⊆ b}
  have hI : I.Countable := Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis Sph)
  have e : {q : BankMap × Curve | q.2.trace ⊆ closure half ∧ ∀ w : N42_1ChartRead.K, w.1 ∈ q.2.trace → q.1 w ∈ O} =
      {q : BankMap × Curve | q.2.trace ⊆ closure half} ∩ ⋃ T ∈ I, {F : BankMap | MapsTo F (Subtype.val ⁻¹' closure (⋃₀ T)) O} ×ˢ {c : Curve | c.trace ⊆ ⋃₀ T} := by
    ext ⟨F, c⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_prod, exists_prop]
    refine and_congr_right fun hcl => ⟨fun h => ?_, ?_⟩
    · obtain ⟨G, hG, eG⟩ := isOpen_induced_iff.1 (hO.preimage F.continuous)
      have hcG : c.trace ⊆ G := fun w hw => by
        have h1 : (⟨w, hcl hw⟩ : N42_1ChartRead.K) ∈ Subtype.val ⁻¹' G := by rw [eG]; exact h ⟨w, hcl hw⟩ hw
        exact h1
      have hcomp : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
      have hB : ∀ w : c.trace, ∃ B ∈ b, w.1 ∈ B ∧ closure B ⊆ G := fun w => by
        obtain ⟨N, hN, hNc, hNG⟩ := exists_mem_nhds_isClosed_subset (hG.mem_nhds (hcG w.2))
        obtain ⟨B, hB, hwB, hBN⟩ := (TopologicalSpace.isBasis_countableBasis Sph).mem_nhds_iff.1 hN
        exact ⟨B, hB, hwB, (closure_minimal hBN hNc).trans hNG⟩
      choose B hBb hwB hBG using hB
      obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover B (fun w => TopologicalSpace.isOpen_of_mem_countableBasis (hBb w)) fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwB _⟩
      refine ⟨B '' (t : Set c.trace), ⟨t.finite_toSet.image _, by rintro _ ⟨w, -, rfl⟩; exact hBb w⟩, fun w hw => ?_, fun w hw => ?_⟩
      · have h1 : w.1 ∈ G := by
          have h2 : closure (⋃₀ (B '' (t : Set c.trace))) ⊆ G := by
            rw [(t.finite_toSet.image _).closure_sUnion]
            exact iUnion₂_subset (by rintro _ ⟨w, -, rfl⟩; exact hBG w)
          exact h2 hw
        have h2 : w ∈ (Subtype.val ⁻¹' G : Set N42_1ChartRead.K) := h1
        rw [eG] at h2; exact h2
      · obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (ht hw)
        exact ⟨B v, ⟨v, hv, rfl⟩, hwv⟩
    · rintro ⟨T, -, h1, h2⟩ w hw
      exact h1 (subset_closure (h2 hw))
  rw [e]
  have h2 : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N11_1Rep.meas_sub isClosed_closure
  refine (measurable_snd h2).inter (MeasurableSet.biUnion hI fun T hT => MeasurableSet.prod ?_ ?_)
  · exact (ContinuousMap.isOpen_setOfPred_mapsTo ((isClosed_closure.preimage continuous_subtype_val).isCompact) hO).measurableSet
  · exact N14_1FinTrc.measurableSet_in (isOpen_sUnion fun B hB => TopologicalSpace.isOpen_of_mem_countableBasis (hT.2 hB))

end CriticalFK.P210
