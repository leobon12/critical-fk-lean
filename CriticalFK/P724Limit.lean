import CriticalFK.P724Push
import CriticalFK.P724Field
import CriticalFK.P724Rot
import CriticalFK.P626Plan
import CriticalFK.P626Transfer
import CriticalFK.P606Within

/-! P724, part 8: near 0 the bad loops of the disk are rare (from the plane, by the limit of the loops). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 P626 MoT.Anc

abbrev QQ : Window := deletedPlane

theorem disk_mono {r s : ℝ} (h : r ≤ s) : S43.disk r ⊆ S43.disk s := image_mono (Metric.ball_subset_ball h)

theorem disk_p {r : ℝ} (hr : r ≤ 1) : S43.disk r ⊆ pt '' (points pWin ∪ {0}) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  by_cases h : z = 0
  · exact Or.inr h
  · exact Or.inl (P603.mem_p.2 ⟨norm_pos_iff.2 h, (mem_ball_zero_iff.1 hz).trans_le hr⟩)

theorem disk_q (r : ℝ) : S43.disk r ⊆ pt '' (points QQ ∪ {0}) := by
  rintro _ ⟨z, -, rfl⟩
  refine ⟨z, ?_, rfl⟩
  by_cases h : z = 0
  · exact Or.inr h
  · exact Or.inl (by rw [points_deleted]; exact h)

theorem p_le_q : pWin ≤ QQ := fun z hz => by
  show z ∈ points deletedPlane
  rw [points_deleted]
  exact norm_pos_iff.1 (P603.mem_p.1 hz).1

/-- The lateral field of the plane off 0. -/
def latQ : Measure (Fld QQ) := (gaussField ⊤ latC).map (restrictField QQ)
theorem meas_restQ : Measurable (restrictField QQ : PlaneField → Fld QQ) := Lib.N2_3R.measurable_restrictField le_top
instance : IsProbabilityMeasure latQ := by
  unfold latQ; exact (Measure.isProbabilityMeasure_map_iff meas_restQ.aemeasurable).2 inferInstance

theorem lat_plane {ρ : Measure LoopCollection} [SFinite ρ] {r : ℝ} (hr : r ≤ 1) :
    latP.prod ρ (Bad pWin (S43.disk r)) ≤ latQ.prod ρ (Bad QQ (S43.disk r)) := by
  have h1 : latP = latQ.map (restrictField pWin) := by
    unfold latP latQ
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField p_le_q) meas_restQ]
    congr 1
    funext Y
    exact (S03S2.rest_rest p_le_q le_top Y).symm
  rw [h1, outer_left (Lib.N2_3R.measurable_restrictField p_le_q).aemeasurable]
  refine measure_mono ?_
  rintro ⟨h, Γ⟩ ⟨i, i1, i2, i3, i4⟩
  exact ⟨i, i1, i2, i3, fun M => i4 (M.restrict p_le_q (trace_in (disk_p hr) i3 i2))⟩

/-- The null event for the lateral field of the plane. -/
theorem plane_null (h1 : PlaneAE InnerRegular) (h2 : PlaneAE PlaneOuterRegular) (h3 : PlaneAE PlaneLengthsEqual)
    (r : ℝ) : latQ.prod whole (Bad QQ (S43.disk r)) = 0 := by
  have h4 : referenceField.prod whole (Bad QQ (S43.disk r)) = 0 := by
    have : ∀ᵐ x ∂referenceField.prod whole, x ∉ Bad QQ (S43.disk r) := by
      filter_upwards [h1, h2, h3] with x a b c
      rintro ⟨i, i1, i2, i3, i4⟩
      have hp : pole ∉ (occurrenceLoop i).trace := P723.pole_of_sub i2
      exact i4 (match_of_plane i1 hp i3 (a i i1 hp i3) (b i i1 hp i3) (c i i1 hp i3))
    simpa [ae_iff] using this
  let rd : TwoSided × PlaneField → Fld QQ := fun p => restrictField QQ (beadOf 2 0 1 (p, 0))
  have mr : AEMeasurable rd (twoSided.prod (gaussField ⊤ latC)) :=
    measurable_reference_restriction.comp_aemeasurable (P11.fixedMaximum_measurable 2 0 (gaussField ⊤ latC))
  have e1 : referenceField = (twoSided.prod (gaussField ⊤ latC)).map rd := by
    unfold referenceField maxZeroC
    exact AEMeasurable.map_map_of_aemeasurable measurable_reference_restriction.aemeasurable
      (P11.fixedMaximum_measurable 2 0 (gaussField ⊤ latC))
  have e2 : latQ = (twoSided.prod (gaussField ⊤ latC)).map fun p => restrictField QQ p.2 := by
    have e : ((twoSided.prod (gaussField ⊤ latC)).map Prod.snd).map (restrictField QQ) =
        (twoSided.prod (gaussField ⊤ latC)).map fun p => restrictField QQ p.2 := Measure.map_map meas_restQ measurable_snd
    rw [← e, latQ, Measure.map_snd_prod, measure_univ, one_smul]
  have mQ : AEMeasurable (fun p : TwoSided × PlaneField => restrictField QQ p.2) (twoSided.prod (gaussField ⊤ latC)) :=
    (meas_restQ.comp measurable_snd).aemeasurable
  rw [e2, (bad_stable (disk_q r)).eq mQ mr ?_, ← e1, h4]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae MoT.S06O2.ae_goodTwo] with p hp
  refine ⟨_, ?_, MoT.S04C1.rest_rad le_top (MoT.S04C1.good_max zero_le_one 0 0 hp) p.2⟩
  rw [points_deleted]
  exact MoT.S03S2.rad_cont (MoT.S04C1.good_max zero_le_one 0 0 hp).1 _

/-- Change of scale. -/
theorem scale_bad (hN : S43.NestedDisk) {c : ℂ} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) (hcR : ‖c‖ * R = 1)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsNestedCLE4In (S43.disk R) ν) (r : ℝ) :
    latQ.prod nest (Bad QQ (S43.disk r)) ≤
      latQ.prod (ν : Measure LoopCollection) (Bad QQ (S43.disk (‖c⁻¹‖ * r))) := by
  have hci := inv_ne_zero hc
  have hL := disk_law_mul hN hc hR hcR hν
  obtain ⟨mY, eY⟩ := MoT.S03F3.symm_plane.1 c⁻¹ hci
  have hφ : Conf (fun z => c⁻¹ * z) QQ QQ := P723.conf_mul hci fun z hz => by
    rw [points_deleted] at hz ⊢; exact mul_ne_zero hci hz
  have hT : Conf (fun z => c⁻¹ * z) QQ ⊤ := P723.conf_mul hci fun _ _ => trivial
  have hTT : Conf (fun z => c⁻¹ * z) ⊤ ⊤ := P723.conf_mul hci fun _ _ => trivial
  have e1 : latQ = (gaussField ⊤ latC).map fun Y => restrictField QQ (S03F1.comp ⊤ (fun z => c⁻¹ * z) Y) := by
    unfold latQ
    conv_lhs => rw [← eY]
    exact AEMeasurable.map_map_of_aemeasurable meas_restQ.aemeasurable mY
  have e2 : (gaussField ⊤ latC).prod nest = ((gaussField ⊤ latC).prod (ν : Measure LoopCollection)).map
      (Prod.map id (mapCollection (P723.mulS c hc))) :=
    ((MeasurePreserving.id _).prod hL).map_eq.symm
  set f := (P723.mulS c hc).symm with hf
  have hfz (z : ℂ) : f (pt z) = pt (c⁻¹ * z) := by
    rw [hf, Homeomorph.symm_apply_eq, P723.mulS_pt, mul_inv_cancel_left₀ hc]
  have mYQ : AEMeasurable (fun Y => restrictField QQ (S03F1.comp ⊤ (fun z => c⁻¹ * z) Y)) (gaussField ⊤ latC) :=
    meas_restQ.comp_aemeasurable mY
  have mp := (MeasurePreserving.id (gaussField (⊤ : Window) latC)).prod hL
  conv_lhs => rw [e1]
  rw [outer_left mYQ, e2, outer_map mp.measurable.aemeasurable]
  conv_rhs => rw [latQ, outer_left meas_restQ.aemeasurable]
  refine measure_mono ?_
  rintro ⟨Y, Γ⟩ H
  have H1 : (restrictField QQ (S03F1.comp ⊤ (fun z => c⁻¹ * z) Y), mapCollection (P723.mulS c hc) Γ) ∈ Bad QQ (S43.disk r) := H
  have e3 : chg 2 QQ (fun z => c⁻¹ * z) (restrictField QQ Y) =
      restrictField QQ (S03F1.comp ⊤ (fun z => c⁻¹ * z) Y) + regular QQ (corr 2 fun z => c⁻¹ * z) := by
    rw [S03S2.chg_eq 2 hφ, S03S2.comp_rest hφ le_top]
    congr 1
    exact (Lib.N21_2.restrictField_pullAdd (le_top : QQ ≤ ⊤) hTT.diff hTT.inj hTT.maps continuousOn_const Y).symm
  refine bad_push hφ f ?_ (by rw [hfz, mul_zero]) (fun z _ => hfz z) (disk_q r) ?_ (Γ := Γ)
    (Δ := mapCollection (P723.mulS c hc) Γ) (into_symm f Γ) ?_
  · rw [hf, Homeomorph.symm_apply_eq]; exact P723.mulS_pole.symm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨c⁻¹ * z, mem_ball_zero_iff.2 ?_, (hfz z).symm⟩
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 hci)
  · rw [e3]
    exact (bad_stable (disk_q r) _ _ _ (hφ.corr_cont 2)).2 H1

theorem within_bad {W : Window} {A : Set Sph} {h : Fld W} {Γ : LoopCollection} :
    (h, within A Γ) ∈ Bad W A ↔ (h, Γ) ∈ Bad W A := by
  let e := P38.filterOccurrenceEquiv {L : Loop | L.trace ⊆ A} Γ
  have he (i) : occurrenceLoop (e i) = occurrenceLoop i.1 := P38.filterOccurrenceEquiv_loop {L : Loop | L.trace ⊆ A} Γ i
  constructor
  · rintro ⟨i, i1, i2, i3, i4⟩
    have hh : occurrenceLoop i = occurrenceLoop (e.symm i).1 :=
      (congrArg occurrenceLoop (e.apply_symm_apply i)).symm.trans (he (e.symm i))
    refine ⟨(e.symm i).1, ?_⟩
    rw [← hh]; exact ⟨i1, i2, i3, i4⟩
  · rintro ⟨i, i1, i2, i3, i4⟩
    refine ⟨e ⟨i, i2⟩, ?_⟩
    have hh : occurrenceLoop (Γ := within A Γ) (e ⟨i, i2⟩) = occurrenceLoop i := he ⟨i, i2⟩
    rw [hh]; exact ⟨i1, i2, i3, i4⟩

/-- The outer mass of the bad pairs with a loop of radius at most `r`. -/
def badM (r : ℝ) : ℝ≥0∞ := dirP.prod nest (Bad pWin (S43.disk (min r 1)))

theorem badM_mono : Monotone badM := fun _ _ h => measure_mono (Bad.mono (disk_mono (min_le_min_right 1 h)))

/-- **Near 0 bad loops are rare.** -/
theorem small_bad (hl : E1_loops) (hN : S43.NestedDisk) (h1 : PlaneAE InnerRegular) (h2 : PlaneAE PlaneOuterRegular)
    (h3 : PlaneAE PlaneLengthsEqual) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, badM δ ≤ ENNReal.ofReal ε := by
  obtain ⟨R₀, hR₀, hR⟩ := hl 1 ε one_pos hε
  set R := max R₀ 1 with hRd
  have R1 : 1 ≤ R := le_max_right _ _
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨ν, hν, -⟩ := hN.1 _ (P38.roundWindow_boundedDisk R0)
  have hν' : S43.IsNestedCLE4In (S43.disk R) ν := hν
  have ht := hR R (le_max_left _ _) ν hν'
  set A := S43.disk (Real.exp 1)
  have hw : Measurable (within A) := P606.within_measurable (P606.disk_isOpen _)
  have hc : ((R⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero R0.ne')
  have hcn : ‖((R⁻¹ : ℝ) : ℂ)‖ = R⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 R0.le)]
  refine ⟨R⁻¹, inv_pos.2 R0, ?_⟩
  have hi1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ R1
  unfold badM
  rw [min_eq_left hi1, ← lat_dir (bad_stable (disk_p hi1))]
  refine (lat_plane hi1).trans ((scale_bad hN hc R0 (by rw [hcn, inv_mul_cancel₀ R0.ne']) hν' _).trans ?_)
  rw [norm_inv, hcn, inv_inv, mul_inv_cancel₀ R0.ne']
  refine (measure_mono (Bad.mono (disk_mono (Real.one_le_exp zero_le_one)))).trans ?_
  have hz := plane_null h1 h2 h3 (Real.exp 1)
  have key (ρ : Measure LoopCollection) [IsProbabilityMeasure ρ] :
      latQ.prod (ρ.map (within A)) (Bad QQ A) = latQ.prod ρ (Bad QQ A) := by
    have e : latQ.prod (ρ.map (within A)) = (latQ.prod ρ).map (Prod.map id (within A)) := by
      conv_lhs => rw [← Measure.map_id (μ := latQ)]
      exact Measure.map_prod_map _ _ measurable_id hw
    rw [e, outer_map (measurable_id.prodMap hw).aemeasurable]
    congr 1
    ext ⟨h, Γ⟩
    exact within_bad
  rw [← key]
  refine null_bound_of_tests (μ := latQ.prod (whole.map (within A))) (fun F hF hb => ?_) ((key whole).trans hz)
  haveI : IsProbabilityMeasure ((ν : Measure LoopCollection).map (within A)) := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (whole.map (within A)) := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  rw [lintegral_prod_symm _ hF.aemeasurable, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_left' hw, lintegral_map hF.lintegral_prod_left' hw]
  refine (ht _ hF.lintegral_prod_left' fun Γ => ?_).1
  calc ∫⁻ h, F (h, Γ) ∂latQ ≤ ∫⁻ _, 1 ∂latQ := lintegral_mono fun h => hb (h, Γ)
    _ = 1 := by simp

end CriticalFK.P724
