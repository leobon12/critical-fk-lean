import CriticalFK.P922Plan
import CriticalFK.P342Handin
import CriticalFK.P46FixedComparison
import CriticalFK.P348Pair

/-! P1545: the arbitrary-height cylinder in a safe affine chart is locally dominated by the ordinary field with a
free height. The chart z ↦ (z - b)/a is a scaling (P53.reference_comp_ac) followed by the translation and the charge
(P342.move_null); the auxiliary field and the independent gauges are restored by Fubini. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1545
open P342 MoT.S03S2

/-- The real coordinate of the chart reader. -/
def affineRead (U : Window) (a b : ℂ) (s : ℝ) (h : S01.CylinderField) : Fld U :=
  MoT.S03F1.comp U (fun z => (z - b) / a) (shift h s) - regular U (fun z => 2 * Real.log ‖z - b‖)

theorem conf_div {U V : Window} {a : ℂ} (ha : a ≠ 0) (h : ∀ z ∈ points U, z / a ∈ points V) :
    MoT.Conf (fun z : ℂ => z / a) U V :=
  ⟨by fun_prop, fun _ _ _ _ he => (div_left_inj' ha).mp he, h⟩

/-- The scaling only: a pinned field, seen through z ↦ z / a. -/
theorem scale_null {W : Window} {a : ℂ} (ha : a ≠ 0) (hK : IsCompact (closure (points W))) (hne : (points W).Nonempty)
    (σ : Test W) (hσ : (∫ z, σ z) = 1) (hc : MoT.Conf (fun z : ℂ => z / a) W ⊤)
    (τ : Test (P46.chartImage hc)) (hτ : (∫ z, τ z) = 1) {B : Set (Fld W)} (hB : MeasurableSet B)
    (hs : ∀ k c, shift k c ∈ B ↔ k ∈ B) (h : ∀ᵐ k ∂S01.pinnedReference W σ, k ∈ B) :
    ∀ᵐ k ∂S01.pinnedReference (P46.chartImage hc) τ, MoT.S03F1.comp W (fun z => z / a) k ∈ B := by
  obtain ⟨s, hs0, hsW⟩ : ∃ s : ℝ, 0 < s ∧ closure (points W) ⊆ Metric.ball 0 s := by
    obtain ⟨s, h⟩ := hK.isBounded.subset_ball 0
    exact ⟨max s 1, lt_max_of_lt_right one_pos, h.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let D : Window := S01.diskWindow 0 s
  have hD : MoT.Conf (fun z : ℂ => z / a) D ⊤ := conf_div ha fun _ _ => trivial
  have hKi : IsCompact ((fun z : ℂ => z / a) '' closure (points W)) := hK.image (by fun_prop)
  have hcl : closure (points (P46.chartImage hc)) ⊆ (fun z : ℂ => z / a) '' closure (points W) :=
    closure_minimal (image_mono subset_closure) hKi.isClosed
  have hEb : Bornology.IsBounded (points (P46.chartImage hD)) :=
    ((isCompact_closedBall (0 : ℂ) s).image (f := fun z : ℂ => z / a) (by fun_prop)).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)
  have hE : Greenian (P46.chartImage hD) :=
    ⟨(show (points D).Nonempty from ⟨0, Metric.mem_ball_self hs0⟩).image _, LQGMetric.zbAdmissible_of_isBounded hEb⟩
  have hac := P53.reference_comp_ac (P46.confOnto_chartImage hD) (P53.disk_greenian 0 hs0) hE ⟨hK, hsW⟩
    ⟨hKi.of_isClosed_subset isClosed_closure hcl, hcl.trans (image_mono hsW)⟩ hne (P46.confOnto_chartImage hc) τ hτ σ hσ
  have hcV := (P46.confOnto_chartImage hc).conf
  have hm : Measurable fun k : Fld (P46.chartImage hc) => S01.pin σ (MoT.S03F1.comp W (fun z => z / a) k) :=
    (P40.measurable_pin σ).comp (MoT.S03F1.measurable_comp hcV)
  exact ((ae_map_iff (p := fun k => k ∈ B) hm.aemeasurable hB).1 (hac.ae_le h)).mono fun k hk => (hs _ _).1 hk

/-- One fixed safe gauge and one fixed extra height. -/
theorem fixed_gauge {U : Window} {a b : ℂ} (ha : a ≠ 0) (hK : IsCompact (closure (points U)))
    (hb : b ∉ closure (points U)) (hne : (points U).Nonempty) (ρ : Test U) (hρ : (∫ z, ρ z) = 1) (s : ℝ)
    {F : Set (Fld U)} (hF : MeasurableSet F) (h0 : S15.ordinaryHeightLaw U ρ F = 0) :
    ∀ᵐ h ∂S14.arbitraryCylinderLaw, affineRead U a b s h ∉ F := by
  have hKW : IsCompact (closure (points (seen U b))) := by
    rw [seen_closure]; exact (Homeomorph.addRight b).isCompact_preimage.2 hK
  have hneW : (points (seen U b)).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z - b, (seen_conf b).maps hz⟩
  have hc : MoT.Conf (fun z : ℂ => z / a) (seen U b) ⊤ := conf_div ha fun _ _ => trivial
  have hcV := (P46.confOnto_chartImage hc).conf
  have hKi : IsCompact ((fun z : ℂ => z / a) '' closure (points (seen U b))) := hKW.image (by fun_prop)
  have hcl : closure (points (P46.chartImage hc)) ⊆ (fun z : ℂ => z / a) '' closure (points (seen U b)) :=
    closure_minimal (image_mono subset_closure) hKi.isClosed
  have hW0 : ∀ z ∈ closure (points (seen U b)), z ≠ 0 := by
    rintro z hz rfl
    rw [seen_closure] at hz
    have h : (0 : ℂ) + b ∈ closure (points U) := hz
    rw [zero_add] at h; exact hb h
  have hV0 : closure (points (P46.chartImage hc)) ⊆ points deletedPlane := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hcl hw
    exact (P50.mem_deleted _).2 (div_ne_zero (hW0 z hz) ha)
  have hV : P46.chartImage hc ≤ deletedPlane := subset_closure.trans hV0
  have hσ := Lib.N25_2Pin.mass_unitTest hneW
  have hτ := Lib.N25_2Pin.mass_unitTest (V := P46.chartImage hc) (hneW.image _)
  let T : Fld (P46.chartImage hc) → Fld U := fun k => back U b (MoT.S03F1.comp (seen U b) (fun z => z / a) k)
  have mT : Measurable T := (measurable_back U b).comp (MoT.S03F1.measurable_comp hcV)
  have hTs : ∀ k c, T (shift k c) = shift (T k) c := fun k c => by
    change back U b (MoT.S03F1.comp _ _ (shift k c)) = _
    rw [P53.comp_shift hcV, back_shift]
  have h1 := (P35.ordinary_free ρ hF).1 h0
  have h2 := (move_null hK hb hne ρ hρ _ hσ (P35.measurableSet_freeNull hF) (freeNull_shift F)).2 h1
  have h3 := scale_null ha hKW hneW _ hσ hc _ hτ (B := back U b ⁻¹' P35.freeNull F)
    (measurable_back U b (P35.measurableSet_freeNull hF)) (fun k c => by
      change back U b (shift k c) ∈ P35.freeNull F ↔ _
      rw [back_shift, freeNull_shift]; rfl) h2
  have mA : MeasurableSet {k | shift (T k) s ∈ F} := (P02.measurable_shift.comp (mT.prodMk measurable_const)) hF
  have h4 : S15.ordinaryHeightLaw (P46.chartImage hc) (unitTest _) {k | shift (T k) s ∈ F} = 0 := by
    refine (P35.ordinary_free _ mA).2 (h3.mono fun k hk => ?_)
    have hk' : ∀ᵐ c : ℝ, shift (shift (T k) s) c ∉ F := (freeNull_shift F (T k) s).2 hk
    refine hk'.mono fun c h => ?_
    change ¬ shift (T (shift k c)) s ∈ F
    rw [hTs]
    have e : shift (shift (T k) c) s = shift (shift (T k) s) c := fext fun φ => by
      simp only [P50.shift_apply]; ring
    rw [e]; exact h
  obtain ⟨mR, -, hcls⟩ := P35.slab_class _ _ gaussian_class gaussian_class _ _
    (hKi.of_isClosed_subset isClosed_closure hcl) hV0 hτ
  have h5 := hcls.1 h4
  rw [measure_eq_zero_iff_ae_notMem] at h5
  refine ((ae_map_iff mR.aemeasurable mA.compl).1 h5).mono fun h hh => ?_
  have e0 : affineRead U a b s h = shift (T (restrictField (P46.chartImage hc) h)) s := by
    have hWc : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points (seen U b)) := by
      have h := log_cont (U := seen U b) (w := 0) fun h => hW0 0 (subset_closure h) rfl
      simpa only [sub_zero] using h
    have hcD : MoT.Conf (fun z : ℂ => z / a) (seen U b) deletedPlane := ⟨hcV.diff, hcV.inj, fun z hz => hV (hcV.maps hz)⟩
    rw [← hTs, ← P50.restrict_shift hV]
    change _ = back U b _
    rw [back, reg_neg (loc_cont hWc), ← sub_eq_add_neg, comp_sub (seen_conf b) _ hWc, comp_rest hcV hV,
      P348.comp_comp hcD (seen_conf b)]
    rfl
  rw [e0]; exact hh

/-- The whole-plane reference restricted to a patch, against the reference of the patch. -/
theorem ordinary_restrict {U : Window} (ρ : Test U) (ρ' : Test ⊤) :
    S15.ordinaryHeightLaw U ρ ≪ (S15.ordinaryHeightLaw ⊤ ρ').map (restrictField U) := by
  have mR : Measurable (restrictField (U := ⊤) U) := Lib.N2_3R.measurable_restrictField le_top
  refine Measure.AbsolutelyContinuous.mk fun F hF h => ?_
  rw [Measure.map_apply mR hF, P35.ordinary_free ρ' (mR hF)] at h
  have e : ∀ k : PlaneField, k ∈ P35.freeNull (restrictField U ⁻¹' F) ↔ restrictField U k ∈ P35.freeNull F := fun k =>
    eventually_congr (ae_of_all _ fun c => by
      change restrictField U (shift k c) ∉ F ↔ _
      rw [P50.restrict_shift le_top])
  rw [P35.ordinary_free ρ hF]
  have h1 := (ae_map_iff (P50.measurable_pin_restrict le_top ρ').aemeasurable (P35.measurableSet_freeNull (mR hF))).1 h
  refine (ae_map_iff (P50.measurable_pin_restrict le_top ρ).aemeasurable (P35.measurableSet_freeNull hF)).2 ?_
  refine h1.mono fun k hk => (P35.pin_absorb ρ F _).2 ?_
  have h2 := (e _).1 ((P35.pin_absorb ρ' _ _).1 hk)
  rwa [rest_rest le_top le_top] at h2

theorem localField_top (J : S10.AuxiliaryField) : S10.localField ⊤ J = J := by
  have hr := Lib.N21_2Fin.reduce_rep S10.commonPeriod_pos J
  have h2 : restrictField ⊤ J.rep = J.rep := fext fun φ => by
    rw [MoT.S03F1.restrict_eval le_rfl]
    congr 1
    exact DFunLike.ext _ _ fun z => Lib.N4_7.asTest_apply le_rfl φ z
  change reduceField S10.commonPeriod (restrictField ⊤ J.rep) = J
  rw [h2, hr]

end CriticalFK.P1545
