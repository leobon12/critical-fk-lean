import CriticalFK.P612CircleCovariance
import CriticalFK.P613Labels
import CriticalFK.P613Split

/-! P612: the physical length sampling law is independent of the root. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S49 S04 ST3

theorem lengthProbability_rotation {h : PField} {a : ℂ} (ha : ‖a‖ = 1)
    (hp : 0 < perim 2 h) (hp' : 0 < perim 2 (chg 2 pWin (fun z => a * z) h))
    (H : CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (H' : CircleLength (circleLen 2 (chg 2 pWin (fun z => a * z) h))
      (perim 2 (chg 2 pWin (fun z => a * z) h)).toReal) :
    (lengthProbability (circleLen 2 (chg 2 pWin (fun z => a * z) h))).map
      (fun z => a * z) = lengthProbability (circleLen 2 h) := by
  have he := circle_rotation_push ha hp hp' H H'
  have hm := congrArg (fun μ : Measure ℂ => μ univ) he
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ] at hm
  simp only [preimage_univ] at hm
  simp only [lengthProbability]
  rw [Measure.map_smul _ (by fun_prop : Measurable (fun z : ℂ => a * z)).aemeasurable, he, hm]

theorem chart_length_aemeasurable {ν : Measure ℂ} {s : ℝ} (H : CircleLength ν s)
    {a : ℂ → ℂ} (ha : ContinuousOn a boundaryCircle) :
    AEMeasurable a (lengthProbability ν) :=
  P613.circle_aemeasurable (ae_iff.1 (P91.lengthProbability_circle H)) ha

theorem label_integral {h : PField} (hp : 0 < perim 2 h) (hf : perim 2 h < ⊤)
    (H : CircleLength (circleLen 2 h) (perim 2 h).toReal)
    {a : ℂ → ℂ} (ha : ContinuousOn a boundaryCircle)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in Ico (0 : ℝ) 1, F (a (label 2 h t)) =
      ∫⁻ z, F (a z) ∂lengthProbability (circleLen 2 h) := by
  have hs := ENNReal.toReal_pos hp.ne' hf.ne
  have h1 : (1 : ℂ) ∈ boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp
  have hm := P91.map_label hs H h1
  rw [← restrict_Ioo_eq_restrict_Ico, ← hm]
  exact (lintegral_map'
    (hm.symm ▸ hF.comp_aemeasurable (chart_length_aemeasurable H ha))
    (P91.label_cont hs H h1).measurable.aemeasurable).symm

theorem chart_rotation_integral {h : PField} {c : ℂ} (hc : ‖c‖ = 1)
    (hp : 0 < perim 2 h) (hp' : 0 < perim 2 (chg 2 pWin (fun z => c * z) h))
    (H : CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (H' : CircleLength (circleLen 2 (chg 2 pWin (fun z => c * z) h))
      (perim 2 (chg 2 pWin (fun z => c * z) h)).toReal)
    {a b : ℂ → ℂ} (ha : ContinuousOn a boundaryCircle)
    (he : EqOn b (fun z => a (c * z)) boundaryCircle)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (b z) ∂lengthProbability (circleLen 2 (chg 2 pWin (fun z => c * z) h)) =
      ∫⁻ z, F (a z) ∂lengthProbability (circleLen 2 h) := by
  have hm := lengthProbability_rotation hc hp hp' H H'
  calc
    _ = ∫⁻ z, F (a (c * z)) ∂lengthProbability
        (circleLen 2 (chg 2 pWin (fun z => c * z) h)) :=
      lintegral_congr_ae ((P91.lengthProbability_circle H').mono fun z hz => congrArg F (he hz))
    _ = _ := by
      rw [← hm]
      exact (lintegral_map'
        (hm.symm ▸ hF.comp_aemeasurable (chart_length_aemeasurable H ha))
        (by fun_prop : Measurable (fun z : ℂ => c * z)).aemeasurable).symm

theorem root_integral_eq {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {ρ : Sph} {r r' : Rec W}
    (H : LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core)
    (H' : LoopHole W ρ r'.1.1.1 r'.1.1.2 r'.1.2 r'.2.1 r'.rim r'.core)
    (he : r.1 = r'.1) {G : ((Fld W × LoopCollection) × Loop) × ℂ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ t in Ico (0 : ℝ) 1, G (r.1, r.chart (label 2 r.core.1 t)) =
    ∫⁻ t in Ico (0 : ℝ) 1, G (r'.1, r'.chart (label 2 r'.core.1 t)) := by
  have ha : RingChart 0 (inside r.1.2) (flat r.1.2.trace) r.2.1 r.chart :=
    Classical.epsilon_spec (H.inner.imp fun _ h => h.1)
  have hb : RingChart 0 (inside r.1.2) (flat r.1.2.trace) r'.2.1 r'.chart := by
    rw [he]
    exact Classical.epsilon_spec (H'.inner.imp fun _ h => h.1)
  have hp : pole ∉ r.1.2.trace := by
    intro hp
    obtain ⟨z, -, hz⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨c, hc, hab⟩ := inner_chart_rotation H.simple hp H.around ha hb
  have hIa : r.core.1 = chg 2 pWin r.chart r.1.1.1 := by
    obtain ⟨a, ha', hi, -⟩ := H.inner
    rw [hi]
    apply S03S2.chg_congr'
    rw [P615.points_ringWin]
    exact (inner_chart_unique H.simple hp H.around ha' ha).mono subset_union_left
  have hIb : r'.core.1 = chg 2 pWin r'.chart r.1.1.1 := by
    obtain ⟨b, hb', hi, -⟩ := H'.inner
    rw [← he] at hb' hi
    rw [hi]
    apply S03S2.chg_congr'
    rw [P615.points_ringWin]
    exact (inner_chart_unique H.simple hp H.around hb' hb).mono subset_union_left
  have hrot : r'.core.1 = chg 2 pWin (fun z => c * z) r.core.1 := by
    rw [hIb, hIa]
    exact inner_field_rotation (p' := r'.2.1) ha (P613.inner_in_window hW H.simple H.sub) hc hab
  have hpart : Measurable (fun z => G (r.1, z)) := hG.comp (measurable_const.prodMk measurable_id)
  rw [← he]
  rw [label_integral H.finite.1.1 H.finite.1.2.1 H.finite.2
      (ha.cont.mono subset_union_right) hpart,
    label_integral H'.finite.1.1 H'.finite.1.2.1 H'.finite.2
      (hb.cont.mono subset_union_right) hpart]
  exact (chart_rotation_integral hc H.finite.1.1 (hrot ▸ H'.finite.1.1) H.finite.2
    (hrot ▸ H'.finite.2) (ha.cont.mono subset_union_right)
    (hab.mono subset_union_right) hpart) |>.symm.trans (by rw [hrot])

end CriticalFK.P612
