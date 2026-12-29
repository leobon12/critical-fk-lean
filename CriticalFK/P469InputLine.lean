import CriticalFK.P469Input
import CriticalFK.P469LineDil
import IGBlueprint.Lib.N21_1DiskKilled

/-! Dilation covariance in the marked-disk input law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

/-- The field in the two-mark chart is a zero-boundary half-plane GFF. -/
theorem chordField_law (c : ℝ) {x y : ℂ} (h : GoodMarks x y) :
    (gffLaw dWin (fun _ => c)).map (chordField c x y) = zeroLaw := by
  have hb : SupercriticalConformalCovariance.IsConformalBijection
      (P110.Mo x (P101.mid x y)) hWin dWin := by
    refine ⟨(P231.mo_conf h).diff, ?_⟩
    change BijOn _ (points hWin) (points dWin)
    rw [Lib.N21_1Pair.points_diskWin]
    exact P110.mo_bij h.1 (P101.mid_norm x y) (P101.mid_im h.1 h.2.1 h.2.2)
  have he : chordField c x y = pullAdd hWin (P110.Mo x (P101.mid x y)) (fun _ => -c) :=
    funext (P231.chord_eq c h)
  rw [he]
  simpa only [add_neg_cancel] using Lib.N9_5Fin.pull_law
    Lib.N21_1Pair.diskWin_admissible Lib.N7_1F.hWin_adm hb
    (m := fun _ => c) (g := fun _ => -c) continuousOn_const continuousOn_const

theorem disk_field_probability (c : ℝ) :
    IsProbabilityMeasure (gffLaw dWin (fun _ => c)) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw Lib.N21_1Pair.diskWin_admissible
    (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)

theorem measurable_chordField (p : P231.MarkSp) :
    Measurable (chordField p.1.1 p.1.2.1 p.1.2.2) := by
  change Measurable ((fun q : Fld dWin × P231.MarkSp =>
    chordField q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.1) ∘
    (fun J : Fld dWin => (J, p)))
  exact P231.measurable_chordFam.comp (measurable_id.prodMk measurable_const)

theorem chord_line_dil (p : P231.MarkSp) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ J ∂gffLaw dWin (fun _ => p.1.1),
      line (chg 0 hWin (mulChart a) (chordField p.1.1 p.1.2.1 p.1.2.2 J)) =
        (line (chordField p.1.1 p.1.2.1 p.1.2.2 J)).map (S16RB.mul ((a : ℂ)⁻¹)) := by
  have H := ae_line_dil ha
  have he : (gffLaw dWin (fun _ => p.1.1)).map (chordField p.1.1 p.1.2.1 p.1.2.2) =
      gffLaw hWin (fun _ => 0) := chordField_law p.1.1 p.2
  rw [← he] at H
  exact ae_of_ae_map (measurable_chordField p).aemeasurable H

/-- The scale is a measurable function of the quantum surface and its marks,
which are independent of the auxiliary GFF. -/
theorem input_line_dil {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    {r : HField → ℝ} (hr : Measurable r) (hp : ∀ h, 0 < r h) :
    ∀ᵐ w ∂S07.signedInputLaw z c,
      line (dilDuo (r (duoOf c w).1) (duoOf c w)).2 =
        (line (duoOf c w).2).map (S16RB.mul ((r (duoOf c w).1 : ℂ)⁻¹)) := by
  let : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) := disk_field_probability c
  let : IsProbabilityMeasure (S05.J 2 z) :=
    P101.J_prob P158.l44 (Or.inr rfl) (add_pos hz.1 hz.2) _
  have hm := (measurableSet_line_dil hr hp).preimage (measurable_borelDuo c)
  have hgood : ∀ᵐ w ∂S07.signedInputLaw z c,
      line (dilDuo (r (borelDuo c w).1) (borelDuo c w)).2 =
        (line (borelDuo c w).2).map (S16RB.mul ((r (borelDuo c w).1 : ℂ)⁻¹)) := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply ae_of_all
    intro d
    let p := safeMarks c d
    let h := chg 2 hWin (P231.mkMap p) (S05.unitField 2 d.1.1)
    change ∀ᵐ J ∂gffLaw dWin (fun _ => p.1.1),
      line (chg 0 hWin (mulChart (r h)) (chordField p.1.1 p.1.2.1 p.1.2.2 J)) =
        (line (chordField p.1.1 p.1.2.1 p.1.2.2 J)).map
          (S16RB.mul ((r h : ℂ)⁻¹))
    exact chord_line_dil p (hp h)
  filter_upwards [hgood, borelDuo_ae_eq hz c] with w hw he
  rwa [he] at hw

theorem ae_input_line_gauge (c : ℝ) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c,
        line (dilDuo (gaugeRadius (duoOf c w).1) (duoOf c w)).2 =
          (line (duoOf c w).2).map (S16RB.mul ((gaugeRadius (duoOf c w).1 : ℂ)⁻¹)) :=
  (ae_restrict_mem ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd))).mono fun _ hz =>
    input_line_dil hz c measurable_gaugeRadius gaugeRadius_pos

end CriticalFK.P469

#print axioms CriticalFK.P469.input_line_dil
