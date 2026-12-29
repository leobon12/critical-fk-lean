import CriticalFK.P231FieldGood
import CriticalFK.P110Bad
import CriticalFK.P158Law
import CriticalFK.P231Disk
import MoT.S03S1A
import MoT.S05M6
import CriticalFK.S44StatementsNest

/-! A measurable version of the pair of fields in a marked disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

abbrev DiskInput := S05.MarkedD × Fld dWin

def safeMarks (c : ℝ) (d : S05.MarkedD) : P231.MarkSp :=
  ⟨(c, P110.sel (d.1.2, d.2)), P110.sel_two _⟩

theorem measurable_safeMarks (c : ℝ) : Measurable (safeMarks c) :=
  (measurable_const.prodMk
    (P110.measurable_sel.comp (measurable_fst.snd.prodMk measurable_snd))).subtype_mk

def borelDuo (c : ℝ) (w : DiskInput) : Duo :=
  (chg 2 hWin (P231.mkMap (safeMarks c w.1)) (S05.unitField 2 w.1.1.1),
    chordField (safeMarks c w.1).1.1 (safeMarks c w.1).1.2.1
      (safeMarks c w.1).1.2.2 w.2)

theorem measurable_borelDuo (c : ℝ) : Measurable (borelDuo c) := by
  unfold borelDuo
  have hm : Measurable fun w : DiskInput => safeMarks c w.1 :=
    (measurable_safeMarks c).comp measurable_fst
  have hf : Measurable fun w : DiskInput => S05.unitField 2 w.1.1.1 :=
    (P104.measurable_unitField 2).comp measurable_fst.fst.fst
  have h1 : Measurable fun p : Fld dWin × P231.MarkSp =>
      chg 2 hWin (P231.mkMap p.2) p.1 :=
    S05M6.measurable_chg_family 2 P231.mkMap_conf (fun z _ => P231.measurable_mkMap z)
  apply Measurable.prodMk
  · change Measurable ((fun p : Fld dWin × P231.MarkSp =>
      chg 2 hWin (P231.mkMap p.2) p.1) ∘
      (fun w : DiskInput => (S05.unitField 2 w.1.1.1, safeMarks c w.1)))
    exact h1.comp (hf.prodMk hm)
  · change Measurable ((fun q : Fld dWin × P231.MarkSp =>
      chordField q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.1) ∘
      (fun w : DiskInput => (w.2, safeMarks c w.1)))
    exact P231.measurable_chordFam.comp (measurable_snd.prodMk hm)

theorem borelDuo_eq (c : ℝ) {w : DiskInput} (h : GoodMarks w.1.1.2 w.1.2) :
    borelDuo c w = duoOf c w := by
  have hs : (safeMarks c w.1).1 = (c, w.1.1.2, w.1.2) := by
    simp only [safeMarks, P110.sel_eq (p := (w.1.1.2, w.1.2)) h]
  apply Prod.ext
  · change chg 2 hWin (P231.mkMap (safeMarks c w.1)) _ = _
    apply S03S1.chg_congr
    intro z hz
    change P110.Mo (safeMarks c w.1).1.2.1 (P101.mid
      (safeMarks c w.1).1.2.1 (safeMarks c w.1).1.2.2) z = _
    rw [hs]
    exact (P231.chart_value h (le_of_lt (show 0 < z.im from hz))).symm
  · change chordField c _ _ _ = chordField c _ _ _
    rw [hs]

theorem ae_input_marks {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c, GoodMarks w.1.1.2 w.1.2 := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have ht : z.1 / S05.total z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have hm : MeasurableSet {d : S05.MarkedD | GoodMarks d.1.2 d.2} :=
    P110.measurableSet_two.preimage (measurable_fst.snd.prodMk measurable_snd)
  have hd : ∀ᵐ d ∂S05.J 2 z, GoodMarks d.1.2 d.2 := by
    change ∀ᵐ d ∂S04.prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z), _
    rw [S04.prescribedTargetLaw, ae_map_iff (P91.measurable_mark _).aemeasurable hm]
    filter_upwards [P91.sampled_good hs (P101.disk_good P158.l44 (Or.inr rfl) hs)] with p hp
    refine ⟨hp.2, P91.label_mem _ hp.2 _, fun k => ?_⟩
    have h1 := P91.turn_label hs hp.1 hp.2 ⟨ht.1.le, ht.2⟩
    rw [← show p.2 = S04.boundaryLabel p.1.2.2 p.2 (z.1 / S05.total z) from k] at h1
    have h2 : S04.turn p.2 p.2 = 0 := by
      simp [S04.turn, div_self (P91.circle_ne hp.2)]
    rw [h2, P91.cdf_zero] at h1
    exact ht.1.ne h1
  exact Measure.quasiMeasurePreserving_fst.ae hd

theorem borelDuo_ae_eq {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    borelDuo c =ᵐ[S07.signedInputLaw z c] duoOf c :=
  (ae_input_marks hz c).mono fun _ h => borelDuo_eq c h

theorem measurable_input_law (c : ℝ) : Measurable fun z => S07.signedInputLaw z c := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm := measurable_measure_prodMk_left (ν := gffLaw dWin (fun _ => c)) hB
  have he : (fun z => S07.signedInputLaw z c B) =
      fun z => ∫⁻ d, (gffLaw dWin (fun _ => c)) (Prod.mk d ⁻¹' B) ∂S05.J 2 z := by
    funext z
    exact Measure.prod_apply hB
  rw [he]
  exact (Measure.measurable_lintegral hm).comp (P101.measurable_J (Or.inr rfl))

end CriticalFK.P469

#print axioms CriticalFK.P469.measurable_borelDuo
#print axioms CriticalFK.P469.borelDuo_ae_eq
