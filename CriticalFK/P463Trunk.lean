import CriticalFK.P463Chord
import CriticalFK.P212Tame
import CriticalFK.P210Types
import CriticalFK.S10ChecksChart
import IGBlueprint.Lib.N72_7FinFplFix
import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N10_7Scale
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N4_6FieldCompose

/-! P463, the trunk half of `S44.Q13_chart`: the level line in the chart `S05.parentChart` is the line `S10.branch`, which is read in
the chart `S10.discChord`. The two charts of the same marks differ by the dilation with factor `1 / (2 Im m)`, `m` the middle of the arc;
the level line is covariant under each fixed dilation almost surely, and for random marks by Fubini. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical ComplexConjugate
namespace CriticalFK.P463
open S44 (GoodMarks chordField)
open P110 (Mo MoS)

/-! ## Fubini -/

theorem ae_fub {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) (ν : Measure X) [SFinite ν]
    {p : Ω × X → Prop} (hm : MeasurableSet {w | p w}) (h : ∀ ω, ∀ᵐ x ∂ν, p (ω, x)) : ∀ᵐ w ∂μ.prod ν, p w := by
  rw [ae_iff]
  have hm' : MeasurableSet {w | ¬ p w} := hm.compl
  rw [Measure.measure_prod_null hm']
  exact ae_of_all _ fun ω => ae_iff.1 (h ω)

theorem ae_fub_comp {Ω R X : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace X] (μ : Measure Ω) (ν : Measure X) [SFinite ν]
    {p : R × X → Prop} (hm : MeasurableSet {w | p w}) {v : Ω → R} (hv : Measurable v) (h : ∀ r, ∀ᵐ x ∂ν, p (r, x)) :
    ∀ᵐ q ∂μ.prod ν, p (v q.1, q.2) := by
  have h1 : Measurable fun q : Ω × X => (v q.1, q.2) := (hv.comp measurable_fst).prodMk measurable_snd
  exact ae_fub μ ν (p := fun q => p (v q.1, q.2)) (h1 hm) fun ω => h (v ω)

/-! ## Dilations -/

/-- The field `h` seen in the scaled half-plane (`P231.dil`). -/
def dil (ρ : ℝ) (h : HField) : HField := pullAdd hWin (fun z => (ρ : ℂ) * z) (fun _ => 0) h

theorem dil_conf {ρ : ℝ} (hρ : 0 < ρ) : MoT.Conf (fun z : ℂ => (ρ : ℂ) * z) hWin hWin := by
  refine ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn, fun z _ w _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h, fun z hz => ?_⟩
  show 0 < ((ρ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hρ hz

/-- **The trunk of the dilated field.** -/
theorem ae_line {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂gffLaw hWin (fun _ => 0), S44.line (dil ρ h) = (S44.line h).map (dilation ρ⁻¹) := by
  have h := (N72_7Fin.Fpl.graph_dil (k := 4) (by norm_num) (P210.Ty.word_legal .root).1 (inv_pos.2 hρ)).2
  change ∀ᵐ f ∂(Word.adjacent (-1) (-1)).field 4, graphPath 4 (N61_1.wdil _ (Word.adjacent (-1) (-1))) _ =
    (graphPath 4 (Word.adjacent (-1) (-1)) f).map _ at h
  rw [show ∀ a, N61_1.wdil a (Word.adjacent (-1) (-1)) = Word.adjacent (-1) (-1) from fun a => by simp [N61_1.wdil, Word.adjacent],
    P213.lineWord_field] at h
  refine h.mono fun f hf => ?_
  have e : dil ρ f = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hρ) f := (N5_3Fin.dilField_pull hρ (inv_pos.2 hρ) f).symm
  rw [e]; exact hf

theorem measurable_line : Measurable S44.line :=
  N7_4Fin.meas_graph (by norm_num : (0 : ℝ) < 4) P227.lineWord_legal.1

def dilMap (v : ℝ) (z : ℂ) : ℂ := ((Real.exp v : ℝ) : ℂ) * z
theorem dilMap_conf (v : ℝ) : MoT.Conf (dilMap v) hWin hWin := dil_conf (Real.exp_pos v)
theorem measurable_dilMap (z : ℂ) : Measurable fun v => dilMap v z :=
  (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z
theorem measurable_dilFam0 : Measurable fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1 :=
  N29_2.measurable_pullAdd_chartFamily dilMap (fun _ _ => 0) (fun v => (dilMap_conf v).diff) (fun v => (dilMap_conf v).inj)
    (fun v => (dilMap_conf v).maps) (fun z _ => measurable_dilMap z) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
theorem measurable_dilFam : Measurable fun p : ℝ × HField => dil (Real.exp p.1) p.2 := by
  have e : (fun p : ℝ × HField => dil (Real.exp p.1) p.2) =
      (fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1) ∘ Prod.swap := rfl
  rw [e]
  exact measurable_dilFam0.comp measurable_swap

/-- The line of `p.2` is covariant under the dilation with factor `exp p.1`. -/
def Cov (p : ℝ × HField) : Prop := S44.line (dil (Real.exp p.1) p.2) = (S44.line p.2).map (dilation (Real.exp p.1)⁻¹)

theorem measurable_covariant : MeasurableSet {p | Cov p} := by
  have h1 : Measurable fun p : ℝ × HField => S44.line p.2 := measurable_line.comp measurable_snd
  have h2 : Measurable fun p : ℝ × HField => (Real.exp p.1)⁻¹ := (Real.measurable_exp.comp measurable_fst).inv
  have h3 := N72_7Fin.Acs.dil_meas h1 h2 fun p => inv_pos.2 (Real.exp_pos p.1)
  have h4 : Measurable fun p : ℝ × HField => S44.line (dil (Real.exp p.1) p.2) := measurable_line.comp measurable_dilFam
  exact measurableSet_eq_fun h4 h3

/-- **For a random factor, independent of the field.** -/
theorem ae_line_random {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {v : Ω → ℝ} (hv : Measurable v) :
    ∀ᵐ q ∂μ.prod (gffLaw hWin (fun _ => 0)), Cov (v q.1, q.2) := by
  have := S44.zeroLaw_prob
  have h3 : ∀ r, ∀ᵐ h ∂gffLaw hWin (fun _ => 0), Cov (r, h) := fun r => by
    have h := ae_line (Real.exp_pos r)
    simpa only [Cov] using h
  exact ae_fub_comp μ _ measurable_covariant hv h3

/-! ## The two charts -/

/-- The factor between the two charts. -/
def fac (x y : ℂ) : ℝ := 1 / (2 * (P101.mid x y).im)

theorem fac_pos {x y : ℂ} (h : GoodMarks x y) : 0 < fac x y :=
  one_div_pos.2 (mul_pos two_pos (P101.mid_im h.1 h.2.1 h.2.2))

/-- `parentChart` on the closed half-plane, with the point at infinity. -/
theorem parent_eqOn {x y : ℂ} (h : GoodMarks x y) :
    EqOn (S05.parentChart (S07.geometricMarks x y)) (MoS x (P101.mid x y)) (closure half) := by
  have hc := P212.parentChart_spec (d := S07.geometricMarks x y) h.1 h.2.1 h.2.2
  have hs := P101.mid_sq h.1 h.2.1
  refine P110.chart_eq h.1 (P101.mid_norm x y) (P101.mid_im h.1 h.2.1 h.2.2) (by rw [hs]; exact hc) ?_
  have H : ∃ f : SphereMap, ChordChart f disc (pt x) (pt y) ∧ f (realPt 1) = pt (S04.circleFrom x (S04.turn x y / 2)) := by
    refine ⟨MoS x (P101.mid x y), by have := P110.moS_chart h.1 (P101.mid_norm x y) (P101.mid_im h.1 h.2.1 h.2.2); rwa [hs] at this, ?_⟩
    rw [realPt, P110.moS_pt, P101.circleFrom_mid]
    congr 1
    have : (1 : ℂ) + P101.mid x y ≠ 0 := P110.mo_den (P101.mid_im h.1 h.2.1 h.2.2) (by simp)
    rw [P110.Mo, Complex.ofReal_one]; field_simp; ring
  have hp : S05.parentChart (S07.geometricMarks x y) = H.choose := dite_eq_left H
  rw [hp, H.choose_spec.2, P101.circleFrom_mid]

theorem disc_mo {x y : ℂ} (h : GoodMarks x y) {z : ℂ} (hz : 0 ≤ z.im) :
    S10.discChord x y (pt z) = pt (Mo x (P101.mid x y) (fac x y * z)) := by
  set m := P101.mid x y
  have hm : 0 < m.im := P101.mid_im h.1 h.2.1 h.2.2
  have hs : x * m ^ 2 = y := P101.mid_sq h.1 h.2.1
  have hx : x * conj x = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖x‖ = 1 from h.1]; simp
  have hmm : m * conj m = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, P101.mid_norm]; simp
  have hsub : m - conj m = 2 * m.im * Complex.I := by
    apply Complex.ext <;> simp; ring
  have ht : S10.chordShift x y = 2 * m.im * m := by
    unfold S10.chordShift
    show Complex.I * (1 - y * conj x) = _
    rw [← hs]
    have e1 : 1 - x * m ^ 2 * conj x = -m * (m - conj m) := by linear_combination -m ^ 2 * hx - hmm
    rw [e1, hsub]
    linear_combination (-2 * m * (m.im : ℂ)) * Complex.I_sq
  have h2 : (2 * m.im : ℂ) ≠ 0 := by
    have : ((2 * m.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have h0 : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hf : (fac x y : ℂ) = 1 / (2 * m.im) := by unfold fac; push_cast; rfl
  have hd : (fac x y : ℂ) * z + m ≠ 0 := P110.mo_den hm (by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg (fac_pos h).le hz)
  have hd2 : z + S10.chordShift x y ≠ 0 := by
    rw [ht]; intro h0; apply hd; rw [hf, one_div]; linear_combination (2 * (m.im : ℂ))⁻¹ * h0 - m * inv_mul_cancel₀ h2
  rw [S10.Chord.discChord_pt hd2]
  congr 1
  rw [ht] at hd2 ⊢
  unfold P110.Mo
  rw [hf] at hd ⊢
  rw [← hs]
  have h3 : (1 / (2 * m.im) * z + m : ℂ) = (z + 2 * m.im * m) / (2 * m.im) := by field_simp
  rw [h3]
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = z + 2 * m.im * m := ⟨_, rfl⟩
  have hz' : z = T - 2 * m.im * m := by rw [hT]; ring
  rw [← hT] at hd2 ⊢
  rw [hz']
  field_simp
  ring

/-- The chart of `S10.branch` is the dilated chart of the parent. -/
theorem disc_eqOn {x y : ℂ} (h : GoodMarks x y) :
    EqOn (S10.discChord x y) (S05.parentChart (S07.geometricMarks x y) ∘ dilation (fac x y)) (closure half) := by
  intro p hp
  have hp' : dilation (fac x y) p ∈ closure half := N6_5.dilation_mapsTo_closure_half (fac_pos h) hp
  show _ = S05.parentChart _ (dilation (fac x y) p)
  rw [parent_eqOn h hp']
  induction p using OnePoint.rec with
  | infty =>
    show S10.discChord x y pole = MoS x _ pole
    rw [S10.Chord.discChord_pole, P110.moS_pole, P101.mid_sq h.1 h.2.1]
  | coe z => exact disc_mo h (N11_4Tfc.pt_cl.1 hp)

/-- **The path in the disk**, when the line is covariant. -/
theorem branch_of {x y : ℂ} (h : GoodMarks x y) (c : ℝ) (J : Fld dWin)
    (H : S44.line (dil (fac x y) (chordField (c * S10.heightGap) x y J)) =
      (S44.line (chordField (c * S10.heightGap) x y J)).map (dilation (fac x y)⁻¹))
    (ht : (S44.line (chordField (c * S10.heightGap) x y J)).trace ⊆ closure half) :
    (S44.line (chordField (c * S10.heightGap) x y J)).map (S05.parentChart (S07.geometricMarks x y)) =
      S10.branch dWin c (pt x) (pt y) J := by
  have hρ := fac_pos h
  set k := chordField (c * S10.heightGap) x y J
  have e1 : pullAdd hWin (localCoord (S10.discChord x y)) (fun _ => -(c * S10.heightGap)) J = dil (fac x y) k := by
    have m1 := mo_conf h
    have dl := dil_conf hρ
    rw [show k = _ from chord_eq _ h J, dil,
      N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const dl.diff dl.inj dl.maps continuousOn_const]
    simp only [add_zero]
    refine PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => ?_) _ _
    show value (S10.discChord x y (pt z)) = _
    rw [disc_mo h (le_of_lt (show 0 < z.im from hz))]; rfl
  have e2 : S10.branch dWin c (pt x) (pt y) J = (S44.line (dil (fac x y) k)).map (S10.discChord x y) := by
    unfold S10.branch S44.line
    simp only [S10.chordChart_disc h.1 h.2.1, e1]
  have h3 : ((S44.line k).map (dilation (fac x y)⁻¹)).trace ⊆ closure half := by
    rw [N7_1C.trace_map _ (N17_2Rev.continuous_dilation (inv_pos.2 hρ))]
    exact image_subset_iff.2 fun p hp => N6_5.dilation_mapsTo_closure_half (inv_pos.2 hρ) (ht hp)
  have hc : ContinuousOn (S05.parentChart (S07.geometricMarks x y) ∘ dilation (fac x y)) (closure half) :=
    (S10.Chord.continuous_discChord h.1 h.2.1 h.2.2).continuousOn.congr fun p hp => (disc_eqOn h hp).symm
  have := N10_7.map_dil107 (inv_pos.2 hρ) ht (f := S05.parentChart (S07.geometricMarks x y)) (by rwa [inv_inv])
  rw [e2, H, N8_2FoldRead.map_congr_trace h3 (disc_eqOn h), ← this, inv_inv]

end CriticalFK.P463
