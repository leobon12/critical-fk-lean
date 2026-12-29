import CriticalFK.S44StatementsField
import CriticalFK.S44Bridge
import CriticalFK.P227RawBranch
import CriticalFK.P227Transfer
import CriticalFK.P430Int
import CriticalFK.P112Pinch
import CriticalFK.P213Field
import CriticalFK.P101Chart
import CriticalFK.P101DiskLaw
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.PullAddCongr

/-! P463, the field of `crit` in the disk: joint measurability in constant, marks and field; its law; the marks of the critical disk are
different points of the circle. Clauses 2 and 3 of `S44.Q13_transport`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open IGBlueprint.Lib
open S44 (GoodMarks chordField)
open P110 (Mo)

theorem chart_value {x y : ℂ} (hd : GoodMarks x y) {z : ℂ} (hz : 0 ≤ z.im) :
    localCoord (S05.parentChart (S07.geometricMarks x y)) z = Mo x (P101.mid x y) z := by
  have h := P101.unitChart_eq (d := S07.geometricMarks x y) hd.1 hd.2.1 hd.2.2 hz
  unfold S05.unitParentChart at h
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h

theorem mo_conf {x y : ℂ} (hd : GoodMarks x y) : MoT.Conf (Mo x (P101.mid x y)) hWin dWin :=
  P101.conf_mo hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem chord_eq (c : ℝ) {x y : ℂ} (hd : GoodMarks x y) (J : Fld dWin) :
    chordField c x y J = pullAdd hWin (Mo x (P101.mid x y)) (fun _ => -c) J :=
  IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => chart_value hd (le_of_lt (show 0 < z.im from hz))) _ _

theorem measurableSet_good : MeasurableSet {q : ℂ × ℂ | GoodMarks q.1 q.2} :=
  (P91.measurableSet_circle.preimage measurable_fst).inter ((P91.measurableSet_circle.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem good_std : GoodMarks (1 : ℂ) (-1) := by
  refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
  have := congrArg Complex.re h
  norm_num at this

/-- The marks, or fixed ones where the marks are not good. -/
def mk (q : ℂ × ℂ) : ℂ × ℂ := if GoodMarks q.1 q.2 then q else (1, -1)

theorem mk_good (q : ℂ × ℂ) : GoodMarks (mk q).1 (mk q).2 := by
  unfold mk; split_ifs with h
  · exact h
  · exact good_std

theorem measurable_mk : Measurable mk := Measurable.ite measurableSet_good measurable_id measurable_const

theorem measurable_chartMk (z : ℂ) : Measurable fun q : ℝ × ℂ × ℂ => Mo (mk q.2).1 (P101.mid (mk q.2).1 (mk q.2).2) z := by
  have h1 : Measurable fun q : ℝ × ℂ × ℂ => mk q.2 := measurable_mk.comp measurable_snd
  have h2 : Measurable fun q : ℝ × ℂ × ℂ => P101.mid (mk q.2).1 (mk q.2).2 := P101.measurable_mid.comp h1
  have h3 : Measurable fun q : ℝ × ℂ × ℂ => (mk q.2).1 := h1.fst
  unfold Mo
  fun_prop

/-- **The field is jointly measurable** in constant, marks and field. -/
theorem measurable_chordMk : Measurable fun p : ℝ × ℂ × ℂ × Fld dWin =>
    chordField p.1 (mk (p.2.1, p.2.2.1)).1 (mk (p.2.1, p.2.2.1)).2 p.2.2.2 := by
  have h := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (Ω := ℝ × ℂ × ℂ) (U := dWin) (V := hWin)
    (fun q => Mo (mk q.2).1 (P101.mid (mk q.2).1 (mk q.2).2)) (fun q _ => -q.1)
    (fun q => (mo_conf (mk_good _)).diff) (fun q => (mo_conf (mk_good _)).inj) (fun q => (mo_conf (mk_good _)).maps)
    (fun z _ => measurable_chartMk z)
    (fun q => continuousOn_const) (fun z _ => measurable_fst.neg)
  have h2 : Measurable fun p : ℝ × ℂ × ℂ × Fld dWin => (p.2.2.2, ((p.1, p.2.1, p.2.2.1) : ℝ × ℂ × ℂ)) := by fun_prop
  convert h.comp h2 using 1
  funext p
  exact chord_eq _ (mk_good _) _

theorem chord_mk {q : ℂ × ℂ} (h : GoodMarks q.1 q.2) (c : ℝ) (J : Fld dWin) :
    chordField c (mk q).1 (mk q).2 J = chordField c q.1 q.2 J := by rw [mk, ite_eq_left h]

theorem measurable_chord (c : ℝ) {x y : ℂ} (h : GoodMarks x y) : Measurable (chordField c x y) := by
  have e : chordField c x y = fun J => chordField c (mk (x, y)).1 (mk (x, y)).2 J := funext fun J => (chord_mk (q := (x, y)) h c J).symm
  rw [e]
  exact measurable_chordMk.comp (f := fun J : Fld dWin => ((c, x, y, J) : ℝ × ℂ × ℂ × Fld dWin)) (by fun_prop)

/-- **Its law.** -/
theorem map_chord (c : ℝ) {x y : ℂ} (h : GoodMarks x y) :
    (S44.levelLaw c).map (chordField c x y) = gffLaw hWin (fun _ => 0) := by
  have hf := mo_conf h
  have e0 : S44.levelLaw c = (gffLaw dWin (fun _ => 0)).map (fun k => shift k c) := by
    rw [N29_8Prop.gffLaw_shift P227.disc_greenian continuousOn_const]; simp [S44.levelLaw]
  have e1 : chordField c x y ∘ (fun k => shift k c) = pullAdd hWin (Mo x (P101.mid x y)) (fun _ => 0) := by
    funext k
    show chordField c x y (shift k c) = _
    rw [chord_eq c h, shift, N27_1.TotalField.pullAdd_add_regular hf.diff hf.inj hf.maps continuousOn_const continuousOn_const
      (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet) k]
    simp
  have hs : Measurable fun k : Fld dWin => shift k c := N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  rw [e0, Measure.map_map (measurable_chord c h) hs, e1]
  refine P213.map_pullAdd_zero ⟨hf.diff, hf.maps, hf.inj, ?_⟩ P227.disc_admissible
  have := (P110.mo_bij h.1 (P101.mid_norm x y) (P101.mid_im h.1 h.2.1 h.2.2)).surjOn
  rwa [N21_1Pair.points_diskWin]

/-! ## The marks of the critical disk -/

theorem ae_marks {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, GoodMarks d.1.2 d.2 := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have ht : z.1 / S05.total z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  show ∀ᵐ d ∂S04.prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z), GoodMarks d.1.2 d.2
  have hS : MeasurableSet {d : S05.MarkedD | GoodMarks d.1.2 d.2} :=
    measurableSet_good.preimage (measurable_fst.snd.prodMk measurable_snd)
  rw [S04.prescribedTargetLaw, ae_map_iff (P91.measurable_mark _).aemeasurable hS]
  filter_upwards [P91.sampled_good hs (P101.disk_good P430.disk_limit (Or.inr rfl) hs)] with p hp
  refine ⟨hp.2, P91.label_mem _ hp.2 _, fun k => ?_⟩
  have h1 := P91.turn_label hs hp.1 hp.2 ⟨ht.1.le, ht.2⟩
  rw [← show p.2 = S04.boundaryLabel p.1.2.2 p.2 (z.1 / S05.total z) from k] at h1
  have h2 : S04.turn p.2 p.2 = 0 := by simp [S04.turn, div_self (P91.circle_ne hp.2)]
  rw [h2, P91.cdf_zero] at h1
  exact ht.1.ne h1

theorem J_finite (z : ℝ × ℝ) : IsFiniteMeasure (S05.J 2 z) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  unfold S05.J S04.prescribedTargetLaw
  rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ, preimage_univ]
  exact P101.K_le (Or.inr rfl) _

/-! ## The field in random marks -/

theorem levelLaw_prob (c : ℝ) : IsProbabilityMeasure (S44.levelLaw c) := P202.isProbability_gff P227.disc_admissible _

/-- **Independent marks and field: the field in the chart of the marks is independent of the marks and has the law of the zero-boundary
field.** -/
theorem mark_field {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {X : Ω → ℂ × ℂ} (hX : Measurable X) (c : ℝ) :
    MeasurePreserving (fun w : Ω × Fld dWin => (w.1, chordField c (mk (X w.1)).1 (mk (X w.1)).2 w.2))
      (μ.prod (S44.levelLaw c)) (μ.prod (gffLaw hWin (fun _ => 0))) := by
  have := levelLaw_prob c
  have := S44.zeroLaw_prob
  refine (MeasurePreserving.id μ).skew_product (g := fun ω J => chordField c (mk (X ω)).1 (mk (X ω)).2 J) ?_
    (ae_of_all _ fun ω => map_chord c (mk_good _))
  exact measurable_chordMk.comp (f := fun w : Ω × Fld dWin => ((c, (X w.1).1, (X w.1).2, w.2) : ℝ × ℂ × ℂ × Fld dWin))
    (by fun_prop)

/-- The geometry of the exploration in marks which may be bad. -/
theorem sample_mk {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    S44.signedSample c =ᵐ[S07.signedInputLaw z c] fun w : S05.MarkedD × Fld dWin =>
      (w.1, S44.crit (chordField c (mk (w.1.1.2, w.1.2)).1 (mk (w.1.1.2, w.1.2)).2 w.2)) := by
  have := levelLaw_prob c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_marks hz)] with w hw
  rw [chord_mk (q := (w.1.1.2, w.1.2)) hw, ← S44.geometry_eq c w.1.1.2 w.1.2 w.2 hw]
  rfl

/-- **Clause 3 of `Q13_transport`.** -/
theorem transport_law {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    AEMeasurable (S44.signedSample c) (S07.signedInputLaw z c) ∧ (S07.signedInputLaw z c).map (S44.signedSample c) = S44.cutLaw z := by
  have := J_finite z
  have := S44.zeroLaw_prob
  have h1 := mark_field (S05.J 2 z) (X := fun d : S05.MarkedD => (d.1.2, d.2)) (by fun_prop) c
  have h2 : Measurable fun w : S05.MarkedD × HField => (w.1, S44.crit w.2) :=
    measurable_fst.prodMk (S44.measurable_crit.comp measurable_snd)
  have h3 := h2.comp h1.measurable
  refine ⟨⟨_, h3, sample_mk hz c⟩, ?_⟩
  rw [Measure.map_congr (sample_mk hz c)]
  refine (Measure.map_map h2 h1.measurable).symm.trans ?_
  have e : (S07.signedInputLaw z c) = (S05.J 2 z).prod (S44.levelLaw c) := rfl
  rw [e, h1.map_eq, S44.cutLaw, S44.critLaw]
  have := Measure.map_prod_map (S05.J 2 z) (gffLaw hWin (fun _ => 0)) measurable_id S44.measurable_crit
  rw [Measure.map_id] at this
  exact this.symm

end CriticalFK.P463
