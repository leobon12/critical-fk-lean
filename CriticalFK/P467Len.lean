import CriticalFK.P467Nrm
import CriticalFK.P468RootIntegral
import CriticalFK.P470Fine
import CriticalFK.P463Chord
import CriticalFK.P281Split
import CriticalFK.P281Disk

/-! P467, part 21: the disk with two marks as a field on the half-plane with the marks 0 and ∞: its two lengths, **for every split**. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S04 P91 P110
open S44 (GoodMarks chordField)

/-- The lengths of the two rays in a chart in which the marks are the ends. -/
theorem lens_moved {H : StripField} (HF : P470.Fine (ofStrip 2 H)) {s : ℝ} (hs : 0 < s) (hC : CircleLength (diskState 2 H).2.2 s) {x y : ℂ}
    {g : DiskAut} (h0 : autMap g (-1) = x) (h1 : autMap g 1 = y) {t : ℝ} (ht : lengthTurn (diskState 2 H).2.2 x y = t) :
    len 2 .left (P88.moved 2 g (ofStrip 2 H)) = ENNReal.ofReal (s * (1 - t)) ∧
      len 2 .right (P88.moved 2 g (ofStrip 2 H)) = ENNReal.ofReal (s * t) := by
  set k := ofStrip 2 H
  set K := P88.moved 2 g k
  have hK : ofStrip 2 (toStrip 2 K) = K := S06P9.ofStrip_toStrip 2 K
  have H1 : P470.Fine (ofStrip 2 (toStrip 2 K)) := by rw [hK]; exact HF.moved g
  have e1 : ((diskState 2 (toStrip 2 K)).2.2 : Measure ℂ) = P470.LM K := by rw [P470.state_len H1, hK]
  have e2 : ((diskState 2 H).2.2 : Measure ℂ) = P470.LM k := P470.state_len HF
  have hcov : (P470.LM K).map (autMap g) = P470.LM k := HF.rim.cov g
  have hC' : CircleLength (P470.LM K) s := by
    have h := (HF.moved g).circ
    have e : P470.LM K univ = ENNReal.ofReal s := by
      rw [← hC.2.1, e2, ← hcov, Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ]
    have h2 := h.2
    change CircleLength (P470.LM K) (P470.LM K univ).toReal at h2
    rwa [e, ENNReal.toReal_ofReal hs.le] at h2
  have hC1 : CircleLength (diskState 2 (toStrip 2 K)).2.2 s := by rw [e1]; exact hC'
  have h3 := P281.sideLens_eq (γ := 2) le_rfl hs hC1
  have h4 : P281.splt 2 (toStrip 2 K) = t := by
    have h5 := P104.arc_mass g hC'.1 (x := -1) (y := 1) (by simp) (by simp) (by norm_num)
    rw [hcov, h0, h1] at h5
    rw [← ht]
    unfold P281.splt lengthTurn
    rw [e1, e2, h5, hC'.2.1, ← e2, hC.2.1]
  rw [h4, hK] at h3
  have hf := (P110.state_len hs hC1).2
  rw [hK] at hf
  have hfin : ∀ s : Side, len 2 s K ≠ ⊤ := fun s => (measure_lt_top (halfLength 2 K) s.ray).ne
  constructor
  · rw [← ENNReal.ofReal_toReal (hfin .left)]; exact congrArg ENNReal.ofReal (congrArg Prod.fst h3)
  · rw [← ENNReal.ofReal_toReal (hfin .right)]; exact congrArg ENNReal.ofReal (congrArg Prod.snd h3)

theorem circ_ae {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂stripNoiseLaw, CircleLength (diskState 2 (diskField 2 s ω)).2.2 s := by
  have hh := ae_of_ae_map ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)).aemeasurable
    ((P430.disk_limit s hs).2.1.mono fun d hd => hd.1)
  simpa [shapeLaw] using hh

theorem mid_eq (x y : ℂ) : P101.mid x y = P110.mid x y := by
  unfold P101.mid P110.mid circleFrom
  rw [one_mul]; congr 1; push_cast; ring

/-- Facts on the disk with marks, for every split. -/
theorem J_ae {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {P : S05.MarkedD → Prop} (mP : MeasurableSet {d | P d})
    (h : ∀ (H : StripField) (x y : ℂ), P470.Fine (ofStrip 2 H) → CircleLength (diskState 2 H).2.2 (S05.total z) → Marks x y →
      lengthTurn (diskState 2 H).2.2 x y = z.1 / S05.total z → P ((diskState 2 H, x), y)) : ∀ᵐ d ∂S05.J 2 z, P d := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have ht : z.1 / S05.total z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  show ∀ᵐ d ∂prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z), P d
  unfold prescribedTargetLaw
  apply (ae_map_iff (measurable_mark _).aemeasurable mP).2
  have e : shapeLaw 2 = stripNoiseLaw := ite_eq_left rfl
  rw [sampled_eq, diskLaw, e]
  apply P468.ae_graph_map ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id))
    (lenOf id measurable_id) ((measurable_mark _) mP)
  have hc := circ_ae hs
  have hf := P470.fine_ae hs
  rw [e] at hf
  filter_upwards [hf, hc] with ω hF hC
  filter_upwards [P281.label_marks hs ht hC] with x hx
  refine h _ x _ hF hC hx ?_
  exact (coord_eq hs hC _ _).trans (turn_label hs hC hx.hx ⟨ht.1.le, ht.2⟩)

theorem split_eq {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : S05.total z * (1 - z.1 / S05.total z) = z.2 ∧ S05.total z * (z.1 / S05.total z) = z.1 := by
  have hs : S05.total z ≠ 0 := (add_pos hz.1 hz.2 : 0 < S05.total z).ne'
  constructor
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hs]; unfold S05.total; ring
  · rw [mul_div_cancel₀ _ hs]

/-! ## The chart of `S41` -/

theorem marked_lens {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, markedField 2 d = P281.markedVer 2 d ∧
    sideLens 2 (markedField 2 d) = (z.2, z.1) := by
  have h1 : ∀ᵐ d ∂S05.J 2 z, sideLens 2 (P281.markedVer 2 d) = (z.2, z.1) := by
    refine J_ae hz ((P281.measurable_sideLens 2).comp (P281.measurable_markedVer 2) (measurableSet_singleton _)) ?_
    intro H x y hF hC hm ht
    show sideLens 2 (P281.markedVer 2 ((diskState 2 H, x), y)) = _
    rw [← P281.marked_ver (d := ((diskState 2 H, x), y)) hm]
    obtain ⟨g, e, e0, e1⟩ := P468.marked_moved (d := ((diskState 2 H, x), y)) hm
    obtain ⟨a, b⟩ := lens_moved (s := S05.total z) hF (add_pos hz.1 hz.2) hC e0 e1 ht
    rw [e]
    unfold sideLens
    change len 2 .left (P88.moved 2 g (ofStrip 2 H)) = _ at a
    refine Prod.ext ?_ ?_
    · show (len 2 .left (P88.moved 2 g (ofStrip 2 H))).toReal = _
      rw [a, (split_eq hz).1, ENNReal.toReal_ofReal hz.2.le]
    · show (len 2 .right (P88.moved 2 g (ofStrip 2 H))).toReal = _
      rw [b, (split_eq hz).2, ENNReal.toReal_ofReal hz.1.le]
  have h2 : ∀ᵐ d ∂S05.J 2 z, Marks d.1.2 d.2 := P281.presc_marks P430.disk_limit (Or.inr rfl) (add_pos hz.1 hz.2)
    ⟨div_pos hz.1 (add_pos hz.1 hz.2), (div_lt_one (add_pos hz.1 hz.2)).2 (lt_add_of_pos_right _ hz.2)⟩
  filter_upwards [h1, h2] with d a b
  rw [P281.marked_ver b]
  exact ⟨rfl, a⟩

/-! ## The chart of `S05` -/

/-- The field of the disk in the chart `S05.parentChart`. -/
def df (d : S05.MarkedD) : HField := chg 2 hWin (localCoord (S05.parentChart d)) (S05.unitField 2 d.1.1)

/-- A measurable version. -/
def dver (d : S05.MarkedD) : HField :=
  chg 2 hWin (Mo (P463.mk (d.1.2, d.2)).1 (P101.mid (P463.mk (d.1.2, d.2)).1 (P463.mk (d.1.2, d.2)).2)) (S05.unitField 2 d.1.1)

theorem measurable_dver : Measurable dver := by
  have h := MoT.S05M6.measurable_chg_family (Ω := ℂ × ℂ) 2 (U := dWin) (V := hWin)
    (F := fun q => Mo (P463.mk q).1 (P101.mid (P463.mk q).1 (P463.mk q).2)) (fun q => P463.mo_conf (P463.mk_good _))
    (fun z _ => (P463.measurable_chartMk z).comp (f := fun q : ℂ × ℂ => ((0 : ℝ), q)) (by fun_prop))
  have m2 : Measurable fun d : S05.MarkedD => (S05.unitField 2 d.1.1, ((d.1.2, d.2) : ℂ × ℂ)) :=
    ((P104.measurable_unitField 2).comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have e : dver = (fun q : Fld dWin × (ℂ × ℂ) => chg 2 hWin (Mo (P463.mk q.2).1 (P101.mid (P463.mk q.2).1 (P463.mk q.2).2)) q.1) ∘
      fun d : S05.MarkedD => (S05.unitField 2 d.1.1, ((d.1.2, d.2) : ℂ × ℂ)) := by funext d; simp only [dver, Function.comp]
  rw [e]
  exact h.comp m2

theorem df_ver {d : S05.MarkedD} (h : GoodMarks d.1.2 d.2) : df d = dver d := by
  unfold df dver
  rw [P463.mk, ite_eq_left h]
  exact SRO5.chg_congr 2 _ fun z hz => P463.chart_value h (le_of_lt (show 0 < z.im from hz))

/-- The two charts differ by a dilation; both are charts `moved`. -/
theorem df_moved {d : RootedState × ℂ} (hm : Marks d.1.2 d.2) :
    (∃ g : DiskAut, df d = P88.moved 2 g (ofStrip 2 d.1.1.1) ∧ autMap g (-1) = d.1.2 ∧ autMap g 1 = d.2) ∧
      ∃ a : ℝ, 0 < a ∧ markedField 2 d = dl a (df d) := by
  have hg : GoodMarks d.1.2 d.2 := ⟨hm.hx, hm.hb, hm.ne⟩
  have hs : toStrip 2 (df d) = S05.auxiliaryRawField 2 (((d.1.1, d.1.2), 0), d.2) := by
    have hc := P463.mo_conf hg
    have e : df d = chg 2 hWin (Mo d.1.2 (P101.mid d.1.2 d.2)) (S05.unitField 2 d.1.1) :=
      SRO5.chg_congr 2 _ fun z hz => P463.chart_value hg (le_of_lt (show 0 < z.im from hz))
    rw [raw_field hm, e]
    unfold toStrip
    rw [chg_comp 2 hc S06O2.conf_exp]
    refine SRO5.chg_congr 2 _ fun z hz => ?_
    obtain ⟨h1, h2⟩ := compactify_lt hz
    show _ = S05.unitParentChart _ (compactify z)
    rw [unit_apply hm _ h1.le (P88.ne_one_of h1), h2, ← mid_eq]; rfl
  have tz : ∀ f : StripField, tra 2 0 f = f := fun f => by
    unfold tra
    simp only [Complex.ofReal_zero, add_zero]
    exact MoT.chg_id 2 f
  constructor
  · refine ⟨mAut hm 0, ?_, mAut_neg hm 0, mAut_one hm 0⟩
    have hf := field_eq (γ := 2) hm d.1.1 0 0
    rw [tz, ← hs, P104.unit_eq rfl] at hf
    have hu : S05.unitField 2 d.1.1 = chg 2 dWin uncayley (ofStrip 2 d.1.1.1) := by
      unfold S05.unitField ofStrip
      rw [chg_comp 2 S06P9.conf_log P88.conf_uncayley]
      rfl
    rw [hu, S06P9.ofStrip_toStrip] at hf
    have hh := congrArg (chg 2 hWin S04.cayley) hf
    rwa [P88.back_eq, P88.moved_eq] at hh
  · obtain ⟨hp, he⟩ := P281.marked_eq (γ := 2) hm
    obtain ⟨t, ht⟩ := raw_eq (γ := 2) hm d.1.1 0
    refine ⟨Real.exp (Real.log (P281.lamD d) - t), Real.exp_pos _, ?_⟩
    have h1 : toStrip 2 (markedField 2 d) = toStrip 2 (dl (Real.exp (Real.log (P281.lamD d) - t)) (df d)) := by
      unfold dl
      rw [he, ← MoT.S33P1.aff_zero, ← MoT.S33P1.aff_zero, strip_dil 2 _ hp, strip_dil 2 _ (Real.exp_pos _), hs, ht, tra_tra, Real.log_exp]
      dsimp [P110.mk, P281.mvD]
      rw [sub_add_cancel]
    have := congrArg (ofStrip 2) h1
    rwa [S06P9.ofStrip_toStrip, S06P9.ofStrip_toStrip] at this

/-- **The lengths of the disk with the split `z`, for every split.** -/
theorem df_lens {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, Marks d.1.2 d.2 ∧
    len 2 .right (df d) = ENNReal.ofReal z.1 ∧ len 2 .left (df d) = ENNReal.ofReal z.2 := by
  have h2 : ∀ᵐ d ∂S05.J 2 z, Marks d.1.2 d.2 := P281.presc_marks P430.disk_limit (Or.inr rfl) (add_pos hz.1 hz.2)
    ⟨div_pos hz.1 (add_pos hz.1 hz.2), (div_lt_one (add_pos hz.1 hz.2)).2 (lt_add_of_pos_right _ hz.2)⟩
  have h1 : ∀ᵐ d ∂S05.J 2 z, len 2 .right (dver d) = ENNReal.ofReal z.1 ∧ len 2 .left (dver d) = ENNReal.ofReal z.2 := by
    refine J_ae hz ((((P291.measurable_len .right).comp measurable_dver) (measurableSet_singleton _)).inter
      (((P291.measurable_len .left).comp measurable_dver) (measurableSet_singleton _))) ?_
    intro H x y hF hC hm ht
    rw [← df_ver (d := ((diskState 2 H, x), y)) ⟨hm.hx, hm.hb, hm.ne⟩]
    obtain ⟨⟨g, e, e0, e1⟩, -⟩ := df_moved (d := ((diskState 2 H, x), y)) hm
    obtain ⟨a, b⟩ := lens_moved (s := S05.total z) hF (add_pos hz.1 hz.2) hC e0 e1 ht
    rw [e]
    rw [(split_eq hz).1] at a
    rw [(split_eq hz).2] at b
    exact ⟨b, a⟩
  filter_upwards [h1, h2] with d a b
  rw [df_ver ⟨b.hx, b.hb, b.ne⟩]
  exact ⟨b, a⟩

end CriticalFK.P467
