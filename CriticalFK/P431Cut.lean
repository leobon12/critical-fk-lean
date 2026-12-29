import CriticalFK.P431Chart
import CriticalFK.P431Far
import MoT.S11C3O
import IGBlueprint.Lib.N11_4GateFin
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N10_7FinVis

/-! P431, part 4: the stage of `Y` at the first visit of `[1,∞]`: the visit is before the end; the position of the mark is a Borel function of the
first piece; if this position is always `(-x, 0)` with `x > 0`, the restarted path, dilated by `1/x`, is independent of the first piece, with
law `viewLaw`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.StrongMarkov

/-- The stop at the first visit of `[1,∞]`. -/
abbrev St1 : PrefixStop := N15_4Fin.setStop behindR
abbrev μ1 : Measure Stage := stageLaw 4 trunk

theorem st_valid : St1.Valid := N15_4Fin.setStop_valid closed_R

theorem st_zero : c0 ∉ St1.hits := by
  rintro ⟨t, ht⟩
  have h1 : c0.rep t ∈ c0.trace := N17_2Chart.rep_mem_trace _ t
  rw [show c0 = Curve.const (pt 0) from rfl, DefectA06.trace_const] at h1
  rw [show c0.rep t = pt 0 from h1] at ht
  exact zero_not_R ht

theorem prob_μ1 : IsProbabilityMeasure μ1 := isProbabilityMeasure_stageLaw' ord4.1 trunk_legal.1

theorem path_aem : AEMeasurable Stage.path μ1 :=
  ⟨_, PathMeasurable.measurable_path', by filter_upwards [ae_Gd ord4.1 trunk_legal.1] with a ha using Gd.path ha⟩

/-- A trunk visits `[1,∞]` first strictly before its end and after its start. -/
theorem first_time {Y : Curve} (hY : N5_3Fin.Good Y) (hf : ∀ R : ℝ, ∃ x ∈ Side.right.ray, R < |x| ∧ realPt x ∈ Y.trace) :
    Y.firstTime behindR ∈ Ioo (0 : ℝ) 1 := by
  have hI := N15_4Fin.ft_mem behindR Y
  have hm : Y.run (Y.firstTime behindR) ∈ behindR := run_first closed_R (by rw [show Y.run 1 = pole from hY.2.2.1]; exact mem_insert _ _)
  refine ⟨hI.1.lt_of_ne fun e => zero_not_R ?_, ?_⟩
  · rw [← e, show Y.run 0 = pt 0 from hY.2.1] at hm; exact hm
  · obtain ⟨x, hx, hx1, u, hu, e⟩ := hf 1
    have h0 := right_ray.1 hx
    rw [abs_of_pos h0] at hx1
    refine lt_of_le_of_lt (N15_4Fin.ft_le (c := Y) (w := ⟨u, hu⟩) ?_) (hu.2.lt_of_ne ?_)
    · rw [← N1_2.run_eq_rep]
      show Y.run u ∈ behindR
      rw [e]; exact mem_insert_of_mem _ ⟨x, hx1.le, rfl⟩
    · rintro rfl
      exact realPt_ne_pole x (e.symm.trans hY.2.2.1)

/-- What holds for almost every stage. -/
structure Fine1 (a : Stage) : Prop where
  good : N5_3Fin.Good a.path
  time : a.path.firstTime behindR ∈ Ioo (0 : ℝ) 1
  mem : a ∈ ES St1
  reg : N42_1Fin.Reg trunk a
  facts : N7_3Fin.Facts trunk a
  rat : N11_4Gate.Rat trunk a

theorem ae_fine : ∀ᵐ a ∂μ1, Fine1 a := by
  have h1 : ∀ᵐ c ∂μ1.map Stage.path, N5_3Fin.Good c ∧ c.firstTime behindR ∈ Ioo (0 : ℝ) 1 := by
    show ∀ᵐ c ∂chordal 4 trunk, _
    filter_upwards [ae_good trunk_legal, ae_far .right] with c h h'
    exact ⟨h.2, first_time h.2 h'⟩
  filter_upwards [ae_of_ae_map path_aem h1, ae_Gd ord4.1 trunk_legal.1, N7_2Fin.ae_facts ord4 trunk_ready,
    N8_2Fin.ae_stage ord4 trunk_ready, N11_4Gate.ae_rat ord4.1 trunk_legal.1] with a ⟨h2, h3⟩ h4 h5 h6 h7
  refine ⟨h2, h3, (N11_4Gate.live_iff_ES st_valid st_zero h4).1 ⟨?_, fun e => ?_⟩, ⟨h5.1, h5.2.1, h5.2.2.2.1, h5.2.2.2.2.1, fun x _ y _ e => h5.2.2.1.1 ?_ ?_ e⟩, h6, h7⟩
  · refine ⟨1, ?_⟩
    rw [← N1_2.run_eq_rep]
    show a.path.run 1 ∈ behindR
    rw [show a.path.run 1 = pole from h2.2.2.1]; exact mem_insert _ _
  · have e1 : (a.path.part 0 (a.path.firstTime behindR)).finish = a.path.finish := congrArg Curve.finish e
    rw [N1_1J.part_finish] at e1
    exact h3.2.ne (h2.1 ⟨h3.1.le, h3.2.le⟩ ⟨zero_le_one, le_rfl⟩ e1)
  all_goals
    show ((_ : ℝ≥0) : ℝ≥0∞) < a.life
    rw [h5.2.2.2.2.2 trunk_legal]; exact ENNReal.coe_lt_top

/-- The first piece, the rest in its chart. -/
abbrev piece1 : Stage → Curve := cutM St1
abbrev rest1 : Stage → Curve := rpathAt trunk (Tm St1)

theorem meas_piece : Measurable piece1 := measurable_cutM st_valid
theorem meas_rest : Measurable rest1 := measurable_rpathAt trunk (measurable_Tm st_valid)

theorem piece_eq {a : Stage} (ha : Fine1 a) : piece1 a = a.path.through behindR ∧ a.segment (Tm St1 a) = piece1 a ∧ 0 < Tm St1 a ∧
    (Tm St1 a : ℝ≥0∞) < a.life := by
  obtain ⟨h1, -, h3, -⟩ := ES_spec st_valid ha.mem
  have h4 : piece1 a = St1.cut a.path := cutM_eq ha.mem.1
  exact ⟨h4, h3.trans h4.symm, N11_4Gate.Tm_pos st_valid st_zero ha.mem, h1⟩

/-- **The mark is a Borel function of the first piece.** -/
theorem exists_mark : ∃ ξ : Curve → ℝ, Measurable ξ ∧ ∀ᵐ a ∂μ1, markL a (Tm St1 a) = ξ (piece1 a) := by
  have hT := measurable_Tm st_valid
  have := prob_μ1
  have := N2_3.standardBorelSpace_stageCode
  have hdc := ae_decode_stage ord4.1 trunk_legal.1
  let φ : Stage → ℝ := fun a => (cSt trunk (Tm St1) a).1 (0 : Fin 1)
  have hφ : Measurable φ := (measurable_pi_apply _).comp (measurable_fst.comp (measurable_cSt trunk hT))
  let ψ : Curve → ℝ := fun y => ((segWord trunk y).left.getD 0 (0, 0)).1
  have h1 : ∀ᵐ a ∂μ1, φ a = ψ (piece1 a) ∧ markL a (Tm St1 a) = φ a := by
    filter_upwards [ae_fine] with a ha
    obtain ⟨-, h3, h4, h5⟩ := piece_eq ha
    have h6 := (N11_4Gate.cut_reads ha.facts ha.rat h4 h5).1
    rw [h3] at h6
    have h7 : φ a = markL a (Tm St1 a) := by
      show (cSt trunk (Tm St1) a).1 _ = _
      rw [cSt_eq trunk _ (Gd.cont ha.mem.1)]; rfl
    refine ⟨?_, h7.symm⟩
    show φ a = ((segWord trunk (piece1 a)).left.getD 0 (0, 0)).1
    rw [h7, ← h6]; rfl
  obtain ⟨ξ, hξ, -, h2⟩ := AeFactor.ae_factor (P := μ1.map N2_3.code) (meas_piece.comp N2_3.measurable_decode) (hφ.comp N2_3.measurable_decode)
    (ψ := ψ) (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdc (h1.mono fun _ h => h.1))
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [ae_of_ae_map N2_3.measurable_code.aemeasurable h2, hdc, h1] with a h3 h4 h5
  simp only [Function.comp_apply, h4] at h3
  exact h5.2.trans h3

/-- The scale, always positive. -/
def scale (ξ : Curve → ℝ) (u : Curve) : Ioi (0 : ℝ) := if h : ξ u < 0 then ⟨-ξ u, mem_Ioi.2 (neg_pos.2 h)⟩ else ⟨1, mem_Ioi.2 one_pos⟩

theorem meas_scale {ξ : Curve → ℝ} (h : Measurable ξ) : Measurable (scale ξ) := by
  have e : (fun u => (scale ξ u : ℝ)) = fun u => if ξ u < 0 then -ξ u else 1 := by
    funext u; unfold scale; split_ifs <;> rfl
  refine (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_comp_iff.1 ?_
  show Measurable fun u => (scale ξ u : ℝ)
  rw [e]
  exact Measurable.ite (measurableSet_lt h measurable_const) h.neg measurable_const

theorem scale_eq {ξ : Curve → ℝ} {u : Curve} {x : ℝ} (hx : 0 < x) (h : ξ u = -x) : (scale ξ u : ℝ) = x := by
  unfold scale
  rw [dite_eq_left (by rw [h]; linarith)]
  show -ξ u = x
  rw [h, neg_neg]

/-- The rest in the normalized chart. -/
def norm1 (ξ : Curve → ℝ) (u r : Curve) : Curve := r.map (dilation ((scale ξ u : ℝ))⁻¹)

theorem meas_norm {ξ : Curve → ℝ} (h : Measurable ξ) : Measurable fun p : Curve × Curve => norm1 ξ p.1 p.2 := by
  have h1 : Measurable fun p : Curve × Curve => (⟨((scale ξ p.1 : ℝ))⁻¹, mem_Ioi.2 (inv_pos.2 (scale ξ p.1).2)⟩ : Ioi (0 : ℝ)) :=
    Measurable.subtype_mk (measurable_subtype_coe.comp ((meas_scale h).comp measurable_fst)).inv
  exact S11C3.measurable_dil2.comp (h1.prodMk measurable_snd)

theorem meas_pair {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {F : β → γ → δ}
    (hF : Measurable fun p : β × γ => F p.1 p.2) {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => F (f a) (g a) := hF.comp (hf.prodMk hg)

theorem meas_norm2 {α : Type} [MeasurableSpace α] {ξ : Curve → ℝ} (h : Measurable ξ) {f g : α → Curve} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => norm1 ξ (f a) (g a) := meas_pair (F := norm1 ξ) (meas_norm h) hf hg

theorem view_ordered : (two (-1) 0).ordered := by
  refine ⟨fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_, fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; show (-1 : ℝ) ≤ 0; norm_num
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)

theorem prob_view : IsProbabilityMeasure S41.viewLaw := StageLaw.isProbabilityMeasure_chordal ord4.1 view_ordered

theorem two_law {x : ℝ} (hx : 0 < x) : chordal 4 (two (-x) 0) = S41.viewLaw.map fun c => c.map (dilation x) := by
  have e : two (-x) 0 = N61_1.wdil x (two (-1) 0) := by simp [N61_1.wdil, two]
  rw [e, N61_1.chordal_wdil' ord4.1 view_ordered hx]; rfl

/-- The set of pairs of a rectangle, before the normalization. -/
def rect (ξ : Curve → ℝ) (A B : Set Curve) : Set (Curve × Curve) := {p | p.1 ∈ A ∧ norm1 ξ p.1 p.2 ∈ B}

theorem meas_rect {ξ : Curve → ℝ} (hξ : Measurable ξ) {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (rect ξ A B) := (measurable_fst hA).inter (meas_norm hξ hB)

theorem rect_law {ξ : Curve → ℝ} {A B : Set Curve} (hB : MeasurableSet B) (u : Curve) :
    chordal 4 (two (-(scale ξ u : ℝ)) 0) (Prod.mk u ⁻¹' rect ξ A B) = A.indicator (fun _ => S41.viewLaw B) u := by
  have hs : 0 < (scale ξ u : ℝ) := (scale ξ u).2
  have hd : ∀ {y : ℝ}, y ≠ 0 → Measurable fun c : Curve => c.map (dilation y) := fun hy => N61_1.measurable_cmap (N61_1.continuous_dilation hy)
  rw [two_law hs]
  by_cases hA' : u ∈ A
  · rw [indicator_of_mem hA']
    have e3 : Prod.mk u ⁻¹' rect ξ A B = (fun c : Curve => c.map (dilation ((scale ξ u : ℝ))⁻¹)) ⁻¹' B := by
      ext c; exact ⟨fun h => h.2, fun h => ⟨hA', h⟩⟩
    rw [e3, Measure.map_apply (hd hs.ne') (hd (inv_ne_zero hs.ne') hB)]
    refine congrArg _ ?_
    ext c
    show (c.map (dilation (scale ξ u : ℝ))).map (dilation ((scale ξ u : ℝ))⁻¹) ∈ B ↔ _
    rw [N61_1.map_map_dil hs]
  · rw [indicator_of_notMem hA']
    have e3 : Prod.mk u ⁻¹' rect ξ A B = ∅ := by
      ext c; exact ⟨fun h => hA' h.1, fun h => h.elim⟩
    rw [e3, measure_empty]

theorem ae_ES : ∀ᵐ a ∂μ1, a ∈ ES St1 := ae_fine.mono fun _ ha => ha.mem

/-- The joint law of the first piece and the rest on a measurable set. -/
theorem joint1 {D : Set (Curve × Curve)} (hD : MeasurableSet D) :
    μ1 {a | (piece1 a, rest1 a) ∈ D} = ∫⁻ a, chordal 4 (a.reword trunk (Tm St1 a)) (Prod.mk (piece1 a) ⁻¹' D) ∂μ1 := by
  have hj := joint_ES ord4.1 trunk_legal.1 st_valid (fun a ha => N11_4Gate.Tm_pos st_valid st_zero ha) hD
  have hr := ae_reword ord4.1 trunk_legal.1 (measurable_Tm st_valid) (measurableSet_ES st_valid)
    fun a ha => ⟨N11_4Gate.Tm_pos st_valid st_zero ha, (ES_spec st_valid ha).1⟩
  rw [Measure.restrict_eq_self_of_ae_mem ae_ES] at hj
  refine Eq.trans (measure_congr ?_) (hj.trans (lintegral_congr_ae ?_))
  · filter_upwards [ae_ES] with a ha
    exact propext ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
  · filter_upwards [ae_ES, hr] with a h1 h2
    rw [h2 h1]

/-- **The rest is independent of the first piece**, once the word is known to be a dilation of the word of `viewLaw`. -/
theorem indep {ξ : Curve → ℝ} (hξ : Measurable ξ)
    (h : ∀ᵐ a ∂μ1, a.reword trunk (Tm St1 a) = two (-(scale ξ (piece1 a) : ℝ)) 0) :
    μ1.map (fun a => (piece1 a, norm1 ξ (piece1 a) (rest1 a))) = (μ1.map piece1).prod S41.viewLaw := by
  have := prob_μ1
  have := prob_view
  have hm : Measurable fun a => (piece1 a, norm1 ξ (piece1 a) (rest1 a)) :=
    meas_piece.prodMk (meas_norm2 hξ meas_piece meas_rest)
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.map_apply meas_piece hA]
  refine (joint1 (meas_rect hξ hA hB)).trans ?_
  have e2 : (fun a => chordal 4 (a.reword trunk (Tm St1 a)) (Prod.mk (piece1 a) ⁻¹' rect ξ A B)) =ᵐ[μ1]
      (piece1 ⁻¹' A).indicator fun _ => S41.viewLaw B := by
    filter_upwards [h] with a h3
    rw [h3, rect_law hB]; rfl
  rw [lintegral_congr_ae e2, lintegral_indicator_const (meas_piece hA), mul_comm]

end CriticalFK.P431
