import CriticalFK.P1048Codes
import CriticalFK.P892Inner

/-! P1048, part 6: a welded atlas with one regular inner chart is the same as a sequence of welded
pairs of half-disk codes and one chart code. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P1048
open P721 S49 ST3 P626 P891

theorem Cut.real {h : PField} {D A : Set ℂ} {u : FlatSide h D A} {x r : ℝ} {f : HalfCode}
    (c : Cut u x r f) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : side f t = u.f ((x + r * t : ℝ) : ℂ) := by
  rw [c.eq _ (real_Dc ht), aff_real]

/-- Near each of its points a welded arc is read by two codes. -/
theorem exists_weld {h : PField} {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) {A : Set ℂ} (hA : A ⊆ flat L.trace)
    (u : FlatSide h (inside L) A) (v : FlatSide h (outside pWin L) A) (huv : u.length = v.length)
    {p : ℂ} (hp : p ∈ A) : ∃ q : HalfCode × HalfCode, (q.1 ∈ halfGood ∧ q.2 ∈ halfGood ∧
      Weld h L q.1 q.2) ∧ arc q.1 ∈ 𝓝[flat L.trace] p := by
  have hin : inside L ⊆ ring 0 := fun z hz =>
    P615.points_ringWin 0 ▸ disk_inside_subset hs hsub hz
  have hout : outside pWin L ⊆ ring 0 := fun z hz => P615.points_ringWin 0 ▸ hz.1
  have hAr : A ⊆ ring 0 := fun z hz => by
    obtain ⟨w, hw, he⟩ := hsub (hA hz)
    exact P615.points_ringWin 0 ▸ OnePoint.coe_injective he ▸ hw
  obtain ⟨x, hx, hxp⟩ := u.image.symm ▸ hp
  obtain ⟨y, hy, hyp⟩ := v.image.symm ▸ hp
  obtain ⟨ρ, hρ, hU⟩ := u.edge.2 x hx
  obtain ⟨σ, hσ, hV⟩ := v.edge.2 y hy
  have cr {D : Set ℂ} (w : FlatSide h D A) : ContinuousOn (fun t : ℝ => w.f t) w.I ∧
      InjOn (fun t : ℝ => w.f t) w.I ∧ MapsTo (fun t : ℝ => w.f t) w.I (flat L.trace) :=
    ⟨w.cont.comp Complex.continuous_ofReal.continuousOn fun t ht => Or.inr ⟨t, ht, rfl⟩,
      fun s hs t ht he => Complex.ofReal_injective
        (w.inj (Or.inr ⟨s, hs, rfl⟩) (Or.inr ⟨t, ht, rfl⟩) he),
      fun t ht => hA (w.image.subset ⟨t, ht, rfl⟩)⟩
  obtain ⟨r, c, d, hr, hre, hcd, hc, hd', hrI, hcJ, hIcc, hIoo, hend, hnear⟩ :=
    match_arcs hs hsub h0 u.edge.1 v.edge.1 (cr u).1 (cr v).1 (cr u).2.1 (cr v).2.1
      (cr u).2.2 (cr v).2.2 hx hy (hxp.trans hyp.symm) (lt_min hρ hσ)
  let m := (c + d) / 2
  let R := (d - c) / 2
  have hR : 0 < R := by simp only [R]; linarith
  have hmc : m - R = c := by simp only [m, R]; ring
  have hmd : m + R = d := by simp only [m, R]; ring
  have hρ' := min_le_left ρ σ
  have hσ' := min_le_right ρ σ
  obtain ⟨f, F⟩ := exists_cut u hin hAr hr (fun z hz him => by
    have hzb : z ∈ Metric.ball (x : ℂ) ρ := mem_ball_iff_norm.2 (by linarith)
    exact (hU.symm.subset ⟨hzb, him⟩).1) hrI
  obtain ⟨g, G⟩ := exists_cut v hout hAr hR (fun z hz him => by
    have h1 : ‖(m : ℂ) - y‖ = |m - y| := by rw [← Complex.ofReal_sub, Complex.norm_real]; rfl
    have h2 : |m - y| < σ - R := abs_lt.2 ⟨by linarith, by linarith⟩
    have hzb : z ∈ Metric.ball (y : ℂ) σ := mem_ball_iff_norm.2 (by
      calc ‖z - y‖ = ‖(z - m) + (m - y)‖ := by ring_nf
        _ ≤ ‖z - m‖ + ‖(m : ℂ) - y‖ := norm_add_le _ _
        _ < σ := by rw [h1]; linarith)
    exact (hV.symm.subset ⟨hzb, him⟩).1) (by rw [hmc, hmd]; exact hcJ)
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hrr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have ef : (fun t : ℝ => side f t) '' Icc (-1) 1 = (fun t : ℝ => side g t) '' Icc (-1) 1 := by
    rw [image_congr (fun t ht => F.real ht), image_congr (fun t ht => G.real ht),
      ← image_image (fun t : ℝ => u.f t) (fun t : ℝ => x + r * t),
      ← image_image (fun t : ℝ => v.f t) (fun t : ℝ => m + R * t), aff_Icc hr, aff_Icc hR, hmc, hmd]
    exact hIcc
  have ha : arc f = (fun t : ℝ => u.f t) '' Ioo (x - r) (x + r) := by
    rw [← aff_Ioo hr, image_image]
    exact image_congr fun t ht => F.real (Ioo_subset_Icc_self ht)
  refine ⟨(f, g), ⟨F.good, G.good, F.maps, G.maps, ?_, ⟨?_, ?_, ?_⟩, F.cg, G.cg, F.fin, G.fin, ?_⟩, ?_⟩
  · intro t ht
    change side f t ∈ _
    rw [F.real ht]
    exact (cr u).2.2 (hrI (aff_Icc hr ▸ mem_image_of_mem _ ht))
  · intro s hs; exact ef.subset ⟨s, hs, rfl⟩
  · intro s hs; exact ef.symm.subset ⟨s, hs, rfl⟩
  · change side f ((-1 : ℝ) : ℂ) = side g ((-1 : ℝ) : ℂ) ∧ side f ((1 : ℝ) : ℂ) = side g ((1 : ℝ) : ℂ) ∨
      side f ((-1 : ℝ) : ℂ) = side g ((1 : ℝ) : ℂ) ∧ side f ((1 : ℝ) : ℂ) = side g ((-1 : ℝ) : ℂ)
    rw [F.real hl, F.real hrr, G.real hl, G.real hrr, mul_neg_one, mul_one, mul_neg_one, mul_one,
      ← sub_eq_add_neg, ← sub_eq_add_neg, hmc, hmd]
    exact hend
  · change (len h f).map _ = (len h g).map _
    rw [F.map, G.map, hmc, hmd, huv]
    exact congrArg _ hIoo
  · change arc f ∈ _
    rw [ha, ← hxp]
    exact hnear

/-- A normalized inner chart is read by a code. -/
theorem exists_chartCode {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    {p : ℂ} {b : ℂ → ℂ} (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    ∃ f ∈ chartGood, imageMatch L f ∧ EqOn (chart f) b chartDomain := by
  let f : ChartCode := Pf.S23_T1.res b hb.cont
  have heq : EqOn (chart f) b chartDomain := Pf.S23_T1.eqOn_ext_res hb.cont
  have hr : EqOn (chart f) b (ring 0) := heq.mono subset_union_left
  refine ⟨f, ⟨hb.hol.congr hr, ?_, ?_⟩, ⟨?_, ?_⟩, heq⟩
  · intro z z' hz
    exact Subtype.ext (hb.inj z.property z'.property hz)
  · intro z hz
    rw [hr hz]
    simpa only [P615.points_ringWin] using
      disk_inside_subset hs hsub (hb.image ▸ mem_image_of_mem b hz)
  · exact (image_congr hr).trans hb.image
  · exact (image_congr (heq.mono subset_union_right)).trans hb.edge

theorem chart_field {f : ChartCode} {b : ℂ → ℂ} (h : EqOn (chart f) b chartDomain) (k : PField) :
    chg 2 pWin (chart f) k = chg 2 pWin b k :=
  S03S2.chg_congr' 2 (by rw [P615.points_ringWin]; exact h.mono subset_union_left) k

theorem chart_measurable (f : ChartCode) : Measurable (chart f) :=
  (measurable_ext_joint (Ω := chartDomain) (by
    rw [chartDomain, P615.ring_union_circle zero_lt_one]
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))).comp measurable_prodMk_left

def CodedRegular (h : PField) (L : Loop) : Prop :=
  ∃ f : chartGood, imageMatch L f ∧ RegularLength (chg 2 pWin (chart f) h)

def CodedAtlas (h : PField) (L : Loop) : Prop :=
  ∃ (f : chartGood) (w : ℕ → halfGood × halfGood), imageMatch L f ∧
    RegularLength (chg 2 pWin (chart f) h) ∧ (∀ n, Weld h L (w n).1 (w n).2) ∧
      circleLen 2 (chg 2 pWin (chart f) h) {z | ∀ n, chart f z ∉ arc (w n).1} = 0

theorem regular_iff {h : PField} {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) :
    P892.HasRegularInner h L ↔ CodedRegular h L := by
  constructor
  · rintro ⟨p, a, ha, Ha⟩
    obtain ⟨f, hf, hL, he⟩ := exists_chartCode hs hsub ha
    exact ⟨⟨f, hf⟩, hL, (chart_field he h).symm ▸ Ha⟩
  · rintro ⟨f, hL, Hf⟩
    exact ⟨_, _, chart_ringChart f.property hL, Hf⟩

theorem arc_measurable {f : HalfCode} (hf : f ∈ halfGood) : MeasurableSet (arc f) :=
  isOpen_Ioo.measurableSet.image_of_continuousOn_injOn
    ((side_cont f).comp Complex.continuous_ofReal.continuousOn
      fun _ ht => real_Dc (Ioo_subset_Icc_self ht)) ((real_side hf).mono Ioo_subset_Icc_self)

theorem witness_iff {h : PField} {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) : P892.WitnessAtlas h L ↔ CodedAtlas h L := by
  constructor
  · rintro ⟨A, p, a, hA, ha, Ha, hn⟩
    obtain ⟨f, hf, hL, he⟩ := exists_chartCode hs hsub ha
    have hS : ⋃ j, A j ⊆ flat L.trace := iUnion_subset fun j => by
      rcases hA j with h1 | h1
      · rw [h1]; exact empty_subset _
      · exact h1.1
    have hex : ∀ z ∈ ⋃ j, A j, ∃ q : HalfCode × HalfCode, (q.1 ∈ halfGood ∧ q.2 ∈ halfGood ∧
        Weld h L q.1 q.2) ∧ arc q.1 ∈ 𝓝[flat L.trace] z := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      rcases hA j with h1 | ⟨h1, u, v, huv⟩
      · rw [h1] at hj; exact hj.elim
      · exact exists_weld hs hsub h0 h1 u v huv hj
    choose! q hq hqn using hex
    obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun z => arc (q z).1) (s := ⋃ j, A j) fun z hz => nhdsWithin_mono _ hS (hqn z hz)
    have ma : AEMeasurable a (circleLen 2 (chg 2 pWin a h)) :=
      P625.aem_supported P88.meas_circle Ha.2.2.2.1 (ha.cont.mono subset_union_right)
    have hne : t.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty.1 hne] at hcov
      have h1 : ⋃ j, A j = ∅ := by simpa using hcov
      rw [h1, compl_empty, Measure.map_apply_of_aemeasurable ma MeasurableSet.univ] at hn
      exact Ha.2.1.ne' hn
    obtain ⟨e, rfl⟩ := htc.exists_eq_range hne
    have hg n := hq (e n) (htS (mem_range_self n))
    refine ⟨⟨f, hf⟩, fun n => (⟨(q (e n)).1, (hg n).1⟩, ⟨(q (e n)).2, (hg n).2.1⟩), hL,
      (chart_field he h).symm ▸ Ha, fun n => (hg n).2.2, ?_⟩
    change circleLen 2 (chg 2 pWin (chart f) h) {z | ∀ n, chart f z ∉ arc (q (e n)).1} = 0
    rw [chart_field he h]
    refine measure_mono_null (t := a ⁻¹' (⋃ j, A j)ᶜ ∪ S04.boundaryCircleᶜ) ?_ (measure_union_null
      (le_zero_iff.1 ((Measure.le_map_apply ma _).trans hn.le)) Ha.2.2.2.1)
    intro z hz
    by_cases hzc : z ∈ S04.boundaryCircle
    · refine Or.inl fun hzA => ?_
      obtain ⟨_, ⟨n, rfl⟩, h1⟩ := mem_iUnion₂.1 (hcov hzA)
      apply hz n
      rw [he (Or.inr hzc)]; exact h1
    · exact Or.inr hzc
  · rintro ⟨f, w, hL, Hf, hw, hn⟩
    refine ⟨fun n => arc (w n).1, _, _, fun n => weldArc_of (w n).1.property (w n).2.property (hw n),
      chart_ringChart f.property hL, Hf, ?_⟩
    rw [Measure.map_apply (chart_measurable _)
      (MeasurableSet.iUnion fun n => arc_measurable (w n).1.property).compl]
    convert hn using 2
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]

theorem atlas_iff_coded {h : PField} {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) :
    HasAtlas h L ↔ ¬ CodedRegular h L ∨ CodedAtlas h L := by
  rw [P892.atlas_iff_witness hs hsub h0, regular_iff hs hsub, witness_iff hs hsub h0]

end CriticalFK.P1048

#print axioms CriticalFK.P1048.atlas_iff_coded
