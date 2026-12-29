import CriticalFK.P1051Loops
import CriticalFK.P1051Fill

/-! P1051, 5: the cut of the disk at a loop and a root is a Borel function of the surface, the loop and the root. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1051
open S49 ST3 P615 P938

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish

/-! ## Charts for all parameters -/

def domI : Set (Loop × ℂ) := dom ∩ {x | x.1 ∈ Lp.inRing}
theorem measurableSet_domI : MeasurableSet domI := measurableSet_dom.inter (measurable_fst Lp.measurableSet_inRing)

/-- The chart of the inside, or the identity. -/
def safeI (x : Loop × ℂ) (z : ℂ) : ℂ := if x ∈ domI then ext (chartOf x) z else z

theorem measurable_safeI (z : ℂ) : Measurable fun x => safeI x z :=
  Measurable.ite measurableSet_domI ((measurable_ext z).comp measurable_chartOf) measurable_const

theorem id_conf0 (r : ℝ) (hr : 0 ≤ r) : Conf (fun z => z) (ringWin r) pWin := by
  refine ⟨differentiableOn_id, injOn_id _, fun z hz => ?_⟩
  rw [points_ringWin] at hz ⊢
  exact ⟨hr.trans_lt hz.1, hz.2⟩

theorem safeI_conf (x : Loop × ℂ) : Conf (safeI x) pWin pWin := by
  by_cases h : x ∈ domI
  · have e : safeI x = ext (chartOf x) := funext fun _ => ite_eq_left h
    rw [e]
    obtain ⟨L, p⟩ := x
    have hg := chartOf_mem h.1
    have hr := graph_ring hg
    have hi : InjOn (ext (chartOf (L, p))) Kc := ext_injOn hg.1
    have hc := ext_continuousOn (chartOf (L, p))
    have he : ext (chartOf (L, p)) '' sphere 0 1 = flat L.trace := by rw [← circle_eq]; exact hr.edge
    have hJ : LQGMetric.JordanMap.IsJordanCurve (flat L.trace) := ⟨_, hc.mono sphere_subset_closedBall, hi.mono sphere_subset_closedBall, he⟩
    have hD : flat L.trace ⊆ closedBall (0 : ℂ) 1 := by
      intro z hz
      obtain ⟨w, hw, e⟩ := (h.2 : L.trace ⊆ pt '' ring 0) hz
      rw [← OnePoint.coe_injective e]
      exact mem_closedBall_zero_iff.2 hw.2.le
    refine P626.ringChart_conf hr ?_
    rw [points_ringWin, ring_zero, ← image_ball hc hi hg.2.1 hg.2.2.1 he, cell_eq hc hi, he]
    exact sdiff_subset_sdiff_left (Lib.N30_1Disk.jordanIn_subset_ball hJ hD)
  · have e : safeI x = fun z => z := funext fun _ => ite_eq_right h
    rw [e]; exact id_conf0 0 le_rfl

/-- The chart of the outside on the ring `radius n < |u| < 1`, or the identity; a function of the inverted loop and root. -/
def safeO (n : ℕ) (x : Loop × ℂ) (z : ℂ) : ℂ := if x ∈ domO ∧ ‖(chartO x).1‖ ≤ radius n then (ext (chartO x).2 z)⁻¹ else z

theorem measurableSet_far (n : ℕ) : MeasurableSet {x : Loop × ℂ | x ∈ domO ∧ ‖(chartO x).1‖ ≤ radius n} :=
  measurableSet_domO.inter (measurableSet_le measurable_chartO.fst.norm measurable_const)

theorem measurable_safeO (n : ℕ) (z : ℂ) : Measurable fun x => safeO n x z :=
  Measurable.ite (measurableSet_far n) ((measurable_ext z).comp measurable_chartO.snd).inv measurable_const

theorem safeO_conf (n : ℕ) (x : Loop × ℂ) : Conf (safeO n x) (ringWin (radius n)) pWin := by
  by_cases h : x ∈ domO ∧ ‖(chartO x).1‖ ≤ radius n
  · have e : safeO n x = fun z => (ext (chartO x).2 z)⁻¹ := funext fun _ => ite_eq_left h
    rw [e]
    obtain ⟨M, p⟩ := x
    have hr := graphO_ring (chartO_mem h.1)
    have hsub : ring (radius n) ⊆ ring ‖(chartO (M, p)).1‖ := fun z hz => ⟨h.2.trans_lt hz.1, hz.2⟩
    have hE : EqOn (ext (chartO (M, p)).2) (ev (chartO (M, p)).2) (ring (radius n)) := fun z hz =>
      (ev_ext _ (mem_closedBall_zero_iff.2 hz.2.le)).symm
    have hb : ∀ z ∈ ring (radius n), 1 < ‖ext (chartO (M, p)).2 z‖ := fun z hz => by
      have : ev (chartO (M, p)).2 z ∈ region M := hr.image ▸ mem_image_of_mem _ (hsub hz)
      rw [hE hz]
      exact not_le.1 fun hh => this.2 (mem_closedBall_zero_iff.2 hh)
    have hne : ∀ z ∈ ring (radius n), ext (chartO (M, p)).2 z ≠ 0 := fun z hz => norm_pos_iff.1 (one_pos.trans (hb z hz))
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · rw [points_ringWin]; exact ((hr.hol.mono hsub).congr hE).inv hne
    · rw [points_ringWin]
      intro u hu v hv e
      have e' := inv_injective e
      rw [hE hu, hE hv] at e'
      exact hr.inj (Or.inl (hsub hu)) (Or.inl (hsub hv)) e'
    · rw [points_ringWin] at hz ⊢
      refine ⟨norm_pos_iff.2 (inv_ne_zero (hne z hz)), ?_⟩
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hb z hz)
  · have e : safeO n x = fun z => z := funext fun _ => ite_eq_right h
    rw [e]; exact id_conf0 _ (radius_mem n).1

/-! ## The cut -/

/-- Surface, loop, root. -/
abbrev Pt := Core × (Loop × ℂ)

def inPart (q : Pt) : Core := (chg 2 pWin (safeI q.2) q.1.1, Lp.loopsOf (q.1.2, q.2.1, chartOf q.2))
def far (q : Pt) : Loop × ℂ := (P792.flipLoop q.2.1, q.2.2⁻¹)
def farField (n : ℕ) (q : PField × (Loop × ℂ)) : Fld (ringWin (radius n)) := chg 2 (ringWin (radius n)) (safeO n q.2) q.1
def outField (q : Pt) (n : ℕ) : Fld (ringWin (radius n)) := if ‖(chartO (far q)).1‖ ≤ radius n then farField n (q.1.1, far q) else 0
def outPart (q : Pt) : Rim := ((chartO (far q)).1, outField q, loopsO (q.1.2, q.2.1, (chartO (far q)).2))
def readCut (q : Pt) : Rim × Core := (outPart q, inPart q)

theorem measurable_inField : Measurable fun q : PField × (Loop × ℂ) => chg 2 pWin (safeI q.2) q.1 :=
  MoT.S05M6.measurable_chg_family (U := pWin) (V := pWin) (F := safeI) 2 safeI_conf fun z _ => measurable_safeI z

theorem measurable_inPart : Measurable inPart := by
  have m1 : Measurable fun q : Pt => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
  have m2 : Measurable fun q : Pt => (q.1.2, q.2.1, chartOf q.2) :=
    measurable_fst.snd.prodMk (measurable_snd.fst.prodMk (measurable_chartOf.comp measurable_snd))
  refine Measurable.prodMk ?_ ?_
  · exact measurable_inField.comp m1
  · exact Lp.measurable_loopsOf.comp m2

theorem measurable_far : Measurable far := (P792.measurable_flipLoop.comp measurable_snd.fst).prodMk measurable_snd.snd.inv

theorem measurable_farField (n : ℕ) : Measurable (farField n) :=
  MoT.S05M6.measurable_chg_family (U := pWin) (V := ringWin (radius n)) (F := safeO n) 2 (safeO_conf n) fun z _ => measurable_safeO n z

theorem measurable_farChart : Measurable fun q : Pt => chartO (far q) := measurable_chartO.comp measurable_far

theorem measurable_outField : Measurable outField := by
  refine Measurable.of_eval fun n => ?_
  have m : Measurable fun q : Pt => (q.1.1, far q) := measurable_fst.fst.prodMk measurable_far
  exact Measurable.ite (measurableSet_le measurable_farChart.fst.norm measurable_const) ((measurable_farField n).comp m) measurable_const

theorem measurable_outPart : Measurable outPart := by
  have m : Measurable fun q : Pt => (q.1.2, q.2.1, (chartO (far q)).2) :=
    measurable_fst.snd.prodMk (measurable_snd.fst.prodMk measurable_farChart.snd)
  exact measurable_farChart.fst.prodMk (measurable_outField.prodMk (measurable_loopsO.comp m))

theorem measurable_readCut : Measurable readCut := measurable_outPart.prodMk measurable_inPart

theorem hole_pole {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) h Γ L p O I) : pole ∉ L.trace := by
  intro hp
  obtain ⟨z, -, he⟩ := H.sub hp
  exact OnePoint.coe_ne_infty z he

/-- **The cut is read by the Borel function.** -/
theorem readCut_eq {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core} (hΓ : Γ.IsSimpleDisjoint)
    (H : LoopHole pWin (pt 1) h Γ L p O I) : readCut ((h, Γ), (L, p)) = (O, I) := by
  have hp := hole_pole H
  have hs := H.simple
  have h0 := H.around
  refine Prod.ext ?_ ?_
  · -- outside
    obtain ⟨a, ha, hlim, hf, hl, -⟩ := H.outer
    obtain ⟨c, hc, hac⟩ := outer_read hs H.sub h0 ha hlim
    have e1 : chartO (far ((h, Γ), (L, p))) = (O.1, c) := chartO_eq hc
    have hd : far ((h, Γ), (L, p)) ∈ domO := ⟨_, hc, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (chartO (far ((h, Γ), (L, p)))).1 = O.1
      rw [e1]
    · show outField ((h, Γ), (L, p)) = O.2.1
      rw [hf]
      funext n
      show (if ‖(chartO (far ((h, Γ), (L, p)))).1‖ ≤ radius n then chg 2 (ringWin (radius n)) (safeO n (far ((h, Γ), (L, p)))) h else 0) = rimFields a O.1 h n
      rw [rimFields, e1]
      split_ifs with hn
      · apply S03S2.chg_congr'
        intro z hz
        rw [points_ringWin] at hz
        have hn' : ‖(chartO (far ((h, Γ), (L, p)))).1‖ ≤ radius n := by rw [e1]; exact hn
        change (if _ ∧ _ then _ else _) = a z
        rw [ite_eq_left ⟨hd, hn'⟩, e1]
        exact (hac z ⟨hn.trans_lt hz.1, hz.2⟩).2.symm
      · rfl
    · show loopsO (Γ, L, (chartO (far ((h, Γ), (L, p)))).2) = O.2.2
      rw [e1]
      exact loopsO_eq (norm_nonneg _) hc.2.1 hΓ.1 hac hl
  · -- inside
    obtain ⟨b, hb, hf, hl, -⟩ := H.inner
    have hpL : p ∈ flat L.trace := root_mem hb
    have hd := mem_dom hs hp h0 hpL
    have hd' : (L, p) ∈ domI := ⟨hd, by
      have := H.sub
      rw [points_ringWin] at this
      exact this⟩
    have hE : EqOn b (ext (chartOf (L, p))) (ring 0) :=
      (P612.inner_chart_unique hs hp h0 hb (chart_inner hs hp h0 hpL)).mono subset_union_left
    refine Prod.ext ?_ ?_
    · change chg 2 pWin (safeI (L, p)) h = I.1
      have e : safeI (L, p) = ext (chartOf (L, p)) := funext fun _ => ite_eq_left hd'
      rw [hf, e]
      apply S03S2.chg_congr'
      rw [points_ringWin]
      exact hE.symm
    · exact Lp.loopsOf_eq (chartOf_mem hd).1 hΓ.1 (P612.loopsBy_congr (P612.atInfinity_eqOn hE) hl)

/-! ## The points of the loop -/

theorem ringChart_congr {r : ℝ} {U K : Set ℂ} {p : ℂ} {a b : ℂ → ℂ} (h : RingChart r U K p a) (he : EqOn b a (ring r ∪ S04.boundaryCircle)) :
    RingChart r U K p b := by
  refine ⟨h.radius, h.hol.congr (he.mono subset_union_left), h.cont.congr he, h.inj.congr he.symm, ?_, ?_, ?_⟩
  · rw [(he.mono subset_union_left).image_eq]; exact h.image
  · rw [(he.mono subset_union_right).image_eq]; exact h.edge
  · rw [he (Or.inr (show ‖(1 : ℂ)‖ = 1 by simp))]; exact h.root

/-- The chart of the inside, jointly measurable. -/
def chartAt (x : (Loop × ℂ) × ℂ) : ℂ := ev (chartOf x.1) x.2

theorem measurable_chartAt : Measurable chartAt :=
  continuous_ev.measurable.comp ((measurable_chartOf.comp measurable_fst).prodMk measurable_snd)

theorem chartAt_ring {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    RingChart 0 (inside L) (flat L.trace) p fun u => chartAt ((L, p), u) := by
  refine ringChart_congr (chart_inner hs hp h0 hpL) fun z hz => ev_ext _ ?_
  rw [mem_edge one_pos] at hz
  exact mem_closedBall_zero_iff.2 hz.2

/-- The point at the fraction `t` of the length from the root. -/
def posAt (q : Pt × ℝ) : ℂ :=
  chartAt (q.1.2, S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart q.1).1) : Measure ℂ) 1 q.2)

theorem measurable_posAt : Measurable posAt := by
  have m2 : Measurable fun q : Pt × ℝ => S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart q.1).1) : Measure ℂ) 1 q.2 :=
    P91.measurable_label.comp ((P91.measurable_finiteVersion.comp
      (P601.measurable_circleLen.comp (measurable_inPart.fst.comp measurable_fst))).prodMk (measurable_const.prodMk measurable_snd))
  exact measurable_chartAt.comp (measurable_fst.snd.prodMk m2)

theorem posAt_eq {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core} (hΓ : Γ.IsSimpleDisjoint)
    (H : LoopHole pWin (pt 1) h Γ L p O I) (t : ℝ) :
    posAt (((h, Γ), (L, p)), t) = chartAt ((L, p), label 2 I.1 t) ∧ posAt (((h, Γ), (L, p)), t) ∈ flat L.trace := by
  have hI : inPart ((h, Γ), (L, p)) = I := congrArg Prod.snd (readCut_eq hΓ H)
  have : IsFiniteMeasure (circleLen 2 I.1) := ⟨H.finite.1.2.1⟩
  have e : posAt (((h, Γ), (L, p)), t) = chartAt ((L, p), label 2 I.1 t) := by
    change chartAt ((L, p), S04.boundaryLabel (S04.finiteVersion (circleLen 2 (inPart ((h, Γ), (L, p))).1) : Measure ℂ) 1 t) = _
    rw [hI, P91.finiteVersion_coe]; rfl
  refine ⟨e, ?_⟩
  obtain ⟨b, hb, -⟩ := H.inner
  have hr := chartAt_ring H.simple (hole_pole H) H.around (root_mem hb)
  rw [e, ← hr.edge]
  exact mem_image_of_mem (fun u => chartAt ((L, p), u)) (P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) t)

end CriticalFK.P1051
