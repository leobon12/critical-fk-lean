import CriticalFK.P892Plan
import CriticalFK.P1008Matching
import CriticalFK.P291Piece
import CriticalFK.P468ChartMatch

/-! P1047, part 1: a flat boundary chart of a node of the cut tree, read in
the marked disk, and the formula for its physical length. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open MoT.Anc (FlatEdge onLine EdgeChart)
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 ST3 P721

/-- The chart of a node, read in the marked disk. -/
def gl (w : ℂ) (hw : w ∈ H) (F : SphereMap) (z : ℂ) : ℂ :=
  value (P612.diskChart w hw (F (pt z)))

/-- What is used of a node. -/
structure NodeData (x : S44.Duo) (v : S44.Node) : Prop where
  ch : P468.Charted x v
  cont : ContinuousOn v.chart (closure half)
  cg : P291.CG {0}ᶜ v.duo.1

variable {x : S44.Duo} {v : S44.Node} {w : ℂ} {hw : w ∈ H}

theorem disk_closed (hw : w ∈ H) {q : Sph} (hq : q ∈ closure half) :
    P612.diskChart w hw q ∈ closure disc := by
  rw [← P612.diskChart_half hw, ← (P612.diskChart w hw).image_closure]
  exact mem_image_of_mem _ hq

theorem closed_disc_ne {q : Sph} (hq : q ∈ closure disc) : q ≠ pole := by
  have h : closure disc ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  obtain ⟨z, -, rfl⟩ := h hq
  exact OnePoint.coe_ne_infty z

theorem closed_of (hv : NodeData x v) {q : Sph} (hq : q ∈ closure half) :
    v.chart q ∈ closure half := P468.maps_closure_half hv.cont hv.ch.maps hq

theorem gl_pt (hv : NodeData x v) {z : ℂ} (hz : pt z ∈ closure half) :
    pt (gl w hw v.chart z) = P612.diskChart w hw (v.chart (pt z)) :=
  P291.pt_value (closed_disc_ne (disk_closed hw (closed_of hv hz)))

theorem line_closed (r : ℝ) : pt (r : ℂ) ∈ closure half := Lib.N9_8.realPt_mem_closure_half r

theorem half_closed {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half :=
  subset_closure (mem_image_of_mem _ hz)

theorem gl_cont (hv : NodeData x v) : ContinuousOn (gl w hw v.chart) (pt ⁻¹' closure half) := by
  intro z hz
  have h1 : ContinuousWithinAt (fun z : ℂ => P612.diskChart w hw (v.chart (pt z)))
      (pt ⁻¹' closure half) z :=
    (P612.diskChart w hw).continuous.continuousAt.comp_continuousWithinAt
      ((hv.cont.comp OnePoint.continuous_coe.continuousOn fun _ h => h) z hz)
  have h2 := P291.value_cont (gl w hw v.chart z)
  rw [gl_pt hv hz] at h2
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun z : ℂ => P612.diskChart w hw (v.chart (pt z))) h2 h1

/-- In the open half-plane the root chart undoes the disk chart. -/
theorem gl_open (hv : NodeData x v) {z : ℂ} (hz : z ∈ H) :
    ‖gl w hw v.chart z‖ < 1 ∧ rootH w (gl w hw v.chart z) = localCoord v.chart z := by
  have h1 : v.chart (pt z) ∈ half := hv.ch.maps (mem_image_of_mem _ hz)
  have h2 : pt (gl w hw v.chart z) ∈ disc := by
    rw [gl_pt hv (half_closed hz), ← P612.diskChart_half hw]
    exact mem_image_of_mem _ h1
  obtain ⟨u, hu, he⟩ := h2
  obtain rfl : u = gl w hw v.chart z := OnePoint.coe_injective he
  have hu' : ‖gl w hw v.chart z‖ < 1 := by
    have h : gl w hw v.chart z ∈ Metric.ball (0 : ℂ) 1 := hu
    simpa using h
  refine ⟨hu', ?_⟩
  have h3 := P612.rootChart_pt hw hu'
  rw [gl_pt hv (half_closed hz)] at h3
  change (P612.diskChart w hw).symm (P612.diskChart w hw (v.chart (pt z))) = _ at h3
  rw [Homeomorph.symm_apply_apply] at h3
  show _ = value (v.chart (pt z))
  rw [h3]; rfl

/-- The half-plane without the point which goes to the mark. -/
def zeroOf (w : ℂ) (v : S44.Node) : ℂ := Function.invFunOn (localCoord v.chart) H w
def winOf (w : ℂ) (v : S44.Node) : Window := win (H \ {zeroOf w v})

theorem points_winOf (w : ℂ) (v : S44.Node) : points (winOf w v) = H \ {zeroOf w v} :=
  (QuantumZipper.isOpen_H.sdiff isClosed_singleton).interior_eq

theorem winOf_le (w : ℂ) (v : S44.Node) : winOf w v ≤ hWin := by
  intro z hz
  have h : z ∈ points (winOf w v) := hz
  rw [points_winOf] at h
  exact h.1

theorem gl_ne (hv : NodeData x v) {z : ℂ} (hz : z ∈ points (winOf w v)) :
    gl w hw v.chart z ≠ 0 := by
  rw [points_winOf] at hz
  intro h0
  have h := (gl_open (hw := hw) hv hz.1).2
  rw [h0, rootH_zero (P603.w_ne hw)] at h
  have h1 : w ∈ localCoord v.chart '' H := ⟨z, hz.1, h.symm⟩
  exact hz.2 (hv.ch.conf.inj hz.1 (Function.invFunOn_mem h1)
    (h.symm.trans (Function.invFunOn_eq h1).symm))

theorem winOf_edge (w : ℂ) (v : S44.Node) {I : Set ℝ} (hI : IsOpen I) : FlatEdge (winOf w v) I := by
  refine ⟨hI, fun r _ => ?_⟩
  rw [points_winOf]
  by_cases h : zeroOf w v = (r : ℂ)
  · refine ⟨1, one_pos, ?_⟩
    ext z
    constructor
    · exact fun hz => ⟨hz.2, hz.1.1⟩
    · refine fun hz => ⟨⟨hz.2, fun h' => ?_⟩, hz.1⟩
      have h2 : (0 : ℝ) < z.im := hz.2
      rw [mem_singleton_iff.1 h', h, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
  · refine ⟨dist (zeroOf w v) (r : ℂ), dist_pos.2 h, ?_⟩
    ext z
    constructor
    · exact fun hz => ⟨hz.2, hz.1.1⟩
    · refine fun hz => ⟨⟨hz.2, fun h' => ?_⟩, hz.1⟩
      have h2 := hz.1
      rw [mem_singleton_iff.1 h'] at h2
      exact lt_irrefl _ (Metric.mem_ball.1 h2)

theorem gl_diff (hv : NodeData x v) : DifferentiableOn ℂ (gl w hw v.chart) H := by
  have hd : DifferentiableOn ℂ (Lib.N34_5FinDsk.mob w) H :=
    fun z hz => (Lib.N34_5FinDsk.hasDeriv_mob hw (le_of_lt hz)).differentiableAt.differentiableWithinAt
  refine ((hd.comp hv.ch.conf.diff hv.ch.conf.maps).const_mul (P612.rootPhase w)).congr
    fun z hz => ?_
  have hm : localCoord v.chart z ∈ H := hv.ch.conf.maps hz
  have he : pt (localCoord v.chart z) = v.chart (pt z) := by
    refine P291.pt_value fun h => ?_
    have h1 : v.chart (pt z) ∈ half := hv.ch.maps (mem_image_of_mem _ hz)
    obtain ⟨u, -, hu⟩ := h1
    exact OnePoint.coe_ne_infty u (hu.trans h)
  apply OnePoint.coe_injective
  show pt (gl w hw v.chart z) = pt _
  rw [gl_pt hv (half_closed hz), ← he]
  exact Lib.N34_5Fin.rmob_pt hw (P612.rootPhase_ne hw) (le_of_lt hm)

theorem gl_inj (hv : NodeData x v) : InjOn (gl w hw v.chart) H := by
  intro z hz z' hz' he
  apply hv.ch.conf.inj hz hz'
  rw [← (gl_open (hw := hw) hv hz).2, ← (gl_open (hw := hw) hv hz').2, he]

theorem gl_conf (hv : NodeData x v) : Conf (gl w hw v.chart) (winOf w v) pWin := by
  have hs : points (winOf w v) ⊆ H := winOf_le w v
  refine ⟨(gl_diff hv).mono hs, (gl_inj hv).mono hs, fun z hz => ?_⟩
  rw [P603.mem_p]
  exact ⟨norm_pos_iff.2 (gl_ne hv hz), (gl_open hv (hs hz)).1⟩

/-- The disk field in the chart of a node is the field of the node. -/
theorem gl_field (hv : NodeData x v) :
    chg 2 (winOf w v) (gl w hw v.chart) (chg 2 pWin (rootH w) x.1) =
      restrictField (winOf w v) v.duo.1 := by
  have hs : points (winOf w v) ⊆ H := winOf_le w v
  rw [chg_comp 2 (P603.conf_rootH hw) (gl_conf hv), hv.ch.field,
    ← S13R3.chg_sub hv.ch.conf (winOf_le w v)]
  exact S03S2.chg_congr' 2 (fun z hz => (gl_open hv (hs hz)).2) x.1

theorem restrict_critical {h : HField} (H0 : P291.CG {0}ᶜ h) {W : Window} (hW : W ≤ hWin)
    {I : Set ℝ} (hI : FlatEdge W I) (hI0 : I ⊆ {0}ᶜ) :
    P291.CG I (restrictField W h) ∧
      S04.boundaryCritical W I (restrictField W h) = (P291.cr h).restrict I := by
  have hl := P62.Boundary.limit_restrict hW hI hI0 (H0.spec P291.flat.1) H0.event
  have hc := (P291.cg_chart P291.flat H0 (ψ := id) (V := W) (I := I) (g := id)
    ⟨S03S2.conf_incl hW, hI, fun r hr => ⟨hI0 hr, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩).1
  rw [S03S2.chg_incl 2 hW] at hc
  exact ⟨hc, P291.crit_eq hI.1 hl⟩

/-- **A flat side of a node.** Its length is the bank length of the node. -/
theorem exists_flat (hv : NodeData x v) {I : Set ℝ} (hI : IsOpen I) (hI0 : I ⊆ {0}ᶜ)
    {D : Set ℂ} (hD : ∀ z ∈ points (winOf w v), gl w hw v.chart z ∈ D)
    (hi : InjOn (gl w hw v.chart) (points (winOf w v) ∪ onLine I)) :
    ∃ u : FlatSide (chg 2 pWin (rootH w) x.1) D
        ((fun r : ℝ => gl w hw v.chart r) '' I),
      ∀ T, MeasurableSet T → u.length T =
        P291.unit * P291.cr v.duo.1 {r | r ∈ I ∧ gl w hw v.chart r ∈ T} := by
  have hs : points (winOf w v) ⊆ H := winOf_le w v
  have hc := restrict_critical hv.cg (winOf_le w v) (winOf_edge w v hI) hI0
  have hco : ContinuousOn (gl w hw v.chart) (points (winOf w v) ∪ onLine I) := by
    refine (gl_cont hv).mono ?_
    rintro z (hz | ⟨r, -, rfl⟩)
    · exact half_closed (hs hz)
    · exact line_closed r
  refine ⟨⟨winOf w v, I, winOf_edge w v hI, gl w hw v.chart, gl_conf hv, hD, hco, hi, rfl,
    by rw [gl_field hv]; exact hc.1⟩, fun T hT => ?_⟩
  change (ENNReal.ofReal (S04.boundaryScale 2) • (S04.boundaryCritical (winOf w v) I
    (chg 2 (winOf w v) (gl w hw v.chart) (chg 2 pWin (rootH w) x.1))).map
      fun r : ℝ => gl w hw v.chart r) T = _
  rw [gl_field hv, hc.2, Measure.smul_apply, smul_eq_mul]
  have hm : AEMeasurable (fun r : ℝ => gl w hw v.chart r) ((P291.cr v.duo.1).restrict I) :=
    ((hco.comp Complex.continuous_ofReal.continuousOn
      (show MapsTo Complex.ofReal I (points (winOf w v) ∪ onLine I) from
        fun r hr => Or.inr ⟨r, hr, rfl⟩)).aemeasurable hI.measurableSet)
  rw [Measure.map_apply_of_aemeasurable hm hT, Measure.restrict_apply' hI.measurableSet]
  congr 2
  ext r
  exact and_comm

theorem bank_meas (hv : NodeData x v) (t : Side) {O : Set ℝ} (hO : IsOpen O)
    {T : Set ℂ} (hT : MeasurableSet T) :
    MeasurableSet {r | r ∈ O ∧ gl w hw v.chart ((t.sign * r : ℝ) : ℂ) ∈ T} := by
  have hco : ContinuousOn (fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) O :=
    (gl_cont hv).comp (by fun_prop) fun r _ => line_closed _
  have h := hco.measurable_piecewise (s := O) (g := fun _ => (0 : ℂ)) continuousOn_const
    hO.measurableSet
  have h1 := hO.measurableSet.inter (h hT)
  refine (congrArg MeasurableSet (Set.ext fun r => ?_)).mp h1
  constructor
  · rintro ⟨h2, h3⟩
    rw [mem_preimage, piecewise_eq_of_mem _ _ _ h2] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h2, by rw [mem_preimage, piecewise_eq_of_mem _ _ _ h2]; exact h3⟩

/-- The same with a bank: `O` are distances from 0 on the bank `t`. -/
theorem exists_bank (hv : NodeData x v) (t : Side) {O : Set ℝ} (hO : IsOpen O)
    (hO0 : O ⊆ Ioi 0) {D : Set ℂ} (hD : ∀ z ∈ points (winOf w v), gl w hw v.chart z ∈ D)
    (hoff : ∀ z ∈ points (winOf w v), ∀ r ∈ O, gl w hw v.chart z ≠ gl w hw v.chart ((t.sign * r : ℝ) : ℂ))
    (hi : InjOn (fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) O) :
    ∃ u : FlatSide (chg 2 pWin (rootH w) x.1) D
        ((fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) '' O),
      ∀ T, MeasurableSet T → u.length T =
        S41.bank 2 v.duo.1 t {r | r ∈ O ∧ gl w hw v.chart ((t.sign * r : ℝ) : ℂ) ∈ T} := by
  have hs : points (winOf w v) ⊆ H := winOf_le w v
  have hI : IsOpen ((fun r => t.sign * r) '' O) := (P291.rf t).isOpenMap _ hO
  have hI0 : (fun r => t.sign * r) '' O ⊆ {0}ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact mul_ne_zero (P291.sgn_ne t) (ne_of_gt (hO0 hr))
  obtain ⟨u, hu⟩ := exists_flat (hw := hw) hv hI hI0 hD (by
    rintro z (hz | ⟨_, ⟨r, hr, rfl⟩, rfl⟩) z' (hz' | ⟨_, ⟨r', hr', rfl⟩, rfl⟩) he
    · exact gl_inj hv (hs hz) (hs hz') he
    · exact (hoff z hz r' hr' he).elim
    · exact (hoff z' hz' r hr he.symm).elim
    · rw [hi hr hr' he])
  have hA : (fun r : ℝ => gl w hw v.chart r) '' ((fun r => t.sign * r) '' O) =
      (fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) '' O := image_image _ _ _
  rw [← hA]
  refine ⟨u, fun T hT => ?_⟩
  have hm := bank_meas (hw := hw) hv t hO hT
  rw [hu T hT, P291.bank_apply _ _ (fun r hr => hO0 hr.1) hm]
  congr 2
  ext r
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, h⟩; exact ⟨r, ⟨hr, h⟩, rfl⟩
  · rintro ⟨r, ⟨hr, h⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, h⟩

end CriticalFK.P1047
