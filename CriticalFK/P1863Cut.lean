import CriticalFK.P472Source
import CriticalFK.P472Mixed
import CriticalFK.P468Offspring
import CriticalFK.P753Mix
import CriticalFK.P475Const
import CriticalFK.P467Len
import CriticalFK.P460Trunk
import CriticalFK.P463State

/-! P1863, part 2: what holds for almost every critical cut with a random split. A child is cut off at the point of the trace at its birth time;
it is not the whole disk; at time 0 the two sides are the two arcs between source and target. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open S05 (rawCut rationalPoint bornRegion birthTime parentTrace targetComponent complementAt)
open S07 (CutSample cutReadout branchPath)
open S44 (cutLaw cutMix SplitLaw critLaw)

/-- Length of the arc counterclockwise from x to y. -/
def arcLen (ν : Measure ℂ) (x y : ℂ) : ℝ := (S04.arcMeasure ν x y univ).toReal

/-- The place on the trace where the child number i is born. -/
def birthPoint (p : CutSample) (i : ℕ) : ℂ := parentTrace p.1 p.2 (birthTime p.1 p.2 (rationalPoint i)).toNNReal

structure GoodCut (p : CutSample) : Prop where
  point : ∀ i c, (cutReadout 2 p).exploration.offspring i = some c →
    (cutReadout 2 p).exploration.geometry.trunk c.time = birthPoint p i ∧
      c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧ c.chart '' Metric.ball 0 1 ≠ Metric.ball 0 1
  zero : (branchPath (cutReadout 2 p)).2.val 0 = (arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2)

variable {h : HField} {d : S05.MarkedD} {g : S05.Geometry}

theorem region_proper (hd : P112.Marks d) (hg : P106.Gen g) {i : ℕ} {x : S05.PinchDisk S05.D} (hx : rawCut 2 d g i = some x) :
    bornRegion d g (rationalPoint i) ⊆ Metric.ball 0 1 ∧ bornRegion d g (rationalPoint i) ≠ Metric.ball 0 1 := by
  obtain ⟨⟨-, -, hq, hne⟩, -, -⟩ := P100.raw_iff.1 hx
  have hsub : bornRegion d g (rationalPoint i) ⊆ complementAt d g (birthTime d g (rationalPoint i)).toNNReal := connectedComponentIn_subset _ _
  refine ⟨hsub.trans fun z hz => hz.1, fun he => hne ?_⟩
  obtain ⟨z, hz, e⟩ := (P112.target_spec hd hg.tame (birthTime d g (rationalPoint i)).toNNReal).1
  have hzb : z ∈ bornRegion d g (rationalPoint i) := by rw [he]; exact hz.1
  rw [e]
  exact connectedComponentIn_eq hzb

theorem point_of (S : P472.Smp h d g) (i : ℕ) (c : S05.PinchDisk S05.D) (hc : (cutReadout 2 (d, g)).exploration.offspring i = some c) :
    (cutReadout 2 (d, g)).exploration.geometry.trunk c.time = birthPoint (d, g) i ∧
      c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧ c.chart '' Metric.ball 0 1 ≠ Metric.ball 0 1 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g i).map (S05.pinchChild 2 d g) = some c from hc)
  have hb := S.back_at hx
  have ht : x.time = (birthTime d g (rationalPoint i)).toNNReal := by obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have him : (S05.pinchChild 2 d g x).chart '' Metric.ball 0 1 = bornRegion d g (rationalPoint i) :=
    P468.pinchRun_image S.marks S.crit.fair hc
  refine ⟨?_, him ▸ region_proper S.marks S.crit.gen hx⟩
  show parentTrace d g (S05.completeAt 2 d g (S05.quantumClock 2 d g x.time).toNNReal) = _
  rw [hb, ht]; rfl

theorem same_point {g' : S05.Geometry} (e : P114.Same g g') (i : ℕ) : birthPoint (d, g) i = birthPoint (d, g') i := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

theorem arc_len (ν : Measure ℂ) (x y : ℂ) : arcLen ν x y = (ν (S04.initialArc x (S04.turn x y))).toReal := by
  unfold arcLen S04.arcMeasure; rw [Measure.restrict_apply_univ]

/-- Both arcs from the fraction of the first one. -/
theorem arcs_of {ν : Measure ℂ} {s u : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y)
    (hu : S04.lengthTurn ν x y = u) : arcLen ν x y = s * u ∧ arcLen ν y x = s * (1 - u) := by
  have key : ∀ a b : ℂ, arcLen ν a b = s * S04.lengthTurn ν a b := fun a b => by
    rw [arc_len, P91.coord_eq hs H, P91.cdf]; field_simp
  have h0 : S04.lengthTurn ν x x = 0 := by
    have := P468.coord_change hs H (a := x) hx hx hx
    rw [this, sub_self, Int.fract_zero]
  have h1 := P468.coord_change hs H (a := x) hx hy hx
  rw [h0, hu, zero_sub] at h1
  have hm := P468.coord_mem hs H (a := x) hx y
  rw [hu] at hm
  have h2 : u ≠ 0 := fun e => by
    have h3 := P468.label_coord hs H (a := x) hx (x := y) hy
    have h4 := P468.label_coord hs H (a := x) hx (x := x) hx
    rw [hu, e] at h3; rw [h0] at h4
    exact hne (h4.symm.trans h3)
  refine ⟨by rw [key, hu], ?_⟩
  rw [key, h1]
  congr 1
  rw [Int.fract_neg (by rw [Int.fract_eq_self.2 hm]; exact h2), Int.fract_eq_self.2 hm]

theorem measurable_arcsD : Measurable fun d : S05.MarkedD => ((arcLen d.1.1.2.2 d.1.2 d.2, arcLen d.1.1.2.2 d.2 d.1.2) : ℝ × ℝ) := by
  have h1 : Measurable fun d : S05.MarkedD => d.1.1.2.2 := measurable_fst.fst.snd.snd
  exact ((P463.arc_meas.comp (h1.prodMk (measurable_fst.snd.prodMk measurable_snd))).ennreal_toReal).prodMk
    ((P463.arc_meas.comp (h1.prodMk (measurable_snd.prodMk measurable_fst.snd))).ennreal_toReal)

theorem measurable_arcs : Measurable fun p : CutSample => ((arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2) : ℝ × ℝ) :=
  measurable_arcsD.comp measurable_fst

/-- One split. -/
theorem zero_one (h5 : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z,
    (branchPath (cutReadout 2 p)).2.val 0 = (arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2) := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have hu : 0 < z.1 / S05.total z := div_pos hz.1 hs
  have hu1 : z.1 / S05.total z < 1 := (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)
  have e1 : S05.total z * (z.1 / S05.total z) = z.1 := mul_div_cancel₀ _ hs.ne'
  have e2 : S05.total z * (1 - z.1 / S05.total z) = z.2 := by rw [mul_sub, e1, mul_one]; show z.1 + z.2 - z.1 = z.2; ring
  obtain ⟨c1, c2, -⟩ := h5 (S05.total z) (z.1 / S05.total z) hs hu hu1
  rw [e1, e2, Prod.mk.eta] at c1 c2
  have h1 : ∀ᵐ p ∂cutLaw z, (branchPath (cutReadout 2 p)).2.val 0 = z := by
    have h : ∀ᵐ v ∂S07.cornerLaw z, v.2.val 0 = z := by
      filter_upwards [(P149.L5_1_of.2 _ hz).1.2.2.1] with v hv using hv.1
    rw [← c2.2.1] at h
    exact ae_of_ae_map (c1.2.1.comp_aemeasurable c1.1) h
  have h2 : ∀ᵐ d ∂S05.J 2 z, ((arcLen d.1.1.2.2 d.1.2 d.2, arcLen d.1.1.2.2 d.2 d.1.2) : ℝ × ℝ) = z := by
    refine P467.J_ae hz (measurableSet_eq_fun measurable_arcsD measurable_const) fun H x y _ hC hM hL => ?_
    obtain ⟨a, b⟩ := arcs_of hs hC hM.hx hM.hb hM.ne hL
    exact Prod.ext (a.trans e1) (b.trans e2)
  have := S44.critLaw_prob
  have h3 : ∀ᵐ p ∂cutLaw z, ((arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2) : ℝ × ℝ) = z :=
    Measure.quasiMeasurePreserving_fst.ae h2
  filter_upwards [h1, h3] with p a b using a.trans b.symm

theorem zero_mix (h5 : S44.P5_3) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ,
    (branchPath (cutReadout 2 p)).2.val 0 = (arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2) := by
  have hm : AEMeasurable (fun p => (branchPath (cutReadout 2 p)).2.val 0) (cutMix σ) := by
    have h1 := P753.cutMix_path_aemeasurable (P474.critMap_exists_of h5) hσ
    exact ((measurable_pi_apply (0 : ℝ≥0)).comp (measurable_subtype_coe.comp measurable_snd)).comp_aemeasurable h1
  have h1 := Measure.ae_ae_of_ae_bind S44.measurable_cutLaw.aemeasurable hm.ae_eq_mk
  have hS : MeasurableSet {p : CutSample | hm.mk _ p = (arcLen p.1.1.1.2.2 p.1.1.2 p.1.2, arcLen p.1.1.1.2.2 p.1.2 p.1.1.2)} :=
    measurableSet_eq_fun hm.measurable_mk measurable_arcs
  have h2 := P229.ae_bind S44.measurable_cutLaw.aemeasurable hS (by
    filter_upwards [h1, hσ.2] with z a hz
    filter_upwards [a, zero_one h5 hz] with p b c
    show hm.mk _ p = _
    rw [← b]; exact c)
  filter_upwards [hm.ae_eq_mk, show ∀ᵐ p ∂cutMix σ, p ∈ _ from h2] with p a b
  rw [a]; exact b

theorem ae_goodCut (h5 : S44.P5_3) (hl : S44.Q13_loops) (hm : S44.Q13_meet) (hd : S44.Q13_dense) (hc : S44.Q17_clock)
    {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ, GoodCut p := by
  filter_upwards [P472.ae_smp (P474.critMap_exists_of h5) P460.Q13_trunk_of hl hm hd hc hσ, zero_mix h5 hσ] with p ⟨h, g₀, S, e⟩ hz
  refine ⟨fun i c hc => ?_, hz⟩
  have e1 : cutReadout 2 p = cutReadout 2 (p.1, g₀) := P472.same_run e
  rw [e1] at hc ⊢
  have := point_of S i c hc
  rwa [← same_point e i] at this

end CriticalFK.P1863
