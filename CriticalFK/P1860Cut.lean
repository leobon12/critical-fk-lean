import CriticalFK.P1860Law
import CriticalFK.P472Source
import CriticalFK.P472Mixed
import CriticalFK.P753Mix
import CriticalFK.P475Const
import CriticalFK.P467Len
import CriticalFK.P460Trunk
import CriticalFK.P460LoopsMain
import CriticalFK.P460Meet
import CriticalFK.P201Loops
import CriticalFK.P463State
import CriticalFK.P468Offspring

/-! P1860, part 2: four properties of almost every critical cut, and of every branch of an exploration: at time 0 the two sides are the two arcs
between source and target; the life time is finite and positive; the trunk ends at the target; a disk which is cut off has the trunk at this
time on its boundary. (The two lemmas on time 0 follow `P1863Cut`, which was not finished when this was written.) -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 S11
open S05 (rawCut rationalPoint birthTime parentTrace)
open S07 (CutSample cutReadout branchPath)
open S44 (cutLaw cutMix SplitLaw critLaw)

/-! ### The arcs -/

theorem arc_eq (ν : Measure ℂ) (x y : ℂ) : arc ν x y = (ν (S04.initialArc x (S04.turn x y))).toReal := by
  unfold arc S04.arcMeasure; rw [Measure.restrict_apply_univ]

theorem arc_turn {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) (a b : ℂ) : arc ν a b = s * S04.lengthTurn ν a b := by
  rw [arc_eq, P91.coord_eq hs H, P91.cdf]; field_simp

theorem turn_self {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) {x : ℂ} (hx : ‖x‖ = 1) : S04.lengthTurn ν x x = 0 := by
  rw [P468.coord_change hs H (a := x) hx hx hx, sub_self, Int.fract_zero]

/-- Both arcs from the fraction of the first one. -/
theorem arcs_of {ν : Measure ℂ} {s u : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y)
    (hu : S04.lengthTurn ν x y = u) : arc ν x y = s * u ∧ arc ν y x = s * (1 - u) := by
  have h0 := turn_self hs H hx
  have h1 := P468.coord_change hs H (a := x) hx hy hx
  rw [h0, hu, zero_sub] at h1
  have hm := P468.coord_mem hs H (a := x) hx y
  rw [hu] at hm
  have h2 : u ≠ 0 := fun e => by
    have h3 := P468.label_coord hs H (a := x) hx (x := y) hy
    have h4 := P468.label_coord hs H (a := x) hx (x := x) hx
    rw [hu, e] at h3; rw [h0] at h4
    exact hne (h4.symm.trans h3)
  refine ⟨by rw [arc_turn hs H, hu], ?_⟩
  rw [arc_turn hs H, h1]
  congr 1
  rw [Int.fract_neg (by rw [Int.fract_eq_self.2 hm]; exact h2), Int.fract_eq_self.2 hm]

/-- The two arcs between source and target. -/
def sides (d : S05.MarkedD) : ℝ × ℝ := (arc d.1.1.2.2 d.1.2 d.2, arc d.1.1.2.2 d.2 d.1.2)

theorem sides_measurable : Measurable sides := by
  have h1 : Measurable fun d : S05.MarkedD => d.1.1.2.2 := measurable_fst.fst.snd.snd
  exact ((P463.arc_meas.comp (h1.prodMk (measurable_fst.snd.prodMk measurable_snd))).ennreal_toReal).prodMk
    ((P463.arc_meas.comp (h1.prodMk (measurable_snd.prodMk measurable_fst.snd))).ennreal_toReal)

theorem zero_one (h5 : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z,
    (branchPath (cutReadout 2 p)).2.val 0 = sides p.1 := by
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
  have h2 : ∀ᵐ d ∂S05.J 2 z, sides d = z := by
    refine P467.J_ae hz (measurableSet_eq_fun sides_measurable measurable_const) fun H x y _ hC hM hL => ?_
    obtain ⟨a, b⟩ := arcs_of hs hC hM.hx hM.hb hM.ne hL
    exact Prod.ext (a.trans e1) (b.trans e2)
  have := S44.critLaw_prob
  have h3 : ∀ᵐ p ∂cutLaw z, sides p.1 = z := Measure.quasiMeasurePreserving_fst.ae h2
  filter_upwards [h1, h3] with p a b using a.trans b.symm

theorem zero_mix (h5 : S44.P5_3) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ,
    (branchPath (cutReadout 2 p)).2.val 0 = sides p.1 := by
  have hm : AEMeasurable (fun p => (branchPath (cutReadout 2 p)).2.val 0) (cutMix σ) := by
    have h1 := P753.cutMix_path_aemeasurable (P474.critMap_exists_of h5) hσ
    exact ((measurable_pi_apply (0 : ℝ≥0)).comp (measurable_subtype_coe.comp measurable_snd)).comp_aemeasurable h1
  have h1 := Measure.ae_ae_of_ae_bind S44.measurable_cutLaw.aemeasurable hm.ae_eq_mk
  have hS : MeasurableSet {p : CutSample | hm.mk _ p = sides p.1} := measurableSet_eq_fun hm.measurable_mk (sides_measurable.comp measurable_fst)
  have h2 := P229.ae_bind S44.measurable_cutLaw.aemeasurable hS (by
    filter_upwards [h1, hσ.2] with z a hz
    filter_upwards [a, zero_one h5 hz] with p b c
    show hm.mk _ p = _
    rw [← b]; exact c)
  filter_upwards [hm.ae_eq_mk, show ∀ᵐ p ∂cutMix σ, p ∈ _ from h2] with p a b
  rw [a]; exact b

/-! ### The boundary point of a disk which is cut off -/

/-- What is used of a branch, without lengths of arcs. -/
structure NiceRun (B : S07.CriticalBranch) : Prop where
  born : 0 < B.exploration.lifetime
  dies : B.exploration.lifetime < ⊤
  nonneg : ∀ a t, 0 ≤ S07.sidePath (branchPath B) a t
  single : ∀ t, S07.sideJump (branchPath B) .left t = 0 ∨ S07.sideJump (branchPath B) .right t = 0
  trunk : S07.CompletedSimpleTrunk B
  root : ∀ i c, B.exploration.offspring i = some c → B.exploration.geometry.trunk c.time ∈ closure (c.chart '' Metric.ball 0 1)

theorem root_of {h : HField} {d : S05.MarkedD} {g : S05.Geometry} (S : P472.Smp h d g) (i : ℕ) (c : S05.PinchDisk S05.D)
    (hc : (cutReadout 2 (d, g)).exploration.offspring i = some c) :
    (cutReadout 2 (d, g)).exploration.geometry.trunk c.time ∈ closure (c.chart '' Metric.ball 0 1) := by
  have hC := P147.child_chart S.marks S.crit.gen.tame S.crit.gen.full0 hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g i).map (S05.pinchChild 2 d g) = some c from hc)
  have hb := S.back_at hx
  obtain ⟨-, -, h3, h4⟩ := P112.pinch_run S.marks S.crit.gen.tame S.crit.gen.full0 hx
  have e : (cutReadout 2 (d, g)).exploration.geometry.trunk (S05.pinchChild 2 d g x).time = x.root := by
    show parentTrace d g (S05.completeAt 2 d g (S05.quantumClock 2 d g x.time).toNNReal) = _
    rw [hb]
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  rw [e, ← h4]
  have hy : S05.incomingPrime d g x ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_eq h3)
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hy
  have hcont : ContinuousOn x.chart (closure (Metric.ball (0 : ℂ) 1)) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hC.cont
  exact hcont.image_closure (mem_image_of_mem _ hy)

/-- The named statements on critical cuts which are used. -/
structure CutInputs : Prop where
  h53 : S07.P5_3
  h53' : S44.P5_3
  h57 : S07.P5_7_repaired
  mixed : S44.P5_3_mixed
  dense : S44.Q13_dense
  clock : S44.Q17_clock

theorem ae_run (H : CutInputs) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ,
    NiceRun (cutReadout 2 p) ∧ (branchPath (cutReadout 2 p)).2.val 0 = sides p.1 := by
  filter_upwards [P472.ae_smp (P474.critMap_exists_of H.h53') P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
      (P460.Q13_meet_of P201.U6_1a_new) H.dense H.clock hσ,
    zero_mix H.h53' hσ, H.mixed σ hσ] with p ⟨h, g₀, S, e⟩ hz hm
  have e1 : cutReadout 2 p = cutReadout 2 (p.1, g₀) := P472.same_run e
  refine ⟨⟨?_, ?_, fun a t => ?_, by rw [e1]; exact S.corner.2.2.2.2.2.2, hm.2.2.1, fun i c hc => ?_⟩, hz⟩
  · rw [e1]; exact S.corner.1
  · rw [e1]; exact S.corner.2.1
  · rw [e1]
    by_cases ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (p.1, g₀))).1
    · have := S.corner.2.2.2.1 t ht
      cases a
      exacts [this.1.le, this.2.le]
    · have := S.corner.2.2.2.2.2.1 t (not_lt.1 ht)
      cases a
      · exact (congrArg Prod.fst this).ge
      · exact (congrArg Prod.snd this).ge
  · rw [e1] at hc ⊢; exact root_of S i c hc

/-! ### Every branch of an exploration -/

/-- The laws of the splits of the unit disk. -/
def unitSplit : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (1 * t, 1 * (1 - t))

theorem unitSplit_law : SplitLaw unitSplit := by
  have hm : Measurable fun t : ℝ => ((1 * t, 1 * (1 - t)) : ℝ × ℝ) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 P229.unit_prob, ?_⟩
  refine (ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const measurable_fst |>.inter
    (measurableSet_lt measurable_const measurable_snd))).2 ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
  exact ⟨by simpa using ht.1, by simpa using ht.2⟩

/-- The root cut of `P229` is a mixture of critical cuts. -/
theorem split_mix : P229.splitParent.prod critLaw = cutMix unitSplit := by
  have h44 := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  have := P229.K_one h44
  have := S44.critLaw_prob
  have hf : IsProbabilityMeasure P229.splitParent := (Measure.isProbabilityMeasure_map_iff P229.measurable_fresh.aemeasurable).2 inferInstance
  have hm : Measurable fun t : ℝ => ((1 * t, 1 * (1 - t)) : ℝ × ℝ) := by fun_prop
  have hJ : ∀ t : ℝ, S05.J 2 (1 * t, 1 * (1 - t)) = (S05.K 2 1).map fun d => S07.freshMarked d t := fun t => by
    have h3 : S05.total (1 * t, 1 * (1 - t)) = 1 := by unfold S05.total; ring
    show S04.prescribedTargetLaw 2 (S05.total (1 * t, 1 * (1 - t))) (1 * t / S05.total (1 * t, 1 * (1 - t))) = _
    rw [h3, div_one, one_mul]
    rfl
  ext S hS
  unfold S44.cutMix unitSplit
  rw [Measure.bind_apply hS S44.measurable_cutLaw.aemeasurable, lintegral_map (show Measurable fun z => cutLaw z S from (Measure.measurable_coe hS).comp S44.measurable_cutLaw) hm,
    Measure.prod_apply hS]
  unfold P229.splitParent
  have hk : Measurable fun a : S05.D × ℝ => critLaw (Prod.mk (S07.freshMarked a.1 a.2) ⁻¹' S) :=
    (measurable_measure_prodMk_left hS).comp P229.measurable_fresh
  rw [lintegral_map (measurable_measure_prodMk_left hS) P229.measurable_fresh, lintegral_prod_symm _ hk.aemeasurable]
  refine lintegral_congr fun t => ?_
  show _ = ((S05.J 2 (1 * t, 1 * (1 - t))).prod critLaw) S
  have hg : Measurable fun d : S05.D => S07.freshMarked d t := P229.measurable_fresh.comp (measurable_id.prodMk measurable_const)
  have : IsProbabilityMeasure ((S05.K 2 1).map fun d => S07.freshMarked d t) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  rw [hJ, Measure.prod_apply hS, lintegral_map (measurable_measure_prodMk_left hS) hg]

end CriticalFK.P1860
