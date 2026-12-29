import CriticalFK.P2208Topo
import CriticalFK.P2206Disk
import CriticalFK.P2207Move
import CriticalFK.P465Same

/-! P2208, part 2: **the exploration up to the last return before u lies in what has been found up to u** (`Traced`): off its tours it is on the trunk, and a tour runs around a loop which is found when the
tour begins. So what is left in the disk is a relatively open and closed part of the complement of the exploration (`left_part`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2208
open S05 (completeAt duration parentTrace PinchDisk quantumClock)
open S07 P1862 P2207
open S10 (MarkSample heightGap childDomain cell fullLayer metLoops)
open P212 (Ctx geo)
open P2206 (Ix lp)

/-- The time of the exploration at which the route j has its trunk time u. -/
abbrev upTo (m : MarkSample) (c : ℝ) (h : Fld dWin) (j : ℕ) (u : ℝ≥0) : ℝ≥0 := completeAt 2 (sm m c h j).1 (sm m c h j).2 u
/-- The exploration up to the trunk time u. -/
abbrev past (m : MarkSample) (c : ℝ) (h : Fld dWin) (j : ℕ) (u : ℝ≥0) : Set ℂ := parentTrace (sm m c h j).1 (sm m c h j).2 '' Icc 0 (upTo m c h j u)

/-- **The path up to u lies in what has been found.** -/
def Traced (m : MarkSample) (c : ℝ) (h : Fld dWin) : Prop := ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < lf (sm m c h j) → past m c h j u ⊆ hullB (sm m c h j) u

/-- Off the tours the path is on the trunk. -/
theorem on_trunk {h : HField} {d : S05.MarkedD} {g : S05.Geometry} (S : P472.Smp h d g) {u r : ℝ≥0} (hu : (u : ℝ≥0∞) < duration 2 d g) (hr : r ≤ completeAt 2 d g u)
    (hn : ¬ S44.InTour g r) : ∃ t ≤ u, parentTrace d g r = parentTrace d g (completeAt 2 d g t) := by
  obtain ⟨t, h1, h2⟩ := S.th_onto (g.clock r)
  refine ⟨t, ?_, ?_⟩
  · by_contra k
    have h3 := S.th_strict hu h1 (not_le.1 k)
    dsimp only at h3
    rw [h2] at h3
    exact absurd (S.crit.tour.clock.2.1 hr) (not_le.2 h3)
  · rw [S.trunk_at h1, h2, P114.ma_trace S.marks S.crit.gen.tame, (S.crit.tour.off _ hn).1, S.crit.tour.trunk]

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- The start of a tour is not inside a tour. -/
theorem start_off (X : Ctx d c x y h) {j k : ℕ} {a b : ℝ≥0} (e : (geo c x (y j) h).excursion k = some (a, b)) : ¬ S44.InTour (geo c x (y j) h) a := by
  rintro ⟨k', a', b', e', h1, h2⟩
  obtain ⟨⟨l1, l2, -⟩, l3, i, hi, l4⟩ := (X.tour j).loop k a b e
  obtain ⟨⟨m1, m2, -⟩, m3, i', hi', m4⟩ := (X.tour j).loop k' a' b' e'
  set β := parentTrace ((d, x), y j) (geo c x (y j) h)
  have hii : i' = i := by
    by_contra q
    have q1 : β a ∈ frontier (points (cell dWin (fullLayer dWin c h) i')) := by rw [m4]; exact mem_image_of_mem _ ⟨h1.le, h2.le⟩
    have q2 : β a ∈ frontier (points (cell dWin (fullLayer dWin c h) i)) := by rw [l4]; exact mem_image_of_mem _ ⟨le_rfl, l1.le⟩
    exact disjoint_left.1 (X.loops.dis i' i hi'.1 hi.1 q) (frontier_subset_closure q1) (frontier_subset_closure q2)
  subst hii
  have h3 : β a' ∈ β '' Icc a b := by rw [← l4, m4]; exact mem_image_of_mem _ ⟨le_rfl, m1.le⟩
  have h4 : β a' = β a := by
    obtain ⟨s, hs, es⟩ := h3
    rcases hs.1.eq_or_lt with rfl | q1
    · exact es.symm
    rcases hs.2.eq_or_lt with rfl | q2
    · exact es.symm.trans l2.symm
    exact absurd (mem_image_of_mem β (show a' ∈ Icc 0 a from ⟨zero_le, h1.le⟩)) (disjoint_left.1 l3 ⟨s, ⟨q1, q2⟩, es⟩)
  exact disjoint_left.1 m3 (mem_image_of_mem β (show a ∈ Ioo a' b' from ⟨h1, h2⟩)) ⟨a', ⟨zero_le, le_rfl⟩, h4⟩

/-- **One good disk.** -/
theorem traced_of (X : Ctx d c x y h) (F : P1905.Fulls d c x y h) (hM : ∀ j, MatchedJumps (br (d, x, y) c h j)) : Traced (d, x, y) c h := by
  intro j u hu
  rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
  change parentTrace ((d, x), y j) (geo c x (y j) h) r ∈ _
  change r ≤ completeAt 2 ((d, x), y j) (geo c x (y j) h) u at hr
  obtain ⟨H, g, hg, E, -⟩ := F j
  have S := E.env.smp
  have hq : quantumClock 2 ((d, x), y j) (geo c x (y j) h) = quantumClock 2 ((d, x), y j) g := P2037.same_clock hg
  have hcomp : ∀ r, completeAt 2 ((d, x), y j) (geo c x (y j) h) r = completeAt 2 ((d, x), y j) g r := fun r => by unfold completeAt; rw [hq]
  have hlife : lf (sm (d, x, y) c h j) = duration 2 ((d, x), y j) g := by
    show (br (d, x, y) c h j).exploration.lifetime = _
    rw [P2206.offspring_same (d := d) hg]; rfl
  have hu' : (u : ℝ≥0∞) < duration 2 ((d, x), y j) g := by rw [← hlife]; exact hu
  have htour : ∀ s, S44.InTour (geo c x (y j) h) s ↔ S44.InTour g s := P465.inTour_congr hg.exc
  -- off the tours
  have base : ∀ s ≤ completeAt 2 ((d, x), y j) (geo c x (y j) h) u, ¬ S44.InTour (geo c x (y j) h) s →
      ∃ t ≤ u, parentTrace ((d, x), y j) (geo c x (y j) h) s = tr (sm (d, x, y) c h j) t := fun s hs hn => by
    obtain ⟨t, h1, h2⟩ := on_trunk S hu' (by rw [← hcomp]; exact hs) (fun k => hn ((htour s).2 k))
    refine ⟨t, h1, ?_⟩
    show _ = parentTrace ((d, x), y j) (geo c x (y j) h) (completeAt 2 ((d, x), y j) (geo c x (y j) h) t)
    rw [P1905.trace_same hg, h2, hcomp]
  by_cases ht : S44.InTour (geo c x (y j) h) r
  swap
  · obtain ⟨t, h1, h2⟩ := base r hr ht
    rw [h2]; exact mem_trunk h1
  obtain ⟨k, a, b, e, h1, h2⟩ := ht
  obtain ⟨⟨l1, -, -⟩, -, i, hi, l4⟩ := (X.tour j).loop k a b e
  have hin : ∀ s ∈ Icc a b, parentTrace ((d, x), y j) (geo c x (y j) h) s ∈ closure (lp c h i) := fun s hs =>
    frontier_subset_closure (by show _ ∈ frontier (points _); rw [l4]; exact mem_image_of_mem _ hs)
  obtain ⟨t, t1, t2⟩ := base a (h1.le.trans hr) (start_off X e)
  obtain ⟨n, ch, n1, n2, n3⟩ := P2206.met_born X hi
  obtain ⟨σ, s1, s2, s3⟩ := P2005.component_of (hM j) n1
  have hset : pc (sm (d, x, y) c h j) σ ch.time = lp c h i := by
    show P2037.pieceB (br (d, x, y) c h j) σ ch.time = _
    unfold P2037.pieceB
    rw [s2]; exact n2
  have hle : ch.time ≤ u := by
    by_contra q
    have := P2206.not_before X F n1 n3 (t1.trans_lt (not_le.1 q)) s1.2.1
    rw [n2] at this
    refine this ?_
    have h3 := hin a ⟨le_rfl, l1.le⟩
    rw [t2] at h3; exact h3
  refine mem_loop s1.1 hle (s3.1 n3) ?_
  show _ ∈ closure (pc (sm (d, x, y) c h j) σ ch.time)
  rw [hset]; exact hin r ⟨h1.le, h2.le⟩

/-- **Almost every fresh disk.** -/
theorem traced_ae (H : P2005.Inputs) : OnFresh Traced := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have q3 := P460.Q13_meet_of P201.U6_1a_new
  have := hP.1
  have := P475.level_prob (c * heightGap)
  have hfull := P1905.cuts_ae hL H.signed (R := fun p => ∃ H g, P114.Same p.2 g ∧ P472.Full4 H p.1 g ∧ Polarity (branchPath (cutReadout 2 (p.1, g))))
    (fun ρ hρ => by
      filter_upwards [P472.ae_full4 P1719.critMap P460.Q13_trunk_of q2 q3 H.cut.dense H.cut.clock H.meas H.law hρ, H.cut.clock ρ hρ] with p ⟨h, g, hs, E⟩ hc
      have e : cutReadout 2 p = cutReadout 2 (p.1, g) := P472.same_run hs
      have hP := hc.2.1
      rw [e] at hP
      exact ⟨h, g, hs, E, hP⟩) P hP c
  filter_upwards [fresh_ctx hL P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed H.line P1719.critMap H.signed P hP c, hfull, P2005.fan_ae H P hP c] with ⟨⟨d, x, y⟩, h⟩ ⟨X, _⟩ F hf
  exact traced_of X F hf.matched

/-! ### What is left is a part of the complement of the path -/

variable {p : CutSample}

theorem left_part (S : Sound p) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < lf p) (ht : parentTrace p.1 p.2 '' Icc 0 (completeAt 2 p.1 p.2 u) ⊆ hullB p u) :
    left p u ⊆ Metric.ball 0 1 \ parentTrace p.1 p.2 '' Icc 0 (completeAt 2 p.1 p.2 u) ∧
      IsOpen ((Metric.ball 0 1 \ parentTrace p.1 p.2 '' Icc 0 (completeAt 2 p.1 p.2 u)) \ left p u) := by
  set K := parentTrace p.1 p.2 '' Icc 0 (completeAt 2 p.1 p.2 u) with hK
  refine ⟨sdiff_subset_sdiff_right ht, ?_⟩
  have hKc : IsClosed K := P104.trace_closed S.good.tame _
  have e : (Metric.ball 0 1 \ K) \ left p u = (Metric.ball 0 1 \ K) ∩ ⋃ e ∈ {e : ℝ≥0 × S07.Side | 0 < e.1 ∧ e.1 ≤ u ∧ 0 < jp p e.2 e.1}, pc p e.2 e.1 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : z ∈ hullB p u := by by_contra k; exact h2 ⟨h1.1, k⟩
      refine ⟨h1, ?_⟩
      rcases h3 with ⟨v, hv, rfl⟩ | h3
      · exact absurd ⟨completeAt 2 p.1 p.2 v, ⟨zero_le, complete_mono hu hv⟩, rfl⟩ h1.2
      obtain ⟨⟨t, a⟩, ⟨g0, g1, g2⟩, g3⟩ := mem_iUnion₂.1 h3
      dsimp only at g0 g1 g2 g3
      refine mem_biUnion (x := (t, a)) ⟨g0, g1, g2⟩ ?_
      by_contra k
      obtain ⟨n, d, x, A⟩ := At.of_jump S (jump_of S g0 ((ENNReal.coe_le_coe.2 g1).trans_lt hu) g2.ne')
      have hx : x.time ≤ completeAt 2 p.1 p.2 u := by
        rw [← S.solid.back n x A.raw, A.clock]; exact complete_mono hu g1
      obtain ⟨-, m1, -⟩ := P149.rawCut_component_data A.raw
      have hcomp := P149.bornRegion_component m1
      rw [← P2037.time_eq A.raw, ← A.born] at hcomp
      have hfr : z ∈ frontier (pc p a t) := by rw [(A.isOpen S).frontier_eq]; exact ⟨g3, k⟩
      rcases P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous _ S.good.tame)) hcomp hfr with q | ⟨v, hv, rfl⟩
      · have := mem_ball_zero_iff.1 h1.1
        rw [mem_sphere_zero_iff_norm.1 q] at this; exact lt_irrefl _ this
      · exact h1.2 ⟨v, ⟨hv.1, hv.2.trans hx⟩, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨t, a⟩, ⟨g0, g1, g2⟩, g3⟩ := mem_iUnion₂.1 h2
      exact ⟨h1, fun k => k.2 (mem_loop g0 g1 g2 (subset_closure g3))⟩
  rw [e]
  refine (Metric.isOpen_ball.sdiff hKc).inter (isOpen_biUnion ?_)
  rintro ⟨t, a⟩ ⟨g0, g1, g2⟩
  obtain ⟨n, d, x, A⟩ := At.of_jump S (jump_of S g0 ((ENNReal.coe_le_coe.2 g1).trans_lt hu) (show jp p a t ≠ 0 from g2.ne'))
  exact A.isOpen S

end CriticalFK.P2208
#print axioms CriticalFK.P2208.traced_ae
#print axioms CriticalFK.P2208.left_part
