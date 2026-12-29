import CriticalFK.P1943Comp
import CriticalFK.P471ClockContinuous
import CriticalFK.P980Final
import CriticalFK.P981Final
import CriticalFK.P982
import CriticalFK.P983Final
import CriticalFK.P1068Inj

/-! P1943: **the fork on one sample.** A branch whose target is cut off by the reference branch at a negative jump is, after that jump, the branch of the
cut disk in the same field; before it the increments agree. The proof of `S44.R_fork` (P933, P980, P981, P983 and their pieces) for one good
sample, so that target and height may depend on the sample; and with trunk and pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 P933 P980 S05 S07
open P231 (GoodNode)

/-- A branch with regular loops at the ends. -/
structure Node (d : MarkedD) (J : Fld dWin) : Prop where
  good : GoodNode 0 d J
  ends : P470.Ends (S44.geo 0 d.1.2 d.2 J)

/-- A branch with regular clock. -/
structure Aim (d : MarkedD) (J : Fld dWin) : Prop extends Node d J where
  timed : Timed (S44.branchInField d 0 J)
  clock : IntrinsicClock (branchPath (S44.branchInField d 0 J))

/-- The reference branch. -/
structure Base (z : ℝ × ℝ) (w : P474.FieldInput) : Prop extends Aim w.1 w.2 where
  parent : P228.Parent w.1 z
  labels : S09.LabelInput (S44.branchInField w.1 0 w.2)
  jumps : JumpGeometry (S44.branchInField w.1 0 w.2)
  start : (branchPath (S44.branchInField w.1 0 w.2)).2.val 0 = z

variable {z : Split} {a : S07.Side} {u : ℝ} {w : P474.FieldInput} {t : ℝ≥0}

/-- What is assumed at the crossing. -/
structure Cross (z : Split) (a : S07.Side) (u : ℝ) (w : P474.FieldInput) (t : ℝ≥0) : Prop where
  base : Base z w
  aim : Aim (redirectDisk z a u w) w.2
  pos : 0 < u
  lt : u < coordinate a z
  fork : P474.ForkAtMarks 0 (w.1.1.2, w.1.2, (redirectDisk z a u w).2) w.2
  compat : CompatibleBranches (S44.branchInField w.1 0 w.2) (S44.branchInField (redirectDisk z a u w) 0 w.2)
  cross : Crossing (P474.inputPath 0 w) a u t
  child : ∀ ch, jumpComponent (S44.branchInField w.1 0 w.2) t a = some ch → Node (childDisk 0 a u w t ch) (childField w ch) ∧
    ∃ r, (branchPath (S44.branchInField (childDisk 0 a u w t ch) 0 (childField w ch))).2.val r ≠ 0

theorem Aim.late {d : MarkedD} {J : Fld dWin} (h : Aim d J) : P230.Late d (S44.geo 0 d.1.2 d.2 J) :=
  P230.late_of h.good.marks h.good.sound.fin.fair h.good.matched h.timed.2.2 h.timed.1.1 h.timed.1.2.1 h.timed.2.1

theorem Node.live {d : MarkedD} {J : Fld dWin} (h : CornerRegular (branchPath (S44.branchInField d 0 J))) :
    ∃ r, (lengthReadout 2 d (S44.geo 0 d.1.2 d.2 J)).val r ≠ 0 := by
  refine ⟨0, fun he => ?_⟩
  have hp := h.2.2.2.1 0 (by simpa using h.1)
  change (lengthReadout 2 d (S44.geo 0 d.1.2 d.2 J)).val 0 ∈ F04.positiveQuadrant at hp
  rw [he] at hp
  exact (lt_irrefl (0 : ℝ)) hp.1

theorem forkData_of (H : Cross z a u w t) : Nonempty (ForkData z 0 a u w t) := by
  have hg := H.base.good
  have hs := H.base.labels
  obtain ⟨R⟩ := crossingChild_exists hg.matched H.cross
  have hinit : sidePath (P474.inputPath 0 w) a 0 = coordinate a z := by
    show coordinate a ((branchPath (S44.branchInField w.1 0 w.2)).2.val 0) = _
    rw [H.base.start]
  have he := P1067.contact H.pos H.lt hs.1 hinit hs.2.1 H.cross R
  have hl := label_of_contact H.base.parent R H.cross he
  have S : ForkSetup z 0 a u w := ⟨hg.marks, hg.sound.fin.fair, H.aim.good.marks, H.aim.good.sound.fin.fair, hg.matched, H.fork⟩
  have hG : P228.CircleGood (R.ch.disk.1.2.2 : Measure ℂ) := by
    obtain ⟨l, -, h⟩ := (H.child R.ch R.selected).1.good.len
    exact P228.circleGood_of_length h
  have hi := P1068.chart_injOn hg.marks hg.sound.fin.fair R.offspring (H.base.jumps _ _ R.offspring).1 hG
  obtain ⟨C⟩ := continuation_of R S hl (preimage_of_injective R S hl hi)
  exact forkData_of_continuation R hl C

section
variable (H : Cross z a u w t) (D : ForkData z 0 a u w t)
include H

theorem par_of : P470.Par D.ch.chart (fun s => D.rate * (s - D.start)) (redirectDisk z a u w) (childDisk 0 a u w t D.ch)
    (redirectGeometry z 0 a u w) (childGeometry 0 a u w t D.ch) D.start ⊤ ⊤ :=
  P1030.fork_par D H.base.good.marks H.base.good.sound.fin H.aim.good.marks H.aim.good.sound.fin (H.child _ D.selected).1.good.sound.fin

omit H in
theorem not_tour : ¬ S44.InTour (redirectGeometry z 0 a u w) D.start := by
  have h := D.tours 0
  rw [add_zero, mul_zero] at h
  rw [h]
  rintro ⟨j, p, q, -, h1, -⟩
  exact absurd h1 (not_lt.2 zero_le)

/-- Sizes of corresponding cuts. -/
theorem size_link {n m : ℕ} (hn : n ∈ P230.posi (redirectDisk z a u w) (redirectGeometry z 0 a u w))
    (ht : D.start < P230.rawT (redirectDisk z a u w) (redirectGeometry z 0 a u w) n) (hR : P981.RegionMatch D n m)
    (hm : m ∈ P230.posi (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch)) :
    P230.size (redirectDisk z a u w) (redirectGeometry z 0 a u w) n = P230.size (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) m := by
  have P := par_of H D
  obtain ⟨x, hx, -⟩ := hn
  obtain ⟨y, hy, -⟩ := hm
  obtain ⟨-, x1, -⟩ := P230.raw_fields hx
  obtain ⟨n', y', hy', -, -, e, θ, -, hθ, -⟩ := P.partner hx (by rw [x1]; exact ht) ENNReal.coe_lt_top
  have hk := (H.child _ D.selected).1.good.sound
  have sub : ∀ p q : ℕ, D.ch.chart '' bornRegion (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (rationalPoint p) =
      D.ch.chart '' bornRegion (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (rationalPoint q) →
        bornRegion (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (rationalPoint p) ⊆
          bornRegion (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (rationalPoint q) := by
    intro p q e v hv
    obtain ⟨v', hv', e'⟩ := e.subset (mem_image_of_mem D.ch.chart hv)
    rwa [P.injD (P100.region_sub _ _ _ hv) (P100.mem_D.1 (P100.region_sub _ _ _ hv')).le e'.symm]
  have e2 := e.symm.trans hR
  have hnm : n' = m := P100.raw_index hy' hy (Subset.antisymm (sub _ _ e2) (sub _ _ e2.symm))
  subst hnm
  obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
  have k := (H.aim.good.sound.cuts n x hx).mass (hk.cuts n' y' hy') hθ
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hy
  exact congrArg ENNReal.toReal k

theorem clocks_of : ForkClocks D := by
  have hb := H.base.good
  have ha := H.aim.good
  have hC : P981.ClockControl (redirectDisk z a u w) (redirectGeometry z 0 a u w) := P981.control_of _ _ ha.matched H.aim.clock H.aim.late
  have hs := P1029.fork_start D H.cross.1.1 hb.marks hb.sound.fin.fair H.base.ends ha.marks ha.sound.fin.fair.1 H.aim.ends
  refine P981.forkClocks_of_counts D hC hs fun s ε => ?_
  obtain ⟨ψ, h1, h2⟩ := P1030.match_of D hb.marks hb.sound.fin ha.marks ha.sound.fin H.aim.ends (H.child _ D.selected).1.good.sound.fin
    (H.child _ D.selected).1.ends s
  exact P981.counts_of_bijection h1 (fun n hn => size_link H D hn.1 hn.2.1 (h2 n hn) (h1.mapsTo hn).1) ε

/-- The path after the jump. -/
theorem tail_of (r : ℝ≥0) : (redirected z 0 a u w).2.val (t + r) =
    (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))).2.val r := by
  have K := clocks_of H D
  have P := par_of H D
  have hk := (H.child _ D.selected)
  have hr := P983.raw_of_ne (Node.live H.aim.timed.1)
  have back : Measure.QuasiMeasurePreserving (fun x : ℝ => x - (t : ℝ)) volume volume := (measurePreserving_sub_right volume (t : ℝ)).quasiMeasurePreserving
  have hc := back.ae (P983.raw_of_ne hk.2)
  have hi := back.ae hk.1.good.sound.post
  have key : ∀ᵐ x : ℝ, t < x.toNNReal → (redirected z 0 a u w).2.val x.toNNReal =
      (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))).2.val (x.toNNReal - t) := by
    filter_upwards [hr, hc, hi, H.aim.good.sound.post] with x x1 x2 x3 x4 hx
    have hx0 : 0 < x := Real.toNNReal_pos.1 (zero_le.trans_lt hx)
    have e1 : (x - (t : ℝ)).toNNReal = x.toNNReal - t := by
      rw [NNReal.sub_def, Real.coe_toNNReal _ hx0.le]
    set s := x.toNNReal - t with hs
    have hs0 : 0 < s := tsub_pos_of_lt hx
    have e2 : t + s = x.toNNReal := add_tsub_cancel_of_le hx.le
    have hxt : 0 < x - (t : ℝ) := Real.toNNReal_pos.1 (by rw [e1]; exact hs0)
    rw [e1] at x2 x3
    refine (x1 hx0).trans (Eq.trans ?_ (x2 hxt).symm)
    rw [← e2]
    refine P983.raw_tail_of_states D K hs0 (fun hl => ?_) fun hl => ⟨?_, x3 hxt hl⟩
    · have h5 := P1043.state_link P D.label (s := D.start + completeAt 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) s / D.rate)
        (le_add_of_nonneg_right zero_le) ENNReal.coe_lt_top
      simp only [add_tsub_cancel_left, mul_div_cancel₀ _ D.rate_pos.ne'] at h5
      exact h5
    · have h6 := x4 hx0 (by
        rw [← e2]; refine (P983.duration_tail D K).ge.trans_lt' ?_
        rw [ENNReal.coe_add]; exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2 hl)
      rw [← e2] at h6
      unfold P983.parentState
      rw [← P983.complete_tail D K hs0 hl]
      exact h6
  have := tail_of_ae key (t + r) (le_add_of_nonneg_right zero_le)
  rwa [add_tsub_cancel_left] at this

include D in
theorem prefix_of : ∀ r < t, (redirected z 0 a u w).2.val r - (redirected z 0 a u w).2.val 0 =
    (P474.inputPath 0 w).2.val r - (P474.inputPath 0 w).2.val 0 := by
  intro r hr
  have hb := H.base.good
  have hcl := P471.clock_continuous hb.matched H.base.clock H.base.late
  have hU := P982.fork_unseparated D hb.marks hb.sound.fin.fair H.aim.good.marks H.aim.good.sound.fin.fair.1 H.cross hcl hr
  exact ((H.compat rfl rfl r ((ENNReal.coe_lt_coe.2 hr).trans H.cross.1.2.1) hU).1 r le_rfl).2.symm

theorem life_of : (branchPath (S44.branchInField (redirectDisk z a u w) 0 w.2)).1 =
    t + (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))).1 :=
  P983.duration_tail D (clocks_of H D)

theorem trunk_of {s : ℝ≥0} (hs : 0 < s) (hl : (s : ℝ≥0∞) < (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))).1) :
    (S44.branchInField (redirectDisk z a u w) 0 w.2).exploration.geometry.trunk (t + s) =
      D.ch.chart ((S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch)).exploration.geometry.trunk s) := by
  show parentTrace (redirectDisk z a u w) (redirectGeometry z 0 a u w) (completeAt 2 (redirectDisk z a u w) (redirectGeometry z 0 a u w) (t + s)) =
    D.ch.chart (parentTrace (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (completeAt 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) s))
  rw [P983.complete_tail D (clocks_of H D) hs hl, D.trace, mul_div_cancel₀ _ D.rate_pos.ne']

/-- **The fork on one sample.** -/
theorem follows_of : Follows 1 (ForkData.ch D).chart id t (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))
    (S44.branchInField (redirectDisk z a u w) 0 w.2) := by
  have hk := (H.child _ D.selected)
  have K := clocks_of H D
  have P := par_of H D
  have hside : ∀ b s, sidePath (branchPath (S44.branchInField (redirectDisk z a u w) 0 w.2)) b (t + s) =
      sidePath (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))) b s := fun b s => congrArg (coordinate b) (tail_of H D s)
  refine ⟨?_, fun b s => ?_, fun s b hj => ?_, fun s b c hj hc => ?_⟩
  · rw [ENNReal.ofReal_one, one_mul]; exact life_of H D
  · rw [Real.toNNReal_one, one_mul, one_mul]; exact hside b s
  · rw [Real.toNNReal_one, one_mul]; exact trunk_of H D hj.1 hj.2.1
  · rw [Real.toNNReal_one, one_mul]
    obtain ⟨n', h1, h2, h3⟩ := component_spec hc
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) n').map
      (pinchChild 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch)) = some c from h1)
    obtain ⟨n, x, hx, a1, -, a3, a4⟩ := P.onto_cut hy ENNReal.coe_lt_top
    have hoff : (S44.branchInField (redirectDisk z a u w) 0 w.2).exploration.offspring n =
        some (pinchChild 2 (redirectDisk z a u w) (redirectGeometry z 0 a u w) x) := by
      show (rawCut 2 (redirectDisk z a u w) (redirectGeometry z 0 a u w) n).map _ = _
      rw [hx]; rfl
    have hq : (0 : ℝ) < quantumClock 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) y.time :=
      Real.toNNReal_pos.1 (by
        have h : (quantumClock 2 (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) y.time).toNNReal = s := h2
        rw [h]; exact hj.1)
    have htime : (pinchChild 2 (redirectDisk z a u w) (redirectGeometry z 0 a u w) x).time = t + s := by
      show (quantumClock 2 (redirectDisk z a u w) (redirectGeometry z 0 a u w) x.time).toNNReal = _
      have e := K.tail (x.time - D.start)
      rw [add_tsub_cancel_of_le a1.le] at e
      have a3' : D.rate * (x.time - D.start) = y.time := a3
      rw [e, a3', Real.toNNReal_add t.coe_nonneg hq.le, Real.toNNReal_coe]
      exact congrArg (t + ·) h2
    -- the side
    obtain ⟨b', e1, e2, -, -⟩ := H.aim.good.matched.1 n _ hoff
    have hbb : b' = b := by
      rw [htime] at e2
      have hj' : sideJump (branchPath (S44.branchInField (redirectDisk z a u w) 0 w.2)) b (t + s) ≠ 0 := by
        have e3 : sideJump (branchPath (S44.branchInField (redirectDisk z a u w) 0 w.2)) b (t + s) =
            sideJump (branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch))) b s := by
          have := jump_move (r := 1) (t := t) one_pos (a := b)
            (v := branchPath (S44.branchInField (childDisk 0 a u w t D.ch) 0 (childField w D.ch)))
            (v' := branchPath (S44.branchInField (redirectDisk z a u w) 0 w.2)) (fun s => by
              rw [Real.toNNReal_one, one_mul, one_mul]; exact hside b s) hj.1
          rwa [Real.toNNReal_one, one_mul, one_mul] at this
        rw [e3]; exact hj.2.2
      have h7 := H.aim.timed.1.2.2.2.2.2.2 (t + s)
      cases b' <;> cases b
      · rfl
      · exact (h7.elim (fun h => e2.2.2 h) fun h => hj' h).elim
      · exact (h7.elim (fun h => hj' h) fun h => e2.2.2 h).elim
      · rfl
    subst hbb
    have hcomp := P474.jumpComponent_of_offspring H.aim.good.matched hoff e1.symm
    rw [htime] at hcomp
    refine ⟨_, hcomp, ball_sub (chart_ball hk.1.good hc).1, ball_sub (chart_ball H.aim.good hcomp).1, ?_⟩
    have g1 : x.chart '' Metric.ball 0 1 = bornRegion (redirectDisk z a u w) (redirectGeometry z 0 a u w) (rationalPoint n) := by
      obtain ⟨k, -, rfl⟩ := P100.raw_iff.1 hx
      exact (k.chart H.aim.good.marks H.aim.good.sound.fin.fair).bij.image_eq
    have g2 : y.chart '' Metric.ball 0 1 = bornRegion (childDisk 0 a u w t D.ch) (childGeometry 0 a u w t D.ch) (rationalPoint n') := by
      obtain ⟨k, -, rfl⟩ := P100.raw_iff.1 hy
      exact (k.chart hk.1.good.marks hk.1.good.sound.fin.fair).bij.image_eq
    rw [image_id]
    show x.chart '' Metric.ball 0 1 = D.ch.chart '' (y.chart '' Metric.ball 0 1)
    rw [g1, g2, a4]

end

end CriticalFK.P1943
