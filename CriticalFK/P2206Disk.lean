import CriticalFK.P2206Small
import CriticalFK.P2005Law
import CriticalFK.P2037Solid

/-! P2206, part 2: **the loops of one fresh disk** (`Loopy`, `loopy_ae`). A piece of a positive jump is a cell of the full layer, the same for all targets; the trunk to a target enters no cell, and if it touches the rim of
one, then this cell is a piece of this branch, and it is touched first at the time of the jump. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2206
open P211 P212 P1862 S07
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

/-- The cell number i of the full layer. -/
abbrev lp (c : ℝ) (h : Fld dWin) (i : ℕ) : Set ℂ := points (cell dWin (fullLayer dWin c h) i)
abbrev Ix (c : ℝ) (h : Fld dWin) (i : ℕ) : Prop := CellIndex dWin (fullLayer dWin c h) i

/-- **Loops of one disk.** -/
structure Loopy (m : MarkSample) (c : ℝ) (h : Fld dWin) : Prop where
  loops : P212.Loops c h
  small : Small c h
  cells : ∀ j e k, Piece m c h j e k → 0 < sideJump (branchPath (br m c h j)) e.2 e.1 → ∃ i, Ix c h i ∧ childDomain k = lp c h i
  off : ∀ i, Ix c h i → ∀ j (t : ℝ≥0), (br m c h j).exploration.geometry.trunk t ∉ lp c h i
  fresh : ∀ j e k, Piece m c h j e k → 0 < sideJump (branchPath (br m c h j)) e.2 e.1 → ∀ t < e.1,
    (br m c h j).exploration.geometry.trunk t ∉ closure (childDomain k)
  born : ∀ i, Ix c h i → ∀ j (t : ℝ≥0), (br m c h j).exploration.geometry.trunk t ∈ closure (lp c h i) →
    ∃ e k, Piece m c h j e k ∧ 0 < sideJump (branchPath (br m c h j)) e.2 e.1 ∧ childDomain k = lp c h i

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

theorem offspring_same {j : ℕ} {g : Geometry} (hg : P114.Same (geo c x (y j) h) g) : br (d, x, y) c h j = cutReadout 2 (((d, x), y j), g) :=
  P472.same_run (d := ((d, x), y j)) hg

/-- The trunk is the exploration at the return times. -/
theorem trunk_eq (j : ℕ) (t : ℝ≥0) : (br (d, x, y) c h j).exploration.geometry.trunk t =
    parentTrace ((d, x), y j) (geo c x (y j) h) (completeAt 2 ((d, x), y j) (geo c x (y j) h) t) := rfl

theorem trunk_found (X : Ctx d c x y h) (j : ℕ) (t : ℝ≥0) : (br (d, x, y) c h j).exploration.geometry.trunk t ∈ FS c x y h j := by
  rw [trunk_eq, FS, (X.tour j).found]; exact Or.inr ⟨_, rfl⟩

/-- **A loop which the line meets is born.** -/
theorem met_born (X : Ctx d c x y h) {j i : ℕ} (hi : i ∈ metLoops dWin (fullLayer dWin c h) (branch dWin c (pt x) (pt (y j)) h).trace) :
    ∃ n b, (br (d, x, y) c h j).exploration.offspring n = some b ∧ childDomain b = lp c h i ∧ b.positive = true := by
  have T := X.tour j
  have hf : lp c h i ⊆ D \ FS c x y h j := cell_free (X.on j) X.loops hi.1
  obtain ⟨z, hz⟩ : (lp c h i).Nonempty := ⟨_, cell_nonempty hi.1⟩
  have hVo : IsOpen (lp c h i) := (cell dWin (fullLayer dWin c h) i).isOpen
  have e : piece (FS c x y h j) z = lp c h i := by
    refine Subset.antisymm (fun w hw => ?_) (piece_max (P211.cell_preconn _ _ _) hz hf)
    by_contra k
    obtain ⟨u, hu, huf⟩ := P211.meets_frontier (piece_conn (FS c x y h j) z) hVo ⟨z, mem_connectedComponentIn (hf hz), hz⟩ ⟨w, hw, k⟩
    exact (piece_sub _ _ hu).2 (Or.inr (mem_iUnion₂.2 ⟨i, hi, huf⟩))
  obtain ⟨s, B⟩ := T.born (X.mark j) (X.gen j) (z₀ := z) (hf hz) (by rw [show piece (P212.found c h _) z = lp c h i from e]; exact X.loops.ins i hi.1)
  rw [show piece (P212.found c h _) z = lp c h i from e] at B
  have hp := T.loop_birth X.loops (X.mark j) (X.gen j) hi B
  obtain ⟨n, b, h1, h2, -, h4⟩ := B.off (X.mark j) (X.gen j)
  exact ⟨n, b, h1, h2, by rw [h4]; exact decide_eq_true hp⟩

/-- **A positive piece is a loop which the line meets**, and its time is the end of the tour of this loop. -/
theorem piece_met (X : Ctx d c x y h) {j n : ℕ} {b : PinchDisk S05.D} (hb : (br (d, x, y) c h j).exploration.offspring n = some b) (hp : b.positive = true) :
    ∃ i, i ∈ metLoops dWin (fullLayer dWin c h) (branch dWin c (pt x) (pt (y j)) h).trace ∧ childDomain b = lp c h i := by
  obtain ⟨s, B, e⟩ := off_born (X.mark j) (X.gen j) hb
  obtain ⟨o1, o2⟩ := P1905.child_piece X hb
  have hz := B.probe
  set z := rationalPoint (firstProbe (childDomain b))
  have hs : isPositiveBirth (geo c x (y j) h) s := of_decide_eq_true (e ▸ hp)
  have e' : piece (P212.found c h (branch dWin c (pt x) (pt (y j)) h)) z = childDomain b := o2 z hz
  obtain ⟨i, h1, h2⟩ := (X.tour j).positive X.loops (X.on j) (X.mark j) (X.gen j) (z₀ := z) (o1 hz) (by rw [e']; exact B) hs
  exact ⟨i, h1, e'.symm.trans h2⟩

/-- **A loop is not touched before it is found.** -/
theorem not_before (X : Ctx d c x y h) (F : P1905.Fulls d c x y h) {j n : ℕ} {b : PinchDisk S05.D} (hb : (br (d, x, y) c h j).exploration.offspring n = some b)
    (hp : b.positive = true) {t : ℝ≥0} (ht : t < b.time) (hd : (b.time : ℝ≥0∞) < (br (d, x, y) c h j).exploration.lifetime) :
    (br (d, x, y) c h j).exploration.geometry.trunk t ∉ closure (childDomain b) := by
  intro hc
  obtain ⟨H, g, hg, E, -⟩ := F j
  have S := E.env.smp
  have hbr := offspring_same (d := d) hg
  have hcont := P103.parentTrace_continuous ((d, x), y j) (X.gen j).tame
  -- the tour of the loop
  obtain ⟨raw, hr, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 ((d, x), y j) (geo c x (y j) h) n).map (pinchChild 2 _ _) = some b from hb)
  replace e : pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw = b := e
  subst e
  have hrt : raw.time = (birthTime ((d, x), y j) (geo c x (y j) h) (rationalPoint n)).toNNReal := P149.rawCut_capacity_time hr
  have hpos : isPositiveBirth (geo c x (y j) h) raw.time := by
    rw [hrt]
    have h1 := (P100.raw_iff.1 hr).2.2
    have h2 : raw.positive = true := hp
    rw [h1] at h2
    exact of_decide_eq_true h2
  obtain ⟨i, him, hi⟩ := piece_met X hb hp
  rw [hi] at hc
  obtain ⟨m, a, s, hm, hs⟩ := hpos
  obtain ⟨⟨has, heq, -⟩, hdis, i', hi', hrim⟩ := (X.tour j).loop m a s hm
  -- it is the tour of this loop
  have hroot : parentTrace ((d, x), y j) (geo c x (y j) h) s ∈ closure (lp c h i) := by
    obtain ⟨s', B, -⟩ := off_born (X.mark j) (X.gen j) hb
    have h1 := B.root_mem (X.mark j) (X.gen j)
    have h2 : s' = s := by
      rw [← hs, ← B.time, hrt]
      have h3 := (P100.raw_iff.1 hr).2.1
      have h4 : childDomain (pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw) = bornRegion ((d, x), y j) (geo c x (y j) h) (rationalPoint n) :=
        P468.pinchRun_image (X.mark j) ⟨(X.gen j).tame, (X.gen j).full0⟩ hb
      rw [h4, ← h3]
    rw [hi, h2] at h1; exact h1
  have hii : i' = i := by
    by_contra k
    have h1 : parentTrace ((d, x), y j) (geo c x (y j) h) s ∈ closure (lp c h i') := by
      refine frontier_subset_closure ?_
      show _ ∈ frontier (points _)
      rw [hrim]; exact mem_image_of_mem _ ⟨has.le, le_rfl⟩
    exact disjoint_left.1 (X.loops.dis i' i hi'.1 him.1 k) h1 hroot
  subst hii
  -- the clock stands still on the tour
  have hq : quantumClock 2 ((d, x), y j) (geo c x (y j) h) = quantumClock 2 ((d, x), y j) g := P2037.same_clock hg
  have hstill : quantumClock 2 ((d, x), y j) (geo c x (y j) h) s = quantumClock 2 ((d, x), y j) (geo c x (y j) h) a := by
    rw [hq]; exact S.clockOK.exc m a s (by rw [← hg.exc]; exact hm) s ⟨has.le, le_rfl⟩
  have hbt : (pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw).time = (quantumClock 2 ((d, x), y j) (geo c x (y j) h) s).toNNReal := by rw [← hs]; rfl
  have hbt' : ((pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw).time : ℝ) = quantumClock 2 ((d, x), y j) (geo c x (y j) h) s := by
    rw [hbt, hq]; exact S.coe s
  have hlife : (br (d, x, y) c h j).exploration.lifetime = duration 2 ((d, x), y j) g := by rw [hbr]; rfl
  have htd : (t : ℝ≥0∞) < duration 2 ((d, x), y j) g := by rw [← hlife]; exact (ENNReal.coe_lt_coe.2 ht).trans hd
  have hcomp : ∀ r, completeAt 2 ((d, x), y j) (geo c x (y j) h) r = completeAt 2 ((d, x), y j) g r := fun r => by unfold completeAt; rw [hq]
  set r := completeAt 2 ((d, x), y j) (geo c x (y j) h) t with hrd
  have hra : r < a := by
    by_contra k
    have h1 := S.mono (not_lt.1 k)
    rw [hrd, hcomp, S.q_at htd, ← hq, ← hstill, ← hbt'] at h1
    exact absurd ht (not_lt.2 (by exact_mod_cast h1))
  -- the point is the root
  have hrf : parentTrace ((d, x), y j) (geo c x (y j) h) r ∈ frontier (lp c h i') := by
    refine ⟨hc, fun k => ?_⟩
    replace k := interior_subset k
    exact (cell_free (X.on j) X.loops him.1 k).2 (trunk_found (d := d) X j t)
  have hrf' : parentTrace ((d, x), y j) (geo c x (y j) h) r ∈ frontier (points (cell dWin (fullLayer dWin c h) i')) := hrf
  rw [hrim] at hrf'
  obtain ⟨u, hu, eu⟩ := hrf'
  have hroot' : parentTrace ((d, x), y j) (geo c x (y j) h) r = parentTrace ((d, x), y j) (geo c x (y j) h) s := by
    rcases hu.1.eq_or_lt with rfl | h1
    · exact eu.symm.trans heq
    · rcases hu.2.eq_or_lt with rfl | h2
      · exact eu.symm
      · exact absurd ⟨r, ⟨zero_le, hra.le⟩, rfl⟩ (disjoint_left.1 hdis ⟨u, ⟨h1, h2⟩, eu⟩)
  -- the trunk is simple
  have hs' : completeAt 2 ((d, x), y j) (geo c x (y j) h) (pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw).time = s := by
    have h1 := S.back_at (n := n) (x := raw) (by rw [← P472.same_raw hg]; exact hr)
    rw [hs, ← hq] at h1
    rw [hbt, hcomp]; exact h1
  have hsimple := S.trunk_simple.2
  have hl : ((duration 2 ((d, x), y j) g).toNNReal : ℝ≥0∞) = duration 2 ((d, x), y j) g := ENNReal.coe_toNNReal S.dur_top.ne
  have hdd : ((pinchChild 2 ((d, x), y j) (geo c x (y j) h) raw).time : ℝ≥0∞) < duration 2 ((d, x), y j) g := by rw [← hlife]; exact hd
  have hle : ∀ {v : ℝ≥0}, (v : ℝ≥0∞) < duration 2 ((d, x), y j) g → v ∈ Icc 0 (duration 2 ((d, x), y j) g).toNNReal := fun hv =>
    ⟨zero_le, by rw [← hl] at hv; exact (ENNReal.coe_lt_coe.1 hv).le⟩
  refine ht.ne (hsimple (hle htd) (hle hdd) ?_)
  rw [S.comp_trunk htd, S.comp_trunk hdd, ← hcomp, ← hcomp, ← P1905.trace_same hg, hs']
  exact hroot'

theorem loopy_of (X : Ctx d c x y h) (F : P1905.Fulls d c x y h) (hS : Small c h) (hM : ∀ j, MatchedJumps (br (d, x, y) c h j)) : Loopy (d, x, y) c h where
  loops := X.loops
  small := hS
  cells j e k hk hp := by
    obtain ⟨n, h1, -⟩ := P229.component_mem hk.2
    obtain ⟨i, h2, h3⟩ := piece_met X h1 ((P229.component_jump (hM j) hk.2).2.2.2 hp)
    exact ⟨i, h2.1, h3⟩
  off i hi j t k := (cell_free (X.on j) X.loops hi k).2 (trunk_found (d := d) X j t)
  fresh j e k hk hp t ht := by
    obtain ⟨n, h1, h2, -⟩ := P229.component_mem hk.2
    exact not_before X F h1 ((P229.component_jump (hM j) hk.2).2.2.2 hp) (h2 ▸ ht) (h2 ▸ hk.1.2.1)
  born i hi j t ht := by
    have hf := trunk_found (d := d) X j t
    have hm : i ∈ metLoops dWin (fullLayer dWin c h) (branch dWin c (pt x) (pt (y j)) h).trace := by
      rcases hf with hf | hf
      · by_contra k
        exact loop_off (X.on j) X.loops hi k ht hf
      · obtain ⟨i', hi', hz⟩ := mem_iUnion₂.1 hf
        by_contra k
        have hne : i' ≠ i := fun e => k (e ▸ hi')
        exact disjoint_left.1 (X.loops.dis i' i hi'.1 hi hne) (frontier_subset_closure hz) ht
    obtain ⟨n, b, h1, h2, h3⟩ := met_born X hm
    obtain ⟨a, a1, a2, a3⟩ := P2005.component_of (hM j) h1
    exact ⟨(b.time, a), b, ⟨a1, a2⟩, a3.1 h3, h2⟩

/-- **Almost every fresh disk.** -/
theorem loopy_ae (H : P2005.Inputs) : OnFresh Loopy := by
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
  filter_upwards [fresh_ctx hL P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed H.line P1719.critMap H.signed P hP c, hfull,
    Measure.quasiMeasurePreserving_snd.ae (small_ae P201.U6_1a_new c), P2005.fan_ae H P hP c] with ⟨⟨d, x, y⟩, h⟩ ⟨X, _⟩ F hs hf
  exact loopy_of X F hs hf.matched

end CriticalFK.P2206
#print axioms CriticalFK.P2206.loopy_ae
