import CriticalFK.P1946Kid

/-! P1946: **a piece with targets left on it**: all branches to these targets go on in the piece, and the window becomes that of `Rim.pass`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open K13 (depth arc)
open S48 (Rim lowest bySize)

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {V : K13.Visit} {i : ℕ} {j : ℝ≥0 × Side} {c : S05.PinchDisk S05.D}

/-- The trunk of a ray lies in the closed disk at the jumps. -/
theorem trunk_ball {d : S05.D} {h : Fld dWin} {p r : ℝ} (R : RayFacts d h p r) {u : ℝ≥0} {a : Side} (hj : IsJump (branchPath (ray d h p)) (u,a)) :
    (ray d h p).exploration.geometry.trunk u ∈ Metric.closedBall (0 : ℂ) 1 := by
  have e : (ray (scaled r d) h p).exploration.geometry.trunk (0 + Real.toNNReal r * u) = (ray d h p).exploration.geometry.trunk u := R.units.trunk u a hj
  rw [← e]
  exact mem_closedBall_zero_iff.2 (P100.trace_le R.good.sound.fin.fair R.good.marks _)

/-- The perimeter of a piece is the size of its jump. -/
theorem piece_size {b : CriticalBranch} (h : MatchedJumps b) (hc : jumpComponent b j.1 j.2 = some c) : c.perimeter = |sideJump (branchPath b) j.2 j.1| := by
  obtain ⟨n, h1, h2, h3⟩ := P1864.component_spec hc
  obtain ⟨a, a1, -, a3, -⟩ := h.1 n c h1
  rw [a3, h2]
  have : a = j.2 := by rw [h3] at a1; revert a1; cases a <;> cases j.2 <;> simp [S07.toBool]
  rw [this]

/-- Areas of parts of a piece. -/
theorem piece_area {w : P650.Smp} {n : ℕ} (h : P650.Fits w n c) {B : Set ℂ} (hB : MeasurableSet B) (hs : B ⊆ Metric.ball 0 1) :
    MeasurableSet (P650.cht w n '' B) ∧
      (w.1.1.1.2.1 : Measure ℂ) (P650.cht w n '' B) = ENNReal.ofReal (c.perimeter ^ 2) * ((P650.dsk w n).1.2.1 : Measure ℂ) B := by
  have hc : ContinuousOn (P650.cht w n) (Metric.ball 0 1) := h.cont.mono Metric.ball_subset_closedBall
  have hi : InjOn (P650.cht w n) (Metric.ball 0 1) := by have := h.conf.inj; rwa [P189.points_disk] at this
  have hm := hB.image_of_continuousOn_injOn (hc.mono hs) (hi.mono hs)
  refine ⟨hm, ?_⟩
  have e := congrArg (fun μ : Measure ℂ => μ (P650.cht w n '' B)) h.area
  rw [Measure.restrict_apply hm, inter_eq_left.2 (image_mono hs), Measure.smul_apply,
    Measure.map_apply_of_aemeasurable (hc.aemeasurable measurableSet_ball) hm, Measure.restrict_apply' measurableSet_ball] at e
  rw [e, smul_eq_mul]
  congr 2
  ext z
  constructor
  · rintro ⟨⟨y, hy, e⟩, hz⟩
    rwa [← hi (hs hy) hz e]
  · exact fun hz => ⟨mem_image_of_mem _ hz, hs hz⟩

/-- A target which is left has a place inside of (0,1). -/
theorem place_unit (T : Track S τ D A V) (hB : Starts S τ) {k : ℕ} (hk : (giftAt S τ A).Left (τ A.1).1 k) : (giftAt S τ A).place (τ A.1).1 k ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨b1, b2⟩ := hB A k hk
  have h1 := side (T.follows k hk) .left 0
  have h2 := side (T.follows k hk) .right 0
  rw [clk_zero] at h1 h2
  rw [b1] at h1; rw [b2] at h2
  have m1 := (T.sides.left k hk).1 (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have m2 := (T.sides.right k hk).1 (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  rw [h1] at m1; rw [h2] at m2
  have p1 := mul_pos (whole_pos T) (sub_pos.2 (show (giftAt S τ A).rim.lo < pos S τ A k from hk.1))
  have p2 := mul_pos (whole_pos T) (sub_pos.2 (show pos S τ A k < (giftAt S τ A).rim.hi from hk.2))
  exact ⟨pos_of_mul_pos_right (p1.trans_le m1) T.len.le, by linarith [pos_of_mul_pos_right (p2.trans_le m2) T.len.le]⟩

/-- The new place, read from the place before: `ForkFacts` passes a whole rim. -/
theorem fork_window {R : Rim} (hR : 0 < R.rate) {v : CornerPath} {R' : Rim} (P : Passed R R' v j) {y : ℝ} (hy : y ∈ Ioo R'.lo R'.hi)
    (h1 : R.own y ∈ Ioo (0:ℝ) 1) : ((Rim.whole []).pass v j.1 j.2 [0]).birth = [] ∧
      R.own y ∈ Ioo ((Rim.whole []).pass v j.1 j.2 [0]).lo ((Rim.whole []).pass v j.1 j.2 [0]).hi ∧ ((Rim.whole []).pass v j.1 j.2 [0]).own (R.own y) = R'.own y := by
  have bw : ∀ q, (Rim.whole []).back q = q := fun q => by simp [Rim.back, Rim.whole]
  have k1 : ∀ q, R.back q < y → q < R.own y := fun q h => by rw [← P660.own_mono hR, P660.own_back hR.ne'] at h; exact h
  have k2 : ∀ q, y < R.back q → R.own y < q := fun q h => by rw [← P660.own_mono hR, P660.own_back hR.ne'] at h; exact h
  have hw : R.own y ∈ Ioo (wLo (Rim.whole []) v j) (wHi (Rim.whole []) v j) := by
    rw [P.lo, P.hi] at hy
    unfold wLo wHi
    rw [bw, bw]
    exact ⟨max_lt h1.1 (k1 _ ((le_max_right _ _).trans_lt hy.1)), lt_min h1.2 (k2 _ (hy.2.trans_le (min_le_right _ _)))⟩
  rcases pass_cases (Rim.whole []) v j [0] with ⟨-, Q⟩ | ⟨h, -⟩
  · refine ⟨Q.birth, ?_, ?_⟩
    · rw [Q.lo, Q.hi]; exact hw
    · have h2 := hR.ne'
      unfold Rim.own
      rw [Q.origin, Q.rate, P.origin, P.rate, bw]
      unfold Rim.back Rim.whole
      field_simp; ring
  · exact absurd (hw.1.trans hw.2) h

/-- A piece which goes on is no birth. -/
theorem pass_old (P : Passed (giftAt S τ A).rim (giftAt S τ (sub A i)).rim (pth S τ A) j) :
    ¬BornAt S τ (sub A i) := by
  intro h
  have h1 : (giftAt S τ (sub A i)).rim.birth = A.2 ++ [i] := h
  rw [P.birth] at h1
  have h2 : (giftAt S τ A).rim.birth.length ≤ A.2.length := birth_len _ _ _
  rw [h1, List.length_append] at h2
  simp at h2

/-- **A piece with targets left.** -/
theorem pass_track (hN : NodesAt S τ) (hB : Starts S τ) (T : Track S τ D A V) (hj : jumpEnumeration (pth S τ A) (num S τ A i) = some j)
    (hn : sideJump (pth S τ A) j.2 j.1 < 0) (hc : P650.pc (smpAt S τ A) (num S τ A i) = some c)
    (hc0 : jumpComponent (P650.br (smpAt S τ A)) j.1 j.2 = some c)
    (P : Passed (giftAt S τ A).rim (giftAt S τ (sub A i)).rim (pth S τ A) j) {U : Set ℂ} (hU : U ⊆ Metric.ball 0 1)
    (eU : (K13.quantum D.1 V.caller).embed '' U = emb S τ (sub A i) '' Metric.ball 0 1) :
    Track S τ D (sub A i) ⟨V.caller,sInf {k | V.Stays D.1 (clk (lenAt S τ A) V.start j.1,j.2) k},clk (lenAt S τ A) V.start j.1,U,false,false,false,0⟩ := by
  have hJ : IsJump (pth S τ A) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨_, hj⟩
  have F := ((hN.step A).fits _ c hc).1
  have hp := path_ok (hN.step A)
  have hz : 0 < |sideJump (pth S τ A) j.2 j.1| := abs_pos.2 hn.ne
  have nb := pass_old P
  have el := kid_len hj
  have l' : 0 < lenAt S τ (sub A i) := by rw [el]; exact mul_pos T.len hz
  have r' : 0 < (giftAt S τ (sub A i)).rim.rate := by rw [P.rate]; exact div_pos T.rate hz
  have ps : pos S τ (sub A i) = pos S τ A := by funext k; unfold pos; rw [P.birth]
  have wh : whole S τ (sub A i) = whole S τ A := by unfold whole; rw [el, P.rate]; field_simp
  have dd : (giftAt S τ (sub A i)).disk = P650.dsk (smpAt S τ A) (num S τ A i) := by rw [gift_sub]; rfl
  have df : (giftAt S τ (sub A i)).field = P650.fld (smpAt S τ A) (num S τ A i) := by rw [gift_sub]; rfl
  have ds : (giftAt S τ (sub A i)).start (τ A.1).1 (A.2 ++ [i]) = P650.dsk (smpAt S τ A) (num S τ A i) := (ite_eq_right nb).trans dd
  have dp : ∀ k, (giftAt S τ (sub A i)).place (τ A.1).1 k = (giftAt S τ (sub A i)).rim.own (pos S τ A k) := fun k => by rw [← ps]; rfl
  -- a target which is left now was left before, and it was not the goal
  have old : ∀ k, (giftAt S τ (sub A i)).Left (τ A.1).1 k → pos S τ A k ∈ Ioo (giftAt S τ (sub A i)).rim.lo (giftAt S τ (sub A i)).rim.hi ∧
      (giftAt S τ A).Left (τ A.1).1 k ∧ k ≠ (giftAt S τ A).first (τ A.1).1 := fun k hk => by
    have h1 : pos S τ (sub A i) k ∈ Ioo (giftAt S τ (sub A i)).rim.lo (giftAt S τ (sub A i)).rim.hi := hk
    rw [ps] at h1
    refine ⟨h1, ⟨?_, ?_⟩, fun e => ?_⟩
    · exact ((le_max_left _ _).trans_eq P.lo.symm).trans_lt h1.1
    · exact h1.2.trans_le (P.hi.le.trans (min_le_left _ _))
    · have hs := main_start T hN
      rw [T.goal] at hs
      rw [e, P.lo, P.hi, mem_Ioo, max_lt_iff, lt_min_iff] at h1
      have a1 := hp.nonneg .left j.1; have a2 := hp.nonneg .right j.1
      obtain ⟨t, a⟩ := j
      cases a
      · have h2 := h1.2.2
        dsimp only at h2
        rw [show sidePath (pth S τ A) .left 0 = _ from hs, back_sub T.rate] at h2
        linarith [div_nonneg a1 T.rate.le]
      · have h2 := h1.1.2
        dsimp only at h2
        rw [show sidePath (pth S τ A) .left 0 = _ from hs, back_add T.rate] at h2
        linarith [div_nonneg a2 T.rate.le]
  have fork : ∀ k, (giftAt S τ (sub A i)).Left (τ A.1).1 k → Follows |sideJump (pth S τ A) j.2 j.1| (P650.cht (smpAt S τ A) (num S τ A i)) id j.1
      (ray ((giftAt S τ (sub A i)).start (τ A.1).1 (A.2 ++ [i])) (giftAt S τ (sub A i)).field ((giftAt S τ (sub A i)).place (τ A.1).1 k))
      (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 k)) ∧
      ∀ a, ∀ t < j.1, sidePath (branchPath (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 k))) a t -
        sidePath (branchPath (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 k))) a 0 =
        sidePath (pth S τ A) a t - sidePath (pth S τ A) a 0 := fun k hk => by
    obtain ⟨o1, o2, o3⟩ := old k hk
    obtain ⟨f1, f2, f3⟩ := fork_window T.rate P o1 (place_unit T hB o2)
    have h := hN.fork A k o2 o3 _ j hj hn f1 f2
    rw [ds, df, dp]
    have e : ((Rim.whole []).pass (pth S τ A) j.1 j.2 [0]).own ((giftAt S τ A).place (τ A.1).1 k) = (giftAt S τ (sub A i)).rim.own (pos S τ A k) := f3
    rw [← e]; exact h
  have foll : ∀ k, (giftAt S τ (sub A i)).Left (τ A.1).1 k → Follows (lenAt S τ (sub A i)) (emb S τ (sub A i)) (K13.quantum D.1 V.caller).embed
      (clk (lenAt S τ A) V.start j.1) (ray ((giftAt S τ (sub A i)).start (τ A.1).1 (A.2 ++ [i])) (giftAt S τ (sub A i)).field
        ((giftAt S τ (sub A i)).place (τ A.1).1 k)) (K13.branchOf D.1 V.caller k) := fun k hk => by
    rw [el]
    refine comp (T.follows k (old k hk).2.1) T.len hz (fork k hk).1 (fun u a hu => ?_) fun z hz => kid_emb F (Metric.ball_subset_closedBall hz)
    exact kid_emb F (trunk_ball (hN.ray (sub A i) k hk) hu)
  have mn : ∀ a u, sidePath (branchPath (K13.branchOf D.1 V.caller V.goal)) a (clk (lenAt S τ A) V.start u) = lenAt S τ A * sidePath (pth S τ A) a u :=
    fun a u => side (T.main hN) a u
  have q0 := own_mul (r := lenAt S τ A) (L := whole S τ A) (R := (giftAt S τ A).rim) rfl
  refine ⟨l', r', by rw [P.birth]; exact T.caller, ?_, ⟨fun h => absurd h (by simp), fun h => absurd h nb⟩, ?_, ?_, hU, eU, ?_, foll, fun k m => ?_, ?_, ?_⟩
  · -- the new goal
    have hx : ∃ k, (τ A.1).1 (giftAt S τ (sub A i)).rim.birth (k+1) ∈ Ioo (giftAt S τ (sub A i)).rim.lo (giftAt S τ (sub A i)).rim.hi := exists_left hN (sub A i)
    have e : {k | V.Stays D.1 (clk (lenAt S τ A) V.start j.1,j.2) k} =
        {k | (τ A.1).1 (giftAt S τ (sub A i)).rim.birth (k+1) ∈ Ioo (giftAt S τ (sub A i)).rim.lo (giftAt S τ (sub A i)).rim.hi} := by
      ext k
      refine (visit_stays T hN hJ.1 k).trans ?_
      rw [← ps, show wLo (giftAt S τ A).rim (pth S τ A) j = _ from P.lo.symm, show wHi (giftAt S τ A).rim (pth S τ A) j = _ from P.hi.symm]; rfl
    show sInf _ = P652.firstIndex _ _
    unfold P652.firstIndex
    rw [dite_eq_left hx, e, least_index hx]
  · rw [kid_plus hj]; exact (decide_eq_false hn.le.not_gt).symm
  · rw [kid_up hj]; exact (decide_eq_false fun h => hn.le.not_gt h.1).symm
  · intro B hB hs B' hB' e
    obtain ⟨m1, m2⟩ := piece_area F hB hs
    have h1 : emb S τ (sub A i) '' B = emb S τ A '' (P650.cht (smpAt S τ A) (num S τ A i) '' B) := by
      rw [image_image]; exact image_congr fun z hz => kid_emb F (Metric.ball_subset_closedBall (hs hz))
    have h2 := T.area _ m1 ((image_mono hs).trans (cht_into F)) B' hB' (h1.symm.trans e)
    have h3 : (giftAt S τ A).disk.1 = (smpAt S τ A).1.1.1 := (start_disk _ _ _).symm
    have hM : MatchedJumps (P650.br (smpAt S τ A)) := (hN.step A).step.2.2.2.2.2.2.1
    rw [h2, h3, m2, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, piece_size hM hc0, dd, el]; rfl
  · rw [wh, ps]; exact T.arcs k m
  · rw [ps, wh]
    refine sides_step (g := V.goal) T.sides hp T.len T.rate (whole_pos T) rfl (T.goal_left hN) (main_start T hN) mn hJ.1 hn P (fun k hk u hu => ?_) fun k hk => ?_
    · have hk' : (giftAt S τ (sub A i)).Left (τ A.1).1 k := by have := hk; rw [← ps] at this; exact this
      obtain ⟨o1, o2, o3⟩ := old k hk'
      obtain ⟨b1, b2⟩ := hB A k o2
      have k1 := (fork k hk').2 .left u hu
      have k2 := (fork k hk').2 .right u hu
      have s1 := side (T.follows k o2) .left u
      have s2 := side (T.follows k o2) .right u
      rw [b1] at k1; rw [b2] at k2
      rw [s1, s2, mn, mn, eq_add_of_sub_eq k1, eq_add_of_sub_eq k2]
      have g0 : sidePath (pth S τ A) .left 0 = (giftAt S τ A).rim.own (pos S τ A V.goal) := main_start T hN
      have g1 : sidePath (pth S τ A) .right 0 = 1 - sidePath (pth S τ A) .left 0 := by linarith [hp.one]
      have g2 : (giftAt S τ A).place (τ A.1).1 k = (giftAt S τ A).rim.own (pos S τ A k) := rfl
      have g3 := q0 (pos S τ A k); have g4 := q0 (pos S τ A V.goal)
      rw [g1, g0, g2]
      constructor <;> nlinarith
    · have hk' : (giftAt S τ (sub A i)).Left (τ A.1).1 k := by have := hk; rw [← ps] at this; exact this
      obtain ⟨b1, b2⟩ := hB (sub A i) k hk'
      have s1 := side (foll k hk') .left 0
      have s2 := side (foll k hk') .right 0
      rw [clk_zero] at s1 s2
      rw [← el, ← dp]
      exact ⟨s1.trans (congrArg _ b1), s2.trans (congrArg _ b2)⟩
  · rw [ite_eq_right nb]; rfl

end CriticalFK.P1946
