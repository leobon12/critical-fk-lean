import CriticalFK.P1418
import CriticalFK.P1491Labels

/-! P2010: the label map of one frontier read at countably many places of the contour: rational points of the apertures of the jumps and of the
old boundary. There the heights and the images are functions of path, closure maps and disk; the exploration itself is not used. `Seen` is the
countable form of "near a limit label". -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2010
open S48 S07 S09

/-- Places of the contour: a point of the aperture of a jump, or a point of the old boundary. -/
abbrev Pt := (ℕ × ℚ) ⊕ ℚ

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (a : S07.Side)

def Ok : Pt → Prop
  | .inl (j, q) => (jumpEnumeration (T.path ω) j).isSome = true ∧ (P660.jumpAt (T.path ω) j).2 = a ∧ 0 ≤ q ∧ q ≤ 1
  | .inr q => 0 ≤ q ∧ q ≤ 1

/-- The coordinate. -/
def co : Pt → ℝ
  | .inl (j, q) => (1 - q) * contourBefore (T.path ω) a (P660.jumpAt (T.path ω) j).1 + q * contourAfter (T.path ω) a (P660.jumpAt (T.path ω) j).1
  | .inr q => q

def hgt (p : Pt) : ℝ := contourHeight (T.path ω) a (co T ω a p)

/-- The label of the jump disk at the point `q` of the aperture. -/
def turnOf (j : ℕ) (q : ℚ) : ℝ :=
  if 0 < sideJump (T.path ω) a (P660.jumpAt (T.path ω) j).1 then (if a = .left then (q : ℝ) else -q)
  else (if a = .left then -(1 - (q : ℝ)) else 1 - (q : ℝ))

/-- The image. -/
def wi : Pt → ℂ
  | .inl (j, q) => T.map ω j ((T.disk (T.shift j ω)).label (turnOf T ω a j q))
  | .inr q => (T.disk ω).label (if a = .left then sidePath (T.path ω) .left 0 - q * sidePath (T.path ω) .left 0
      else q * sidePath (T.path ω) .right 0 - sidePath (T.path ω) .right 0)

variable {T ω a}

theorem jumpAt_eq {j : ℕ} (h : (jumpEnumeration (T.path ω) j).isSome) : jumpEnumeration (T.path ω) j = some (P660.jumpAt (T.path ω) j) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  simp [P660.jumpAt, hx]

theorem jumpAt_jump {j : ℕ} (h : (jumpEnumeration (T.path ω) j).isSome) : IsJump (T.path ω) (P660.jumpAt (T.path ω) j) :=
  ((P142.isJumpEnumeration.2 (T.path ω)).1 _).2 ⟨j, jumpAt_eq h⟩

section
variable (h : StepGeometry (T.step ω))
include h

theorem rim_point (q : ℝ) : (T.branch ω).parent.point (toBool a) q = (T.disk ω).label (if a = .left then sidePath (T.path ω) .left 0 - q
    else q - sidePath (T.path ω) .right 0) := by
  obtain ⟨hD, ⟨x, hx, h1, h2⟩, hb, -⟩ := h
  have hC : S04.CircleLength (T.disk ω).length 1 := hD.2.1
  have e : ∀ (a : S07.Side) (q : ℝ), (T.branch ω).parent.point (toBool a) q = S04.boundaryLabel (T.disk ω).length x (if a = .left then -q else q) := by
    intro a q
    change (T.step ω).branch.parent.point _ _ = _
    rw [h1]
    change S04.boundaryLabel (T.disk ω).length x (_ / ((T.disk ω).length univ).toReal) = _
    rw [hC.2.1]
    cases a <;> simp [S07.toBool]
  have h3 : ∀ a, (T.disk ω).1.2 = S04.boundaryLabel (T.disk ω).length x (if a = .left then -(sidePath (T.path ω) a 0) else sidePath (T.path ω) a 0) :=
    fun a => h2.symm.trans ((hb.2.2.1 a).trans (e a _))
  have hx' : x ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 hx
  unfold LoopDisk.label
  rw [e a q, h3 a, P114.label_add one_pos hC hx']
  cases a <;> simp only [ite_true, reduceCtorEq, ite_false] <;> congr 1 <;> ring

theorem pt_mem {p : Pt} (hp : Ok T ω a p) : co T ω a p ∈ Icc 0 (contourEnd (T.path ω) a) := by
  have hv := h.2.2.1.1
  rcases p with ⟨j, q⟩ | q
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hj := jumpAt_jump h1
    rw [show P660.jumpAt (T.path ω) j = ((P660.jumpAt (T.path ω) j).1, a) by rw [← h2]] at hj
    obtain ⟨b1, b2, b3⟩ : 1 < contourBefore (T.path ω) a (P660.jumpAt (T.path ω) j).1 ∧ contourBefore (T.path ω) a (P660.jumpAt (T.path ω) j).1 <
      contourAfter (T.path ω) a (P660.jumpAt (T.path ω) j).1 ∧ contourAfter (T.path ω) a (P660.jumpAt (T.path ω) j).1 < contourEnd (T.path ω) a :=
      P228.aperture_bounds hv hj
    have h3 : (0 : ℝ) ≤ q := by exact_mod_cast h3
    have h4 : (q : ℝ) ≤ 1 := by exact_mod_cast h4
    constructor <;> dsimp only [co] <;> nlinarith
  · have h1 : (0 : ℝ) ≤ q := by exact_mod_cast hp.1
    have h2 : (q : ℝ) ≤ 1 := by exact_mod_cast hp.2
    exact ⟨h1, h2.trans (P183.one_lt_end hv a).le⟩

/-- **The image at a place is read from path, disk and closure maps.** -/
theorem pt_val {p : Pt} (hp : Ok T ω a p) : branchPoint (T.branch ω) a (co T ω a p) = wi T ω a p := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  rcases p with ⟨j, q⟩ | q
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have h3 : (0 : ℝ) ≤ q := by exact_mod_cast h3
    have h4 : (q : ℝ) ≤ 1 := by exact_mod_cast h4
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.2.2.2.2.2.2.2.2.1 j h1)
    obtain ⟨b, he, hJ⟩ := P489.exists_isJ h hc
    have e : P660.jumpAt (T.path ω) j = (c.time, b) := by simp [P660.jumpAt, he]
    obtain rfl : b = a := by rw [e] at h2; exact h2
    have k1 := P489.aperture_point hb hJ ⟨h3, h4⟩
    have k2 := (h.2.2.2.2.2.2.2.2.2.1 j c hc).2.2.2.1 (if c.positive then (q : ℝ) else 1 - q) (by split_ifs <;> constructor <;> linarith)
    have k3 : co T ω b (.inl (j, q)) = P489.crd (T.branch ω) b c.time q := by simp only [co, e]; rfl
    rw [k3, k1, ← k2]
    change T.map ω j _ = T.map ω j _
    congr 1
    change (T.disk (T.shift j ω)).label _ = _
    congr 1
    have hs := hJ.side
    have hpos := hJ.pos
    change c.positive = true ↔ 0 < sideJump (T.path ω) b c.time at hpos
    unfold turnOf forward
    rw [e, ← hs]
    dsimp only
    by_cases hp : 0 < sideJump (T.path ω) b c.time
    · rw [ite_eq_left hp, hpos.2 hp]
      cases b <;> simp [S07.toBool]
    · have hcp : c.positive = false := by rw [← Bool.not_eq_true]; exact fun h => hp (hpos.1 h)
      rw [ite_eq_right hp, hcp]
      cases b <;> simp [S07.toBool]
  · have h1 : (0 : ℝ) ≤ q := by exact_mod_cast hp.1
    have h2 : (q : ℝ) ≤ 1 := by exact_mod_cast hp.2
    change branchPoint (T.branch ω) a (q : ℝ) = _
    rw [P183.point_le_one hb a h1 h2, P183.height_le_one _ a h2, rim_point h]
    cases a <;> simp [wi] <;> rfl

variable (hI : IntrinsicClock (T.path ω))
include hI

/-- The places are dense. -/
theorem pt_dense {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (hy : y ≤ contourEnd (T.path ω) a) : ∃ p, Ok T ω a p ∧ co T ω a p ∈ Ioo x y := by
  have hv := h.2.2.1.1
  obtain ⟨m, m1, m2⟩ := exists_between hxy
  obtain ⟨z, hz, hz'⟩ := P472.opn_dense hv hI m1 (m2.trans_le hy)
  rcases hz' with hz1 | hz1
  · obtain ⟨q, q1, q2⟩ := exists_rat_btwn hz.1
    have hz1 : z < 1 := hz1
    exact ⟨.inr q, ⟨by exact_mod_cast h0.trans q1.le, by exact_mod_cast (q2.trans hz1).le⟩, q1, q2.trans (hz.2.trans m2)⟩
  · obtain ⟨⟨t, ht⟩, z1, z2⟩ := mem_iUnion.1 hz1
    dsimp only at z1 z2
    have hj := P143.jump_of_lt (z1.trans z2)
    obtain ⟨j, hj⟩ := ((P142.isJumpEnumeration.2 (T.path ω)).1 (t, a)).1 hj
    have e : P660.jumpAt (T.path ω) j = (t, a) := by simp [P660.jumpAt, hj]
    have z1 : contourBefore (T.path ω) a t < z := z1
    have z2 : z < contourAfter (T.path ω) a t := z2
    generalize hb : contourBefore (T.path ω) a t = b at z1 z2
    generalize hA : contourAfter (T.path ω) a t = A at z1 z2
    have hd : 0 < A - b := by linarith
    obtain ⟨r, r1, r2⟩ := exists_between (max_lt hz.1 z1)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (r - b) / (A - b) < (z - b) / (A - b) from (div_lt_div_iff_of_pos_right hd).2 (by linarith))
    have q1 : max x b < (1 - q) * b + q * A := by
      have := (div_lt_iff₀ hd).1 q1
      linarith
    have q2 : (1 - q) * b + q * A < z := by
      have := (lt_div_iff₀ hd).1 q2
      linarith
    have q3 := (le_max_right x b).trans_lt q1
    have q4 := (le_max_left x b).trans_lt q1
    refine ⟨.inl (j, q), ⟨by rw [hj]; rfl, by rw [e], ?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) < q := by by_contra hn; nlinarith
      exact_mod_cast this.le
    · have : (q : ℝ) < 1 := by by_contra hn; nlinarith
      exact_mod_cast this.le
    · simp only [co, e, hb, hA]
      exact ⟨q4, q2.trans (hz.2.trans m2)⟩

theorem pt_left {r δ : ℝ} (h0 : 0 ≤ r) (hr : r ≤ contourEnd (T.path ω) a) (hδ : 0 < δ) : ∃ p, Ok T ω a p ∧ co T ω a p ≤ r ∧ r - δ < co T ω a p := by
  rcases h0.eq_or_lt with rfl | h1
  · exact ⟨.inr 0, ⟨le_rfl, zero_le_one⟩, by simp [co], by simp [co, hδ]⟩
  · obtain ⟨p, hp, p1, p2⟩ := pt_dense h hI (le_max_left 0 (r - δ)) (max_lt h1 (by linarith)) hr
    exact ⟨p, hp, p2.le, (le_max_right _ _).trans_lt p1⟩

omit h hI in
theorem time_gap (v : CornerPath) (a : S07.Side) {s t : ℝ≥0} (h : s < t) : (t : ℝ) - s ≤ contourBefore v a t - contourAfter v a s := by
  have h1 := Summable.tsum_le_tsum (P183.add_le_before v a h)
    ((P183.summable_before v a s).add (P183.summable_at v a s)) (P183.summable_before v a t)
  rw [(P183.summable_before v a s).tsum_add (P183.summable_at v a s)] at h1
  unfold contourAfter contourBefore; linarith

/-- Every state is near a state of a jump of the same side. -/
theorem state_near {t : ℝ≥0} {post : Bool} (ht : (t : ℝ≥0∞) < (T.path ω).1) (h0 : post = false → 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j post', (jumpEnumeration (T.path ω) j).isSome ∧ (P660.jumpAt (T.path ω) j).2 = a ∧ |((P660.jumpAt (T.path ω) j).1 : ℝ) - t| < δ ∧
      |stateCoordinate (T.path ω) a (P660.jumpAt (T.path ω) j).1 post' - stateCoordinate (T.path ω) a t post| < δ := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  have hv := h.2.2.1.1
  have hm := P183.coordinate_mem hb a post ht
  change 1 ≤ stateCoordinate (T.path ω) a t post ∧ stateCoordinate (T.path ω) a t post < contourEnd (T.path ω) a at hm
  have fin : ∀ s : ℝ≥0, IsJump (T.path ω) (s, a) → ∀ post', |(s : ℝ) - t| < δ →
      |stateCoordinate (T.path ω) a s post' - stateCoordinate (T.path ω) a t post| < δ →
      ∃ j post', (jumpEnumeration (T.path ω) j).isSome ∧ (P660.jumpAt (T.path ω) j).2 = a ∧ |((P660.jumpAt (T.path ω) j).1 : ℝ) - t| < δ ∧
      |stateCoordinate (T.path ω) a (P660.jumpAt (T.path ω) j).1 post' - stateCoordinate (T.path ω) a t post| < δ := by
    intro s hs post' h1 h2
    obtain ⟨j, hj⟩ := ((P142.isJumpEnumeration.2 (T.path ω)).1 (s, a)).1 hs
    have e : P660.jumpAt (T.path ω) j = (s, a) := by simp [P660.jumpAt, hj]
    exact ⟨j, post', by rw [hj]; rfl, by rw [e], by rw [e]; exact h1, by rw [e]; exact h2⟩
  have open_at : ∀ x y : ℝ, 1 ≤ x → x < y → y < contourEnd (T.path ω) a → ∃ s, IsJump (T.path ω) (s, a) ∧
      ∃ z ∈ Ioo x y, contourBefore (T.path ω) a s < z ∧ z < contourAfter (T.path ω) a s := by
    intro x y hx hxy hy
    obtain ⟨z, hz, hz'⟩ := P472.opn_dense hv hI hxy hy
    rcases hz' with hz1 | hz1
    · exact absurd (hx.trans_lt hz.1) (not_lt.2 (le_of_lt hz1))
    · obtain ⟨⟨s, hs⟩, z1, z2⟩ := mem_iUnion.1 hz1
      exact ⟨s, P143.jump_of_lt (z1.trans z2), z, hz, z1, z2⟩
  cases post
  · have ht0 : (0 : ℝ) < t := by exact_mod_cast h0 rfl
    have e : stateCoordinate (T.path ω) a t false = contourBefore (T.path ω) a t := by simp [stateCoordinate]
    rw [e] at hm fin ⊢
    have h1 := P183.before_ge (T.path ω) a t
    obtain ⟨s, hs, z, hz, z1, z2⟩ := open_at (max 1 (contourBefore (T.path ω) a t - δ)) (contourBefore (T.path ω) a t) (le_max_left _ _)
      (max_lt (by linarith) (by linarith)) hm.2
    have hst : s < t := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with rfl | hn
      · exact absurd z1 (not_lt.2 hz.2.le)
      · have := P183.after_lt_before (T.path ω) a hn
        have := P183.before_le_after (T.path ω) a t
        linarith [hz.2]
    have h2 := time_gap (T.path ω) a hst
    have h3 : (s : ℝ) < t := hst
    have h4 := (le_max_right _ _).trans_lt hz.1
    refine fin s hs true ?_ ?_
    · rw [abs_lt]; constructor <;> linarith
    · simp only [stateCoordinate, ite_true]
      rw [abs_lt]; constructor <;> linarith
  · have e : stateCoordinate (T.path ω) a t true = contourAfter (T.path ω) a t := by simp [stateCoordinate]
    rw [e] at hm fin ⊢
    obtain ⟨y, y1, y2⟩ := exists_between (lt_min (show contourAfter (T.path ω) a t < contourAfter (T.path ω) a t + δ by linarith) hm.2)
    obtain ⟨s, hs, z, hz, z1, z2⟩ := open_at _ y hm.1 y1 (y2.trans_le (min_le_right _ _))
    have hst : t < s := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with rfl | hn
      · exact absurd z2 (not_lt.2 hz.1.le)
      · have := P183.after_lt_before (T.path ω) a hn
        have := P183.before_le_after (T.path ω) a t
        linarith [hz.1]
    have h2 := time_gap (T.path ω) a hst
    have h3 : (t : ℝ) < s := hst
    have h4 := y2.trans_le (min_le_left _ _)
    refine fin s hs false ?_ ?_
    · rw [abs_lt]; constructor <;> linarith [hz.2]
    · simp only [stateCoordinate, Bool.false_eq_true, ite_false]
      rw [abs_lt]; constructor <;> linarith [hz.2]

end
end CriticalFK.P2010
