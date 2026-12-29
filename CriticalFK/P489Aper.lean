import CriticalFK.P228Contour
import CriticalFK.P187Contour
import CriticalFK.P485Tree
import CriticalFK.P114Shift

/-! P489: positions in an aperture, read through the image of the jump disk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S07 S09 S48

/-- The jump disk `c` belongs to a jump of the side `a`. -/
structure IsJ (β : CriticalBranch) (c : S05.PinchDisk S05.D) (a : Side) : Prop where
  side : toBool a = c.side
  comp : jumpComponent β c.time a = some c
  jump : IsJump (branchPath β) (c.time, a)
  per : c.perimeter = |sideJump (branchPath β) a c.time|
  pos : c.positive = true ↔ 0 < sideJump (branchPath β) a c.time
  jordan : JordanJump c

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem exists_isJ (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) :
    ∃ a, jumpEnumeration (T.path ω) n = some (c.time, a) ∧ IsJ (T.branch ω) c a := by
  have hM : MatchedJumps (T.branch ω) := h.2.2.2.2.2.2.1
  have hG : JumpGeometry (T.branch ω) := h.2.2.2.2.2.1
  change (match jumpEnumeration (T.path ω) n with
    | none => none
    | some j => jumpComponent (T.branch ω) j.1 j.2) = some c at hc
  rcases hj : jumpEnumeration (T.path ω) n with _ | ⟨t, a⟩
  · rw [hj] at hc; exact absurd hc (by simp)
  · rw [hj] at hc
    change jumpComponent (T.branch ω) t a = some c at hc
    have hc' := hc
    unfold jumpComponent at hc
    split_ifs at hc with hx
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec hx
    rw [h1] at hc
    obtain rfl := Option.some.inj hc
    obtain ⟨a', ha, h4, h5, h6⟩ := hM.1 _ _ h1
    have e : a' = a := by
      rw [h3] at ha
      cases a <;> cases a' <;> first | rfl | exact absurd ha (by simp [S07.toBool])
    subst e
    exact ⟨a', by rw [h2], ha, h2 ▸ hc', h4, h5, h6, (hG _ _ h1).1⟩

/-- Every jump has a piece. -/
theorem exists_piece (h : StepGeometry (T.step ω)) {t : ℝ≥0} {a : Side} (hj : IsJump (T.path ω) (t, a)) :
    ∃ n c, T.piece ω n = some c ∧ c.time = t ∧ c.side = toBool a := by
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 (T.path ω)).1 (t, a)).1 hj
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.2.2.2.2.2.2.2.2.1 n (by
    change (jumpEnumeration (T.path ω) n).isSome; rw [hn]; rfl))
  obtain ⟨a', h1, h2⟩ := exists_isJ h hc
  have h3 := Option.some.inj (hn.symm.trans h1)
  simp only [Prod.mk.injEq] at h3
  exact ⟨n, c, hc, h3.1.symm, by rw [← h2.side, h3.2]⟩

section aperture
variable {β : CriticalBranch} {c : S05.PinchDisk S05.D} {a : Side}

theorem IsJ.neg (h : IsJ β c a) (hc : c.positive = false) :
    c.perimeter = sideLeft (branchPath β) a c.time - sidePath (branchPath β) a c.time ∧
      sideJump (branchPath β) a c.time < 0 := by
  have h1 : ¬ 0 < sideJump (branchPath β) a c.time := fun h' => by rw [h.pos.2 h'] at hc; cases hc
  have h2 := lt_of_le_of_ne (not_lt.1 h1) h.jump.2.2
  refine ⟨?_, h2⟩
  rw [h.per, abs_of_neg h2]; unfold sideJump; ring

theorem IsJ.posi (h : IsJ β c a) (hc : c.positive = true) :
    c.perimeter = sidePath (branchPath β) a c.time - sideLeft (branchPath β) a c.time ∧
      0 < sideJump (branchPath β) a c.time := by
  have h1 := h.pos.1 hc
  exact ⟨by rw [h.per, abs_of_pos h1]; rfl, h1⟩

/-- The coordinate of the point `s` of the aperture. -/
def crd (β : CriticalBranch) (a : Side) (t : ℝ≥0) (s : ℝ) : ℝ :=
  (1 - s) * contourBefore (branchPath β) a t + s * contourAfter (branchPath β) a t

/-- The image of the aperture is the image of the jump disk. -/
theorem aperture_point (hb : LabelInput β) (h : IsJ β c a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    branchPoint β a (crd β a c.time s) = c.image ((if c.positive then s else 1 - s) * c.perimeter) := by
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have key : EqOn (fun s => branchPoint β a (crd β a c.time s))
      (fun s => c.image ((if c.positive then s else 1 - s) * c.perimeter)) (Ioo 0 1) := by
    intro s hs
    have e1 : contourBefore (branchPath β) a c.time < crd β a c.time s := by unfold crd; nlinarith [hs.1, hs.2]
    have e2 : crd β a c.time s < contourAfter (branchPath β) a c.time := by unfold crd; nlinarith [hs.1, hs.2]
    have e3 := P228.height_param hb.1 (a := a) h.jump.2.1 ⟨hs.1.le, hs.2.le⟩
    change contourHeight _ a (crd β a c.time s) = _ at e3
    dsimp only
    rw [branchPoint, dite_eq_left ⟨by linarith, by linarith⟩]
    unfold occurrenceImage
    simp only [P183.time_eq _ a e1.le e2.le, e1, e2, and_self, ite_true, h.comp, e3]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    congr 1
    rcases hc : c.positive with _ | _
    · rw [(h.neg hc).1]; simp; ring
    · rw [(h.posi hc).1]; simp; ring
  have hp := h.jordan.1
  refine EqOn.of_subset_closure key (t := Icc 0 1) ?_ ?_ Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one]) hs
  · refine (hb.2.2.2 a).2.comp (by unfold crd; fun_prop) fun s hs => ?_
    unfold crd; constructor <;> nlinarith [hs.1, hs.2]
  · refine h.jordan.2.1.comp ?_ fun s hs => ?_
    · split_ifs <;> fun_prop
    · split_ifs <;> constructor <;> nlinarith [hs.1, hs.2]

theorem crd_height (hb : LabelInput β) (h : IsJ β c a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    contourHeight (branchPath β) a (crd β a c.time s) =
      (1 - s) * sideLeft (branchPath β) a c.time + s * sidePath (branchPath β) a c.time :=
  P228.height_param hb.1 h.jump.2.1 hs

theorem crd_surj (hb : LabelInput β) (h : IsJ β c a) {r : ℝ}
    (hr : r ∈ Icc (contourBefore (branchPath β) a c.time) (contourAfter (branchPath β) a c.time)) :
    ∃ s ∈ Icc (0 : ℝ) 1, r = crd β a c.time s := by
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have hd : 0 < contourAfter (branchPath β) a c.time - contourBefore (branchPath β) a c.time := by linarith
  refine ⟨(r - contourBefore (branchPath β) a c.time) /
    (contourAfter (branchPath β) a c.time - contourBefore (branchPath β) a c.time),
    ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩, ?_⟩
  unfold crd; field_simp; ring

/-- The trunk passes through the root of a jump disk. -/
theorem trunk_jump (hb : LabelInput β) (h : IsJ β c a) :
    β.exploration.geometry.trunk c.time = c.image 0 ∧ β.exploration.geometry.trunk c.time = c.image c.perimeter := by
  have h1 := P183.point_state hb a false h.jump.2.1 (fun _ => h.jump.1)
  have h2 := aperture_point hb h (s := 0) ⟨le_rfl, zero_le_one⟩
  have h3 : crd β a c.time 0 = stateCoordinate (branchPath β) a c.time false := by simp [crd, stateCoordinate]
  rw [h3, h1] at h2
  have h4 := h.jordan.2.2.1
  rcases hc : c.positive with _ | _ <;> rw [hc] at h2 <;> simp at h2
  · exact ⟨h2.trans h4.symm, h2⟩
  · exact ⟨h2, h2.trans h4⟩

/-- Positions before a negative jump. -/
theorem state_neg (hb : LabelInput β) (h : IsJ β c a) (hc : c.positive = false) {x : ℝ}
    (h1 : sidePath (branchPath β) a c.time ≤ x) (h2 : x ≤ sideLeft (branchPath β) a c.time) :
    Bstate β a c.time false x = c.image (x - sidePath (branchPath β) a c.time) := by
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have hp := h.jordan.1
  obtain ⟨n1, n2⟩ := h.neg hc
  set s := (sideLeft (branchPath β) a c.time - x) / c.perimeter
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩
  have es : s * c.perimeter = sideLeft (branchPath β) a c.time - x := div_mul_cancel₀ _ hp.ne'
  have hx : contourHeight (branchPath β) a (crd β a c.time s) = x := by
    rw [crd_height hb h hs]
    have : sidePath (branchPath β) a c.time = sideLeft (branchPath β) a c.time - c.perimeter := by linarith
    rw [this]; linear_combination -es
  have hr1 : contourBefore (branchPath β) a c.time ≤ crd β a c.time s := by unfold crd; nlinarith [hs.1, hs.2]
  have hr2 : crd β a c.time s ≤ contourAfter (branchPath β) a c.time := by unfold crd; nlinarith [hs.1, hs.2]
  have hx0 : 0 ≤ x := (P183.sidePath_nonneg hb.1 a _).trans h1
  have key : ∀ r ∈ Icc (contourBefore (branchPath β) a c.time) (crd β a c.time s), x ≤ contourHeight (branchPath β) a r := by
    intro r hr
    obtain ⟨s', hs', rfl⟩ := crd_surj hb h ⟨hr.1, hr.2.trans hr2⟩
    have : s' ≤ s := by
      by_contra hlt
      have := hr.2; unfold crd at this; nlinarith
    rw [crd_height hb h hs', ← hx, crd_height hb h hs]
    nlinarith
  have e1 : Bstate β a c.time false x = S09.B β a (crd β a c.time s) x := by
    unfold Bstate stateCoordinate
    rw [ite_eq_right (by simp)]
    exact P187.transmit hb a (by linarith) hr1 (by linarith) hx0 key
  rw [e1, ← P183.point_eq_B hb a (r := crd β a c.time s) ⟨by linarith, le_rfl, by linarith, hx, fun q hq => ?_⟩,
    aperture_point hb h hs, hc]
  · simp only [Bool.false_eq_true, ite_false]
    congr 1; linear_combination -es + n1
  · rw [le_antisymm hq.2 hq.1, hx]

/-- Positions after a positive jump. -/
theorem state_pos' (hb : LabelInput β) (h : IsJ β c a) (hc : c.positive = true) {x : ℝ}
    (h1 : sideLeft (branchPath β) a c.time ≤ x) (h2 : x ≤ sidePath (branchPath β) a c.time) :
    Bstate β a c.time true x = c.image (x - sideLeft (branchPath β) a c.time) := by
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have hp := h.jordan.1
  obtain ⟨n1, n2⟩ := h.posi hc
  set s := (x - sideLeft (branchPath β) a c.time) / c.perimeter
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩
  have es : s * c.perimeter = x - sideLeft (branchPath β) a c.time := div_mul_cancel₀ _ hp.ne'
  have hx : contourHeight (branchPath β) a (crd β a c.time s) = x := by
    rw [crd_height hb h hs]
    have : sidePath (branchPath β) a c.time = sideLeft (branchPath β) a c.time + c.perimeter := by linarith
    rw [this]; linear_combination es
  have hr1 : contourBefore (branchPath β) a c.time ≤ crd β a c.time s := by unfold crd; nlinarith [hs.1, hs.2]
  have hr2 : crd β a c.time s ≤ contourAfter (branchPath β) a c.time := by unfold crd; nlinarith [hs.1, hs.2]
  unfold Bstate stateCoordinate
  rw [ite_eq_left rfl, ← P183.point_eq_B hb a (r := crd β a c.time s) ⟨by linarith, hr2, by linarith, hx, fun q hq => ?_⟩,
    aperture_point hb h hs, hc]
  · simp only [ite_true]; rw [es]
  · obtain ⟨s', hs', rfl⟩ := crd_surj hb h ⟨hr1.trans hq.1, hq.2⟩
    have : s ≤ s' := by
      by_contra hlt
      have := hq.1; unfold crd at this; nlinarith
    rw [crd_height hb h hs', ← hx, crd_height hb h hs]
    nlinarith

end aperture

end CriticalFK.P489
