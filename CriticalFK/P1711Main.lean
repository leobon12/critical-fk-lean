import CriticalFK.P1700Plan

/-! P1711: `P1700.Gap2` (`StepDrawn`): the outer circle and the jump circles of one step run through occurrences which are read from the path, and
the charts of the pieces are injective on the closed disc. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1711
open S07 S48 S09 P1700

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem point_occ' (a : Side) (r : ℝ) (h : 0 ≤ r ∧ r ≤ contourEnd (T.path ω) a) :
    point T ω (occ (T.path ω) (a, r)) = branchPoint (T.branch ω) a r := by
  unfold occ
  rw [dite_eq_left h]; rfl

theorem label_int {y : LoopDisk} {t u : ℝ} (h : Int.fract t = Int.fract u) : y.label t = y.label u := by
  unfold LoopDisk.label
  rw [← P91.label_fract _ _ t, h, P91.label_fract]

/-- A boundary point of the parent, as a label counted from the target. -/
theorem outer (h : StepGeometry (T.step ω)) : ∃ x ∈ S04.boundaryCircle,
    (∀ q, (T.branch ω).parent.point false q = S04.boundaryLabel (T.disk ω).length x (-q)) ∧
    (∀ q, (T.branch ω).parent.point true q = S04.boundaryLabel (T.disk ω).length x q) ∧
    (T.branch ω).exploration.geometry.trunk 0 = (T.disk ω).1.2 := by
  obtain ⟨x, hx, h1, h2⟩ := h.2.1
  change (T.branch ω).parent = _ at h1
  have hu : ((T.disk ω).1.1.2.2 : Measure ℂ) univ = ENNReal.ofReal 1 := h.1.2.1.2.1
  refine ⟨x, mem_sphere_zero_iff_norm.1 hx, fun q => ?_, fun q => ?_, h2⟩ <;> rw [h1]
  · change S04.boundaryLabel ((T.disk ω).1.1.2.2 : Measure ℂ) x ((if false = true then q else -q) /
      (((T.disk ω).1.1.2.2 : Measure ℂ) univ).toReal) = _
    rw [hu]; simp; rfl
  · change S04.boundaryLabel ((T.disk ω).1.1.2.2 : Measure ℂ) x ((if true = true then q else -q) /
      (((T.disk ω).1.1.2.2 : Measure ℂ) univ).toReal) = _
    rw [hu]; simp; rfl

/-- **The outer circle.** -/
theorem rim_drawn (h : StepGeometry (T.step ω)) (t : ℝ) :
    (T.disk ω).label t = point T ω (occ (T.path ω) (rimAt (T.path ω) t)) := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  obtain ⟨x, hx, p1, p2, p3⟩ := outer h
  have hl : 0 < sidePath (T.path ω) .left 0 := P183.sidePath_pos hb.1 .left (by simpa using hb.1.1)
  have hr : 0 < sidePath (T.path ω) .right 0 := P183.sidePath_pos hb.1 .right (by simpa using hb.1.1)
  have hs : sidePath (T.path ω) .left 0 + sidePath (T.path ω) .right 0 = 1 := h.2.2.2.2.2.2.2.1
  have e0 : (T.disk ω).1.2 = S04.boundaryLabel (T.disk ω).length x (-sidePath (T.path ω) .left 0) :=
    p3.symm.trans ((hb.2.2.1 .left).trans (p1 _))
  have e1 : (T.disk ω).label t = S04.boundaryLabel (T.disk ω).length x (-sidePath (T.path ω) .left 0 + Int.fract t) := by
    have e2 : (T.disk ω).label t = (T.disk ω).label (Int.fract t) := label_int (Int.fract_fract t).symm
    rw [e2]
    unfold LoopDisk.label
    rw [e0]
    exact P114.label_add zero_lt_one h.1.2.1 hx _ _
  have f0 := Int.fract_nonneg t
  have f1 := Int.fract_lt_one t
  rw [e1]
  have key : ∀ (a : Side) (r : ℝ), 0 ≤ r → r ≤ 1 →
      point T ω (occ (T.path ω) (a, r)) = (T.branch ω).parent.point (toBool a) (r * sidePath (T.path ω) a 0) := fun a r h0 h1 => by
    rw [point_occ' a r ⟨h0, h1.trans (P183.one_lt_end hb.1 a).le⟩, P183.point_le_one hb a h0 h1, P183.height_le_one _ a h1]; rfl
  unfold rimAt
  dsimp only
  split_ifs with hc
  · rw [key _ _ (div_nonneg (by linarith) hl.le) ((div_le_one hl).2 (by linarith)), div_mul_cancel₀ _ hl.ne']
    change _ = (T.branch ω).parent.point false _
    rw [p1]; congr 1; ring
  · rw [not_le] at hc
    have e3 : 1 - sidePath (T.path ω) .left 0 = sidePath (T.path ω) .right 0 := by linarith
    rw [e3, key _ _ (div_nonneg (by linarith) hr.le) ((div_le_one hr).2 (by linarith)), div_mul_cancel₀ _ hr.ne']
    change _ = (T.branch ω).parent.point true _
    rw [p2]; congr 1; ring

/-- The fraction of the perimeter of the piece at the label `x`. -/
def frac (c : S05.PinchDisk S05.D) (x : ℝ) : ℝ := Int.fract (if forward c = true then x else -x)

theorem frac_mem (c : S05.PinchDisk S05.D) (x : ℝ) : frac c x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem label_frac (y : LoopDisk) (c : S05.PinchDisk S05.D) (x : ℝ) :
    y.label x = y.label (if forward c = true then frac c x else -frac c x) := by
  refine label_int ?_
  unfold frac
  split_ifs with hf
  · rw [Int.fract_fract]
  · refine Int.fract_eq_fract.2 ⟨-⌊-x⌋, ?_⟩
    have := Int.self_sub_floor (-x)
    push_cast; linarith

theorem circle_image (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) (x : ℝ) :
    T.map ω n ((T.disk (T.shift n ω)).label x) = c.image (frac c x * c.perimeter) := by
  rw [label_frac _ c x]
  exact (h.2.2.2.2.2.2.2.2.2.1 n c hc).2.2.2.1 _ (Ico_subset_Icc_self (frac_mem c x))

/-- **The jump circles.** -/
theorem gate_drawn (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) (x : ℝ) :
    T.map ω n ((T.disk (T.shift n ω)).label x) = point T ω (occ (T.path ω) (gateAt (T.path ω) n x)) := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨a, ha, hJ⟩ := P489.exists_isJ h hc
  rw [circle_image h hc]
  have hy := frac_mem c x
  have hup : decide (0 < sideJump (T.path ω) a c.time) = c.positive := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hJ.pos.symm
  have e : gateAt (T.path ω) n x = (a, P489.crd (T.branch ω) a c.time (if c.positive = true then frac c x else 1 - frac c x)) := by
    unfold gateAt
    rw [ha]
    dsimp only
    rw [hup, hJ.side]
    rfl
  have hs : (if c.positive = true then frac c x else 1 - frac c x) ∈ Icc (0 : ℝ) 1 := by
    split_ifs <;> constructor <;> linarith [hy.1, hy.2]
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hJ.jump
  rw [e, point_occ', P489.aperture_point hb hJ hs]
  · congr 1; split_ifs <;> ring
  · change 0 ≤ P489.crd _ _ _ _ ∧ P489.crd _ _ _ _ ≤ contourEnd (branchPath (T.branch ω)) a
    generalize (if c.positive = true then frac c x else 1 - frac c x) = s at hs
    unfold P489.crd; constructor <;> nlinarith [hs.1, hs.2]

/-- **The charts are injective on the closed disc.** -/
theorem chart_inj (h : StepGeometry (T.step ω)) (hk : ∀ j, RegularDisk (T.disk (T.shift j ω))) {n : ℕ}
    (hn : (T.piece ω n).isSome) : InjOn (T.map ω n) (closedBall 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨a, -, hJ⟩ := P489.exists_isJ h hc
  have off : ∀ z ∈ sphere (0 : ℂ) 1, T.map ω n z ∉ T.map ω n '' ball 0 1 := fun z hz => by
    obtain ⟨x, rfl⟩ := P1637.label_onto (hk n) hz
    rw [gate_drawn h hn, point_eq]
    exact h.2.2.2.2.2.2.2.2.2.2.2.1 n hn _
  intro z hz w hw e
  by_cases h1 : z ∈ sphere (0 : ℂ) 1 <;> by_cases h2 : w ∈ sphere (0 : ℂ) 1
  · obtain ⟨x, rfl⟩ := P1637.label_onto (hk n) h1
    obtain ⟨x', rfl⟩ := P1637.label_onto (hk n) h2
    rw [circle_image h hc, circle_image h hc] at e
    have hp := hJ.jordan.1
    have m : ∀ x, frac c x * c.perimeter ∈ Ico 0 c.perimeter := fun x =>
      ⟨mul_nonneg (frac_mem c x).1 hp.le, mul_lt_of_lt_one_left hp (frac_mem c x).2⟩
    have e2 := mul_right_cancel₀ hp.ne' (hJ.jordan.2.2.2 (m x) (m x') e)
    rw [label_frac _ c x, label_frac _ c x', e2]
  · exact absurd ⟨w, ball_or hw h2, e.symm⟩ (off z h1)
  · exact absurd ⟨z, ball_or hz h1, e⟩ (off w h2)
  · exact (P485.map_chart h hn).inj (ball_or hz h1) (ball_or hw h2) e

/-- **The goal.** -/
theorem Gap2_of : CriticalFK.P1700.Gap2 := fun _ _ _ _ h hk =>
  ⟨rim_drawn h, fun _ hn x => gate_drawn h hn x, fun _ hn => chart_inj h hk hn⟩

end CriticalFK.P1711
#print axioms CriticalFK.P1711.Gap2_of
