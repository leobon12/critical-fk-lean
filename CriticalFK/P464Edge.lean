import CriticalFK.P464Arg
import CriticalFK.P464Pock

/-! P464, `Q13_grid`, 14: **the splitting by the extra line** `edge_cut`: right pockets with the data `(-2λ, -λ)`, left pockets with the data `(λ, 0)` or `0`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open IGBlueprint.Lib.N4_5J (PointMean)
open scoped ENNReal Classical
namespace CriticalFK.P464

/-- The base point of a left pocket. -/
def ar (n : ℕ) (c : Curve) (x : ℝ) : ℝ := (value (kw we (.left, n) c (realPt x))).re

/-- All base points are to the right of the mark `-1`. -/
def K1 (n : ℕ) : Set Curve := {c | ∀ q : ℚ, (q : ℝ) < 0 → -1 ≤ ar n c q}
/-- All base points are to the left of the mark `-1`. -/
def K2 (n : ℕ) : Set Curve := {c | ∀ q : ℚ, (q : ℝ) < 0 → ar n c q ≤ -1}

/-- The base point `-1` in the pocket. -/
def x0 (n : ℕ) (c : Curve) : ℝ := (⨆ q : ℚ, if (q : ℝ) < 0 ∧ ar n c q < -1 then ((q : ℝ) : EReal) else ⊥).toReal

theorem ar_meas (n : ℕ) (x : ℝ) : Measurable fun c => ar n c x :=
  Complex.measurable_re.comp (Lib.N34_4.OfChordMeas.measurable_value.comp (kw_meas we_legal _ _))

theorem x0_meas (n : ℕ) : Measurable (x0 n) := by
  refine measurable_ereal_toReal.comp (Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const)
  exact (MeasurableSet.const _).inter (measurableSet_lt (ar_meas n q) measurable_const)

theorem K1_meas (n : ℕ) : MeasurableSet (K1 n) := by
  have e : K1 n = ⋂ q : ℚ, {c | (q : ℝ) < 0 → -1 ≤ ar n c q} := by ext; simp [K1]
  rw [e]
  exact MeasurableSet.iInter fun q => (MeasurableSet.const _).imp (measurableSet_le measurable_const (ar_meas n q))

theorem K2_meas (n : ℕ) : MeasurableSet (K2 n) := by
  have e : K2 n = ⋂ q : ℚ, {c | (q : ℝ) < 0 → ar n c q ≤ -1} := by ext; simp [K2]
  rw [e]
  exact MeasurableSet.iInter fun q => (MeasurableSet.const _).imp (measurableSet_le (ar_meas n q) measurable_const)

theorem left_ray {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by simp [Side.ray, Side.sign]
theorem right_ray {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by simp [Side.ray, Side.sign]

section Left
variable {n : ℕ} {c : Curve} (h : c ∈ okw we (.left, n))
include h

theorem ar_eq (x : ℝ) : ar n c x = (qk we .left n c).atReal x := by unfold ar; rw [kw_eq h]; rfl

theorem side_left : (qk we .left n c).side = .left := h.1.2.1

theorem ar_mono : StrictMonoOn (ar n c) (Iio 0) := by
  have h1 := N5_2Fin.atReal_mono h.1.1
  rw [side_left h] at h1
  intro x hx y hy hxy
  rw [ar_eq h, ar_eq h]
  exact h1 (left_ray.2 hx) (left_ray.2 hy) hxy

theorem ar_cont : ContinuousOn (ar n c) (Iio 0) := by
  have h1 := N5_3Fin.atReal_cont h.1.1
  rw [side_left h] at h1
  exact (h1.mono fun x hx => left_ray.2 hx).congr fun x _ => ar_eq h x

theorem ar_neg {x : ℝ} (hx : x < 0) : ar n c x < 0 := by
  have h1 := atReal_mem h.1.1 (x := x) (by rw [side_left h]; exact left_ray.2 hx)
  rw [side_left h] at h1
  rw [ar_eq h]; exact left_ray.1 h1

/-- The case where the pocket has the mark `-1` on its base. -/
theorem x0_spec (h1 : c ∉ K1 n) (h2 : c ∉ K2 n) : x0 n c < 0 ∧ ar n c (x0 n c) = -1 := by
  obtain ⟨a, ha, ha'⟩ : ∃ q : ℚ, (q : ℝ) < 0 ∧ ar n c q < -1 := by simpa [K1] using h1
  obtain ⟨b, hb, hb'⟩ : ∃ q : ℚ, (q : ℝ) < 0 ∧ -1 < ar n c q := by simpa [K2] using h2
  have hab : (a : ℝ) < b := (ar_mono h).lt_iff_lt ha hb |>.1 (ha'.trans hb')
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab.le ((ar_cont h).mono fun x hx => hx.2.trans_lt hb) ⟨ha'.le, hb'.le⟩
  have hy0 : y < 0 := hy.2.trans_lt hb
  have key : ∀ q : ℚ, ((q : ℝ) < 0 ∧ ar n c q < -1) ↔ (q : ℝ) < y := fun q => by
    constructor
    · rintro ⟨h3, h4⟩; exact (ar_mono h).lt_iff_lt h3 hy0 |>.1 (by rw [he]; exact h4)
    · intro h3; exact ⟨h3.trans hy0, by rw [← he]; exact ar_mono h (h3.trans hy0) hy0 h3⟩
  have hs : (⨆ q : ℚ, if (q : ℝ) < 0 ∧ ar n c q < -1 then ((q : ℝ) : EReal) else ⊥) = (y : EReal) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun t ht => ?_)
    · split_ifs with h3
      · exact EReal.coe_le_coe_iff.2 ((key q).1 h3).le
      · exact bot_le
    · obtain ⟨q, h3, h4⟩ := EReal.lt_iff_exists_rat_btwn.1 ht
      refine h3.trans_le (le_iSup_of_le q ?_)
      rw [ite_eq_left ((key q).2 (EReal.coe_lt_coe_iff.1 h4))]
  have : x0 n c = y := by unfold x0; rw [hs, EReal.toReal_coe]
  rw [this]; exact ⟨hy0, he⟩

/-- The heights of a left pocket. -/
theorem heights_left {x : ℝ} (hx : x ≠ 0) (hx' : x < 0 → ar n c x ≠ -1) : (qk we .left n c).pocketHeights we 4 x =
    if x < 0 ∧ ar n c x < -1 then -Real.pi else -(Real.pi / 2) := by
  unfold Pocket.pocketHeights
  rw [side_left h]
  by_cases hs : x < 0
  · rw [ite_eq_left (left_ray.2 hs), we_heights, ← ar_eq h]
    by_cases h3 : ar n c x < -1
    · rw [ite_eq_left h3, ite_eq_left ⟨hs, h3⟩]
    · rw [ite_eq_right h3, ite_eq_left (ar_neg h hs), ite_eq_right fun h => h3 h.2]
  · rw [ite_eq_right fun h => hs (left_ray.1 h), ite_eq_right fun h => hs h.1, lam_four]
    simp [Side.sign]

theorem changes_left {x : ℝ} (hx : x ∉ (qk we .left n c).changes we) : x ≠ 0 ∧ (x < 0 → ar n c x ≠ -1) := by
  refine ⟨fun h0 => hx (h0 ▸ mem_insert _ _), fun h1 h2 => hx (mem_insert_of_mem _ ⟨?_, ?_⟩)⟩
  · rw [side_left h]; exact left_ray.2 h1
  · rw [← ar_eq h, h2]; exact we_marks.2 (Or.inr rfl)

/-- The mean in a left pocket. -/
theorem mean_left {m : ℂ → ℝ} (hm : PointMean 4 we (qk we .left n c) m) {v a : ℝ}
    (hv : ∀ x, x ∉ (qk we .left n c).changes we → x ≠ v ∧ (if x < 0 ∧ ar n c x < -1 then -Real.pi else -(Real.pi / 2)) =
      a * (if x < v then Real.pi else 0) - Real.pi / 2) {z : ℂ} (hz : z ∈ H) :
    m (localCoord (kw we (.left, n) c) z) = a * (z - v).arg - Real.pi / 2 := by
  obtain ⟨u, hu, he⟩ := hm
  have h1 := he z hz
  rw [chi_four, zero_mul, add_zero] at h1
  rw [kw_eq h, h1]
  have h2 := tri_ext a 0 0 (-(Real.pi / 2)) v v (g := (qk we .left n c).pocketHeights we 4) (S := (qk we .left n c).changes we) (fun x hx => by
    obtain ⟨h3, h4⟩ := changes_left h hx
    refine ⟨(hv x hx).1, h3, (hv x hx).1, ?_⟩
    rw [heights_left h h3 h4, (hv x hx).2]; ring)
  refine (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension (N4_5J.changes_finite h.1.1 _) h2 hu hz).trans ?_
  unfold tri; ring

theorem mean_K0 {m : ℂ → ℝ} (hm : PointMean 4 we (qk we .left n c) m) (h1 : c ∉ K1 n) (h2 : c ∉ K2 n) {z : ℂ} (hz : z ∈ H) :
    m (localCoord (kw we (.left, n) c) (z + x0 n c)) = -(1 / 2) * z.arg - Real.pi / 2 := by
  obtain ⟨h3, h4⟩ := x0_spec h h1 h2
  have := mean_left h hm (v := x0 n c) (a := -(1 / 2)) (fun x hx => by
    obtain ⟨h5, h6⟩ := changes_left h hx
    refine ⟨fun e => h6 (e ▸ h3) (e ▸ h4), ?_⟩
    have key : (x < 0 ∧ ar n c x < -1) ↔ x < x0 n c := by
      constructor
      · rintro ⟨h7, h8⟩; exact (ar_mono h).lt_iff_lt h7 h3 |>.1 (by rw [h4]; exact h8)
      · intro h7; exact ⟨h7.trans h3, by rw [← h4]; exact ar_mono h (h7.trans h3) h3 h7⟩
    simp only [key]; split_ifs <;> ring) (z := z + x0 n c) (by show 0 < (z + x0 n c).im; have h : 0 < z.im := hz; simpa using h)
  rw [this, add_sub_cancel_right]

theorem mean_K1 {m : ℂ → ℝ} (hm : PointMean 4 we (qk we .left n c) m) (h1 : c ∈ K1 n) {z : ℂ} (hz : z ∈ H) :
    m (localCoord (kw we (.left, n) c) z) = -(Real.pi / 2) := by
  have := mean_left h hm (v := 0) (a := 0) (fun x hx => by
    obtain ⟨h5, h6⟩ := changes_left h hx
    refine ⟨h5, ?_⟩
    rw [ite_eq_right]
    · ring
    · rintro ⟨h7, h8⟩
      obtain ⟨q, h9, h10⟩ := exists_rat_btwn (show x - 1 < x by linarith)
      have := ar_mono h (h10.trans h7) h7 h10
      linarith [h1 q (h10.trans h7)]) hz
  rw [this]; ring

theorem mean_K2 {m : ℂ → ℝ} (hm : PointMean 4 we (qk we .left n c) m) (h1 : c ∈ K2 n) {z : ℂ} (hz : z ∈ H) :
    m (localCoord (kw we (.left, n) c) z) = -(1 / 2) * z.arg - Real.pi / 2 := by
  have := mean_left h hm (v := 0) (a := -(1 / 2)) (fun x hx => by
    obtain ⟨h5, h6⟩ := changes_left h hx
    refine ⟨h5, ?_⟩
    have key : (x < 0 ∧ ar n c x < -1) ↔ x < 0 := by
      refine ⟨fun h => h.1, fun h7 => ⟨h7, ?_⟩⟩
      obtain ⟨q, h9, h10⟩ := exists_rat_btwn h7
      exact (ar_mono h h7 h10 h9).trans_le (h1 q h10)
    simp only [key]; split_ifs <;> ring) hz
  rw [this, Complex.ofReal_zero, sub_zero]

end Left

/-- The mean in a right pocket. -/
theorem mean_right {n : ℕ} {c : Curve} (h : c ∈ okw we (.right, n)) {m : ℂ → ℝ} (hm : PointMean 4 we (qk we .right n c) m) {z : ℂ} (hz : z ∈ H) :
    m (localCoord (kw we (.right, n) c) z) = 1 / 2 * z.arg := by
  have hs : (qk we .right n c).side = .right := h.1.2.1
  obtain ⟨u, hu, he⟩ := hm
  have h1 := he z hz
  rw [chi_four, zero_mul, add_zero] at h1
  rw [kw_eq h, h1]
  have h2 := tri_ext 0 (1 / 2) 0 0 0 0 (g := (qk we .right n c).pocketHeights we 4) (S := (qk we .right n c).changes we) (fun x hx => by
    have h3 : x ≠ 0 := fun h0 => hx (h0 ▸ mem_insert _ _)
    refine ⟨h3, h3, h3, ?_⟩
    unfold Pocket.pocketHeights
    rw [hs]
    by_cases h4 : 0 < x
    · have h5 := atReal_mem h.1.1 (x := x) (by rw [hs]; exact right_ray.2 h4)
      rw [hs] at h5
      have h6 := right_ray.1 h5
      rw [ite_eq_left (right_ray.2 h4), we_heights, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
    · have h4' : x < 0 := lt_of_le_of_ne (not_lt.1 h4) h3
      rw [ite_eq_right fun h => h4 (right_ray.1 h), lam_four, ite_eq_left h4']; simp [Side.sign]; ring)
  refine (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension (N4_5J.changes_finite h.1.1 _) h2 hu hz).trans ?_
  unfold tri; ring

end CriticalFK.P464
