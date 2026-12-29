import CriticalFK.P1183
import CriticalFK.P1187Nested
import CriticalFK.P1132Geom
import CriticalFK.P1086Carpet
import InteractingSLE.WangWu.UnboundedComponent

/-! P1209: the countably many charts `w ↦ 1/w + a`, moved into the half-plane. A side
of a wall which may contain the pole is a bounded window in one of them. Tests
off the origin of the chart are tests of the plane with the same variances. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace CriticalFK.P1209
open S10 P801 P1183

/-- The plane without the origin. -/
def hole : Window := punct ⊤

/-- The plane without `a`. -/
def off (a : ℂ) : Window := ⟨{a}ᶜ, isOpen_compl_singleton⟩

theorem mem_hole {w : ℂ} : w ∈ points hole ↔ w ≠ 0 :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem bk_bij (a : ℂ) : IsConformalBijection (bk a) (hole : Set ℂ) (off a) := by
  refine ⟨fun w hw => ((differentiableAt_inv (mem_hole.1 hw)).add_const a).differentiableWithinAt,
    fun w hw => bk_ne a (mem_hole.1 hw), fun w _ w' _ h => inv_injective (add_right_cancel h),
    fun z hz => ⟨(z - a)⁻¹, mem_hole.2 (inv_ne_zero (sub_ne_zero.2 hz)), bk_inv a⟩⟩

/-- A test of the chart, as a test of the plane. -/
def pull (a : ℂ) (χ : Test hole) : PlaneTest := asTest ⊤ (confPushTest (bk_bij a) χ)

theorem coe_pull (a : ℂ) (χ : Test hole) : ⇑(pull a χ) = ⇑(confPushTest (bk_bij a) χ) :=
  Lib.N2_3.coe_asTest _ (subset_univ _)

theorem integral_pull (a : ℂ) (χ : Test hole) (u : ℂ → ℝ) :
    ∫ z, u z * pull a χ z = ∫ w, u (bk a w) * χ w := by
  rw [coe_pull]
  exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (bk_bij a) χ u

theorem mass_pull (a : ℂ) (χ : Test hole) : mass (pull a χ) = ∫ w, χ w := by
  have := integral_pull a χ fun _ => 1
  simpa [mass] using this

/-- Two windows which correspond to each other in the chart `a`. -/
def Match (a : ℂ) (A A' : Window) : Prop := ∀ w, w ≠ 0 → (w ∈ points A' ↔ bk a w ∈ points A)

theorem support_pull {a : ℂ} {A A' : Window} (h : Match a A A') {χ : Test hole}
    (hχ : tsupport χ ⊆ points A') : tsupport (pull a χ) ⊆ points A := by
  rw [coe_pull]
  refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (bk_bij a) χ).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (h w (mem_hole.1 (χ.tsupport_subset hw))).1 (hχ hw)

theorem green_pull {a : ℂ} {A A' : Window} (h : Match a A A') (ha : a ∉ points A)
    (χ : Test hole) :
    greenCov (points A) (pull a χ) (pull a χ) = greenCov (points A') χ χ := by
  have h0 : (0 : ℂ) ∉ tsupport χ := fun h => mem_hole.1 (χ.tsupport_subset h) rfl
  rw [Lib.N21_2.greenCov_remove_point (V := points A') A'.isOpen 0 χ χ h0 h0, coe_pull]
  refine Lib.N4_1.greenCov_subdomain_transport (bk_bij a) (fun w hw => mem_hole.2 hw.2)
    (A'.isOpen.sdiff isClosed_singleton) A.isOpen ?_ χ χ
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (h w hw.2).1 hw.1
  · obtain ⟨w, hw, rfl⟩ := (bk_bij a).2.surjOn (show z ∈ points (off a) from fun h => ha (h ▸ hz))
    exact ⟨w, ⟨(h w (mem_hole.1 hw)).2 hz, mem_hole.1 hw⟩, rfl⟩

theorem green_punct (A : Window) (χ : Test hole) :
    greenCov (points (punct A)) χ χ = greenCov (points A) χ χ := by
  have h0 : (0 : ℂ) ∉ tsupport χ := fun h => mem_hole.1 (χ.tsupport_subset h) rfl
  exact (Lib.N21_2.greenCov_remove_point (V := points A) A.isOpen 0 χ χ h0 h0).symm

/-- The moved side. -/
def sid (a : ℂ) (W : S10.Wall) (s : Side) : Window := sideWindow (mv a W) s

theorem match_sid (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    Match a (sideWindow W s) (sid a W s) := fun _ hw => mv_points a hW s hw

theorem Match.inf {a : ℂ} {A A' B B' : Window} (h : Match a A A') (k : Match a B B') :
    Match a (A ⊓ B) (A' ⊓ B') := fun w hw => and_congr (h w hw) (k w hw)

theorem Match.punct {a : ℂ} {A A' : Window} (h : Match a A A') : Match a A (P1183.punct A') :=
  fun w hw => ⟨fun k => (h w hw).1 k.1, fun k => ⟨(h w hw).2 k, hw⟩⟩

/-- The lift of the chart number `n` into the half-plane. -/
def lft (n : ℕ) : ℂ := ((n : ℝ) : ℂ) * Complex.I

/-- The disc in the chart number `n`. -/
def dsk (n : ℕ) : Window := ⟨ball 0 n, isOpen_ball⟩

theorem lifts_of_dsk {n : ℕ} {U : Window} (h : U ≤ dsk n) : P1187.Lifts (lft n) U := by
  intro z hz
  have h1 : ‖z‖ < n := by simpa [dsk] using h hz
  have h2 := (abs_le.1 (Complex.abs_im_le_norm z)).1
  show 0 < (z + ((n : ℝ) : ℂ) * Complex.I).im
  simp; linarith

theorem bdd_of_dsk {n : ℕ} {U : Window} (h : U ≤ dsk n) : Bornology.IsBounded (points U) :=
  isBounded_ball.subset h

/-- In a chart where the side is bounded, its image does not contain the pole. -/
theorem off_of_dsk {n : ℕ} {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side}
    (h : sid a W s ≤ dsk n) : pt a ∉ W.side s := by
  intro ha
  have ho : IsOpen (W.side s) := by
    cases s
    · exact P205.isOpen_left W
    · exact P206.isOpen_right W
  have h1 : ∀ᶠ w : ℂ in 𝓝[≠] 0, a + w ∈ points (sideWindow W s) := by
    rw [P206.points_side]
    have hc : Tendsto (fun w : ℂ => a + w) (𝓝[≠] 0) (𝓝 a) := by
      have : Tendsto (fun w : ℂ => a + w) (𝓝 0) (𝓝 (a + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.eventually ((ho.preimage OnePoint.continuous_coe).mem_nhds ha)
  have h2 : ∀ᶠ w : ℂ in 𝓝[≠] 0, (n : ℝ) < ‖w⁻¹‖ :=
    (tendsto_norm_inv_nhdsNE_zero_atTop).eventually_gt_atTop _
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have h5' : w ≠ 0 := h5
  have h6 : w⁻¹ ∈ points (sid a W s) :=
    (match_sid a hW s _ (inv_ne_zero h5')).2 (by rwa [bk, inv_inv, add_comm])
  have h7 : ‖w⁻¹‖ < n := by simpa [dsk] using h h6
  exact lt_asymm h4 h7

theorem sid_disk {n : ℕ} {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side}
    (h : sid a W s ≤ dsk n) : S43.BoundedDisk (sid a W s) := by
  have e : onSphere (sideWindow (mv a W) s) = (mv a W).side s := by
    show pt '' points _ = _
    rw [P206.points_side]
    rw [P1086.image_preimage_pt, sdiff_eq_left, disjoint_singleton_right]
    rw [mv_side a hW, pole_mem_iff]
    exact off_of_dsk hW h
  exact ⟨⟨_, e.symm ▸ (P205.sideChart_spec (mv_valid a hW) s).1.1⟩, bdd_of_dsk h⟩

/-- Every side is bounded in one of the countably many charts. -/
theorem exists_index {W : S10.Wall} (hW : W.Valid) (s : Side) :
    ∃ k n : ℕ, sid (rationalPoint k) W s ≤ dsk n := by
  obtain ⟨a, ha⟩ := exists_pole hW s
  have ho : IsOpen {z : ℂ | pt z ∉ closure (W.side s)} :=
    isClosed_closure.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨k, hk⟩ := P202.denseRange_rationalPoint.exists_mem_open ho ⟨a, ha⟩
  obtain ⟨R, hR⟩ := (mv_bounded hW hk).2.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact ⟨k, n, fun w hw => ball_subset_ball hn.le (hR hw)⟩

theorem measurable_sid (a : ℂ) (s : Side) : Measurable fun W : S10.Wall => sid a W s :=
  (P206.measurable_sideWindow s).comp (P1063.measurable_mapWall (Lib.SphereTopology.toPole a))

end CriticalFK.P1209
