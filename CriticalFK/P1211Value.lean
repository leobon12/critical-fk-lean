import CriticalFK.P1211Geo

/-! P1211, 5: the height function of the first layer. It is locally constant on the cells,
measurable, and within one step of the height of the base. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1065 P209

section Value
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W)
  {s : Side} {κ : ℕ → ℝ} {c : ℝ}
include hS hW

theorem value_cell {n : ℕ} {X : S10.Wall} {u : Side} (hX : ChildAt S W s n X u) {z : ℂ}
    (hz : pt z ∈ X.side u) : childValue S W s κ c z = κ n := by
  have h : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u := ⟨n, X, u, hX, hz⟩
  rw [childValue, dite_eq_left h]
  obtain ⟨Y, v, hY, hzY⟩ := Nat.find_spec h
  rw [(child_unique hS hW hX hY hz hzY).2.2]

/-- Near a point of a cell the height is constant. -/
theorem value_near {z : ℂ} (hz : pt z ∈ region S W s) :
    ∀ᶠ w in 𝓝 z, childValue S W s κ c w = childValue S W s κ c z := by
  obtain ⟨n, X, u, hX, hzX⟩ := hz
  have ho : IsOpen (pt ⁻¹' X.side u) :=
    (sides (hS.1 X ⟨n, hX.1⟩).1 u).openA.preimage OnePoint.continuous_coe
  filter_upwards [ho.mem_nhds hzX] with w hw
  rw [value_cell hS hW hX hw, value_cell hS hW hX hzX]

theorem value_harmonic : Harmonic (points (childWindow S W s)) (childValue S W s κ c) := by
  intro z hz
  rw [points_child hS] at hz
  exact (InnerProductSpace.harmonicAt_congr_nhds (value_near hS hW hz)).2
    (InnerProductSpace.harmonicAt_const _)

theorem value_measurable : Measurable (childValue S W s κ c) := by
  intro B _
  have hR : IsOpen (pt ⁻¹' region S W s) := (region_open hS W s).preimage OnePoint.continuous_coe
  have h1 : IsOpen (pt ⁻¹' region S W s ∩ childValue S W s κ c ⁻¹' B) :=
    isOpen_iff_mem_nhds.2 fun z ⟨hz, hzB⟩ => by
      filter_upwards [hR.mem_nhds hz, value_near (κ := κ) (c := c) hS hW hz] with w h2 h3
      exact ⟨h2, by rw [mem_preimage, h3]; exact hzB⟩
  have h2 : childValue S W s κ c ⁻¹' B = (pt ⁻¹' region S W s ∩ childValue S W s κ c ⁻¹' B) ∪
      ((pt ⁻¹' region S W s)ᶜ ∩ {_z | c ∈ B}) := by
    ext z
    by_cases hz : pt z ∈ region S W s
    · simp [hz]
    · have : childValue S W s κ c z = c := dite_eq_right hz
      simp [hz, this]
  rw [h2]
  exact h1.measurableSet.union (hR.measurableSet.compl.inter (MeasurableSet.const _))

omit hS hW in
theorem value_bound (hκ : ∀ n X, S n = some X → DirectChild S W s X →
      κ n = c + 2 * heightGap ∨ κ n = c - 2 * heightGap) (z : ℂ) :
    |childValue S W s κ c z - c| ≤ 2 * heightGap := by
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  rw [childValue]
  split_ifs with h
  · obtain ⟨X, u, hX, -⟩ := Nat.find_spec h
    rcases hκ _ X hX.1 hX.2.1 with e | e
    · rw [e, add_sub_cancel_left, abs_of_pos hp]
    · rw [e, show c - 2 * heightGap - c = -(2 * heightGap) by ring, abs_neg, abs_of_pos hp]
  · rw [sub_self, abs_zero]; exact hp.le

/-- The mean of a nonnegative test is within one step. -/
theorem value_mean (hκ : ∀ n X, S n = some X → DirectChild S W s X →
      κ n = c + 2 * heightGap ∨ κ n = c - 2 * heightGap) {V : Window} (φ : Test V)
    (hφ : ∀ z, 0 ≤ φ z) :
    |(∫ z, childValue S W s κ c z * φ z) - c * ∫ z, φ z| ≤ 2 * heightGap * ∫ z, φ z := by
  have hi : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hb := value_bound (S := S) (W := W) (s := s) (κ := κ) (c := c) hκ
  have h1 : Integrable fun z => (childValue S W s κ c z - c) * φ z :=
    hi.bdd_mul (c := 2 * heightGap)
      ((value_measurable hS hW).sub_const c).aestronglyMeasurable (ae_of_all _ hb)
  have h2 : (∫ z, childValue S W s κ c z * φ z) - c * ∫ z, φ z =
      ∫ z, (childValue S W s κ c z - c) * φ z := by
    have h3 : ∫ z, childValue S W s κ c z * φ z =
        ∫ z, ((childValue S W s κ c z - c) * φ z + c * φ z) :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [h3, integral_add h1 (hi.const_mul c), integral_const_mul]; ring
  rw [h2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hφ z)]
  exact mul_le_mul_of_nonneg_right (hb z) (hφ z)

end Value
end CriticalFK.P1211
