import CriticalFK.P619Dil
import CriticalFK.P619Rad
import CriticalFK.P44Tail
import CriticalFK.P99Limit
import CriticalFK.P44Coupling
import CriticalFK.P47Limit

/-! P619: a small positive moment of the critical area of the lateral field in a slab, uniform in the place of the slab. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S01

theorem good : ∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (lateralCritical ω) ∧ GoodChaos deletedPlane (criticalCylinderMeasure ω) :=
  P47.criticalCylinder_good P94.E2_1_proved P44.U2_2_Coupling_of

theorem L25 : S01.L2_5 := P47.L2_5_of P94.E2_1_proved

/-- `xy ≤ x² + y²` for powers. -/
theorem mul_rpow_split (x y : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) : (x * y) ^ p ≤ x ^ (2 * p) + y ^ (2 * p) := by
  have hm : ∀ z : ℝ≥0∞, (z * z) ^ p = z ^ (2 * p) := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_add_of_nonneg _ _ hp hp, two_mul]
  rcases le_total x y with h | h
  · calc (x * y) ^ p ≤ (y * y) ^ p := by gcongr
      _ = y ^ (2 * p) := hm y
      _ ≤ _ := le_add_self
  · calc (x * y) ^ p ≤ (x * x) ^ p := by gcongr
      _ = x ^ (2 * p) := hm x
      _ ≤ _ := le_self_add

/-- The radial part is bounded on compacts by `osc` at 0. -/
theorem radial_osc {a : ℝ} (ha : 0 ≤ a) {ω : ShapeSample} (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) {s : ℝ} {n : ℕ} (hs : |s| ≤ n) :
    ENNReal.ofReal (Real.exp (a * radialDeficit 0 ω s)) ≤ osc a 0 n ω := by
  have h0 : radialDeficit 0 ω 0 = 0 := by simp [radialDeficit, MoT.S03S2.condPos_zero hω.1]
  have h := osc_spec ha hω (t := 0) (s := s) (n := n) (by constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2])
  have h1 : 0 ≤ radialDeficit 0 ω s := by unfold radialDeficit; split_ifs <;> exact MoT.condPos_nonneg _ _ _ _
  rwa [h0, sub_zero, abs_of_nonneg h1] at h

/-- On a bounded set the lateral mass is at most the mass with the radial part times the exponential of the radial part. -/
theorem lateral_le_cyl {ω : ShapeSample} (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) {n : ℕ} {S : Set ℂ} (hS : MeasurableSet S)
    (hSn : ∀ z ∈ S, |Real.log ‖z‖| ≤ n) : lateralCritical ω S ≤ osc 2 0 n ω * criticalCylinderMeasure ω S := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))) :=
    (((P47.measurable_radial_plane 0).comp (measurable_const.prodMk measurable_id)).const_mul (-2)).exp.ennreal_ofReal
  rw [criticalCylinderMeasure, withDensity_apply _ hS, ← lintegral_const_mul _ hm, ← setLIntegral_one]
  refine setLIntegral_mono' hS fun z hz => ?_
  have h1 := radial_osc (a := 2) (by norm_num) hω (hSn z hz)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (2 * radialDeficit 0 ω (Real.log ‖z‖))) *
        ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

theorem osc_ge_one {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (n : ℕ) (ω : ShapeSample) : 1 ≤ osc a t n ω := by
  have h : 1 ≤ halfOsc (2 * a) (t - n).toNNReal (2 * n) ω.1 := by
    unfold halfOsc
    have h1 : 1 ≤ supE (6 * (2 * a)) (2 * n) (MoT.S04L1.incr (t - n).toNNReal (ω.1 0)) := by
      refine le_trans ?_ (le_supE _ _ _ (s := 0) (by simp))
      rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp (by positivity)
    calc (1 : ℝ≥0∞) ≤ ∑ i, supE (6 * (2 * a)) (2 * n) (MoT.S04L1.incr (t - n).toNNReal (ω.1 i)) :=
          h1.trans (Finset.single_le_sum (f := fun i => supE (6 * (2 * a)) (2 * n) (MoT.S04L1.incr (t - n).toNNReal (ω.1 i)))
            (fun _ _ => by simp) (Finset.mem_univ 0))
      _ ≤ _ := le_mul_of_one_le_left' (by norm_num)
  exact h.trans le_self_add

theorem slab34 : cylinderSlab 3 4 ⊆ cylinderTail 2 := fun z hz =>
  ⟨hz.1, lt_of_lt_of_le (by linarith [hz.2.1]) (le_abs_self _)⟩

theorem slab_moment : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : ℝ, ∫⁻ ω, lateralCritical ω (cylinderSlab u (u + 1)) ^ s ∂shapeLaw ≤ C := by
  obtain ⟨_, _, r, hr, C, _, hC⟩ := P44.U2_3_Tail_of (P08.L2_4_of P94.E2_1_proved)
  have h2 := (hC 2 le_rfl).2
  refine ⟨r / 2, by linarith [hr.1], by linarith [hr.2],
    ENNReal.ofReal (72 * Real.exp (288 * 2 ^ 2 * (4 : ℕ))) + ENNReal.ofReal (C * 2 ^ (-1 / 2 : ℝ)), ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, fun u => ?_⟩
  have h3 := slab_law (F := fun x => x ^ (r / 2)) (measurable_id.pow_const (r / 2)) (u - 3) u (u + 1)
  rw [h3, show u - (u - 3) = 3 by ring, show u + 1 - (u - 3) = 4 by ring]
  refine le_trans ?_ (add_le_add (lintegral_osc_le 2 0 4) h2)
  rw [Moment, ← lintegral_add_left (measurable_osc 2 0 4)]
  refine lintegral_mono_ae ?_
  filter_upwards [P44.radial_starts_ae] with ω hω
  have h4 := lateral_le_cyl hω (n := 4) (P44.measurableSet_slab 3 4) fun z hz => abs_le.2 (by push_cast; constructor <;> linarith [hz.2.1, hz.2.2])
  calc lateralCritical ω (cylinderSlab 3 4) ^ (r / 2) ≤ (osc 2 0 4 ω * criticalCylinderMeasure ω (cylinderTail 2)) ^ (r / 2) :=
        ENNReal.rpow_le_rpow (h4.trans (by gcongr; exact slab34)) (by linarith [hr.1])
    _ ≤ osc 2 0 4 ω ^ (2 * (r / 2)) + criticalCylinderMeasure ω (cylinderTail 2) ^ (2 * (r / 2)) := mul_rpow_split _ _ (by linarith [hr.1])
    _ ≤ _ := by
        rw [show 2 * (r / 2) = r by ring]
        gcongr
        exact (ENNReal.rpow_le_rpow_of_exponent_le (osc_ge_one (by norm_num) _ _ _) hr.2.le).trans (ENNReal.rpow_one _).le

theorem slab_cover {u v : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : v ≤ u + n) :
    cylinderSlab u v ⊆ ⋃ k ∈ Finset.range n, cylinderSlab (u + k) (u + k + 1) := by
  rintro z ⟨hz, h1, h2⟩
  rcases (show Real.log ‖z‖ - u ≤ n by linarith).lt_or_eq with h3 | h3
  · have h4 : ⌊Real.log ‖z‖ - u⌋₊ < n := (Nat.floor_lt (by linarith)).2 h3
    refine mem_iUnion₂.2 ⟨_, Finset.mem_range.2 h4, hz, ?_, ?_⟩
    · linarith [Nat.floor_le (show 0 ≤ Real.log ‖z‖ - u by linarith)]
    · linarith [Nat.lt_floor_add_one (Real.log ‖z‖ - u)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    push_cast at h3
    refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), hz, ?_, ?_⟩ <;> linarith

theorem sum_rpow (f : ℕ → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j) ^ s ≤ ∑ j ∈ Finset.range n, f j ^ s := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos hs]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hs.le hs1).trans (by gcongr)

theorem wide_moment : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u v : ℝ) (n : ℕ), 1 ≤ n → v ≤ u + n →
    ∫⁻ ω, lateralCritical ω (cylinderSlab u v) ^ s ∂shapeLaw ≤ n * C := by
  obtain ⟨s, hs, hs1, C, hC, h⟩ := slab_moment
  refine ⟨s, hs, hs1, C, hC, fun u v n hn huv => ?_⟩
  calc ∫⁻ ω, lateralCritical ω (cylinderSlab u v) ^ s ∂shapeLaw
      ≤ ∫⁻ ω, ∑ j ∈ Finset.range n, lateralCritical ω (cylinderSlab (u + j) (u + j + 1)) ^ s ∂shapeLaw := by
        refine lintegral_mono fun ω => le_trans (ENNReal.rpow_le_rpow ?_ hs.le) (sum_rpow _ hs hs1 n)
        exact (measure_mono (slab_cover hn huv)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ j ∈ Finset.range n, ∫⁻ ω, lateralCritical ω (cylinderSlab (u + j) (u + j + 1)) ^ s ∂shapeLaw :=
        lintegral_finsetSum _ fun j _ => (measurable_latS (P44.measurableSet_slab _ _)).pow_const _
    _ ≤ ∑ _j ∈ Finset.range n, C := Finset.sum_le_sum fun j _ => h _
    _ = n * C := by simp

/-- A small positive moment of the total area. -/
theorem total_moment : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∫⁻ ω, criticalTotal ω ^ s ∂shapeLaw < ⊤ := by
  obtain ⟨_, _, r, hr, D, _, hD⟩ := P44.U2_3_Tail_of (P08.L2_4_of P94.E2_1_proved)
  obtain ⟨s, hs, hs1, C, hC, h⟩ := wide_moment
  have h2 := (hD 2 le_rfl).2
  set q := min r s
  have hq : 0 < q := lt_min hr.1 hs
  have hq1 : q ≤ 1 := (min_le_right _ _).trans hs1
  have hp : ∀ (x : ℝ≥0∞) {a : ℝ}, q ≤ a → x ^ q ≤ 1 + x ^ a := fun x a ha => by
    rcases le_total x 1 with hx | hx
    · exact (ENNReal.rpow_le_one hx hq.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hx ha).trans le_add_self
  have m1 : Measurable fun ω => 1 + lateralCritical ω (cylinderSlab (-2) 2) ^ s :=
    ((measurable_latS (P44.measurableSet_slab _ _)).pow_const _).const_add _
  have hle : ∀ ω, criticalTotal ω ^ q ≤ (1 + lateralCritical ω (cylinderSlab (-2) 2) ^ s) + (1 + criticalCylinderMeasure ω (cylinderTail 2) ^ r) := by
    intro ω
    have h3 : criticalTotal ω ≤ lateralCritical ω (cylinderSlab (-2) 2) + criticalCylinderMeasure ω (cylinderTail 2) := by
      have h0 : criticalCylinderMeasure ω {0} = 0 := by
        refine withDensity_absolutelyContinuous _ _ ?_
        have := P99.chaos_off (chargedCylinder 2 (lateralField ω))
        exact measure_mono_null (fun z hz => by
          rw [mem_singleton_iff.1 hz]; exact fun h => (MoT.S08K.mem_del.1 h) rfl) this
      have h4 : (univ : Set ℂ) ⊆ ({0} ∪ cylinderSlab (-2) 2) ∪ cylinderTail 2 := fun z _ => by
        by_cases hz : z = 0
        · exact Or.inl (Or.inl hz)
        · rcases le_or_gt |Real.log ‖z‖| 2 with h5 | h5
          · exact Or.inl (Or.inr ⟨hz, abs_le.1 h5⟩)
          · exact Or.inr ⟨hz, h5⟩
      refine (measure_mono h4).trans ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans ?_) _))
      rw [h0, zero_add, criticalCylinderMeasure, withDensity_apply _ (P44.measurableSet_slab _ _), ← setLIntegral_one]
      refine lintegral_mono fun z => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
      have h1 : 0 ≤ radialDeficit 0 ω (Real.log ‖z‖) := by unfold radialDeficit; split_ifs <;> exact MoT.condPos_nonneg _ _ _ _
      linarith
    exact (ENNReal.rpow_le_rpow h3 hq.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans
      (add_le_add (hp _ (min_le_right _ _)) (hp _ (min_le_left _ _))))
  refine ⟨q, hq, hq1, lt_of_le_of_lt (lintegral_mono hle) ?_⟩
  rw [lintegral_add_left m1, lintegral_add_left measurable_const, lintegral_add_left measurable_const]
  have h5 := h (-2) 2 4 (by norm_num) (by norm_num)
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h5.trans_lt (ENNReal.mul_lt_top (by simp) hC)⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h2.trans_lt ENNReal.ofReal_lt_top⟩⟩

end CriticalFK.P619
