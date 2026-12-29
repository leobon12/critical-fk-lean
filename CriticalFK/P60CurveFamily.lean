import CriticalFK.P60MobiusCircle

noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper
open scoped Classical ENNReal NNReal
namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1ChartGeometry

variable {F : ℂ → ℂ} {z : ℂ} {r t : ℝ}

theorem shifted_mem (ht : 0 ≤ t) {δ : ℝ} (htδ : t ≤ δ) (a : Disk) :
    z + t • a.val ∈ closedBall z δ := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht]
  exact (mul_le_of_le_one_right ht (mem_closedBall_zero_iff.1 a.property)).trans htδ

theorem shifted_circle_tube (b : Bool) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (a : Disk) {u : ℂ} (hu : ‖u‖ = 1) :
    z + t • a.val + r • turn b u ∈ cthickening t (sphere z r) := by
  apply mem_cthickening_of_dist_le _ (z + r • turn b u) t
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, turn_norm, hu,
      mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  · rw [dist_eq_norm, show z + t • a.val + r • turn b u - (z + r • turn b u) = t • a.val by abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (mem_closedBall_zero_iff.1 a.property)

theorem extension_joint (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta) :
    Continuous (fun p : Disk × UnitCircle => A.extend (z + t • p.1.val) p.2.val) := by
  apply A.continuous.comp_continuous (f := fun p : Disk × UnitCircle =>
    (z + t • p.1.val, p.2.val)) (by fun_prop)
  intro p
  exact ⟨shifted_mem ht htδ p.1, (sphere_subset_closedBall.trans
    (closedBall_subset_closedBall A.radius_gt.le)) p.2.property⟩

def familyCurve (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta)
    (a : Disk) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u => A.extend (z + t • a.val) u.val,
    (extension_joint A ht htδ).comp (continuous_const.prodMk continuous_id)⟩

theorem familyCurve_continuous (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta) :
    Continuous (familyCurve A ht htδ) := by
  apply Metric.continuous_iff.2
  intro a ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (extension_joint A ht htδ)) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a' ha' => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun u => ?_) (half_lt_self hε)⟩
  exact (hd (a := (a', u)) (b := (a, u)) (by simpa [Prod.dist_eq, hδ] using ha')).le

def familyEval (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta)
    (p : Disk × ℂ) : ℂ := circleEval (familyCurve A ht htδ p.1, 0) p.2

theorem familyEval_eq (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta)
    (a : Disk) {u : ℂ} (hu : ‖u‖ = 1) :
    familyEval A ht htδ (a, u) = F (z + t • a.val + r • turn A.orientation u) := by
  let v : UnitCircle := ⟨u, by simpa [mem_sphere, dist_zero_right] using hu⟩
  change circleEval (familyCurve A ht htδ a, 0) v.val = _
  rw [circleEval_coe]
  exact A.agrees _ (shifted_mem ht htδ a) v

theorem familyEval_measurable (A : AnalyticCircles F z r) (ht : 0 ≤ t) (htδ : t ≤ A.delta) :
    Measurable (familyEval A ht htδ) := by
  let E : Set (Disk × ℂ) := {p | ‖p.2‖ = 1}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_norm.comp measurable_snd) measurable_const
  have he : familyEval A ht htδ = E.piecewise
      (fun p => A.extend (z + t • p.1.val) p.2) fun _ => 0 := by
    funext p
    by_cases hp : p ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hp]
      let u : UnitCircle := ⟨p.2, by simpa [E, mem_sphere, dist_zero_right] using hp⟩
      exact circleEval_coe (familyCurve A ht htδ p.1, 0) u
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      change Function.extend (Subtype.val : UnitCircle → ℂ) _ (fun _ => 0) p.2 = 0
      apply Function.extend_apply'
      rintro ⟨u, hu⟩
      exact hp (show ‖p.2‖ = 1 by rw [← hu]; simp)
  rw [he]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hE
  apply A.continuous.comp (f := fun p : Disk × ℂ => (z + t • p.1.val, p.2)) (by fun_prop)
  intro p hp
  refine ⟨shifted_mem ht htδ p.1, ?_⟩
  rw [mem_closedBall_zero_iff, show ‖p.2‖ = 1 from hp]
  exact A.radius_gt.le

theorem compact_room {U V : Window} {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ points V) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F K (points U)) (C : ℝ) :
    ∃ (B k : ℕ) (m : ℝ), C ≤ (B : ℝ) + 1 ∧
      (∀ w ∈ K, F w ∈ buffer U ((B : ℝ) + 1) (aa k)) ∧ 0 < m ∧
      ∀ w ∈ K, ∀ v ∈ K, m * ‖w - v‖ ≤ ‖F w - F v‖ := by
  have hc := hF.continuousOn.mono hKV
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨δ, hδ, hd⟩ := (hK.image_of_continuousOn hc).exists_cthickening_subset_open
    U.isOpen (image_subset_iff.2 hm)
  obtain ⟨m, hm0, hlow⟩ := lower_chord V.isOpen hK hKV hF hi
  obtain ⟨k, hk⟩ := (aa_tendsto.eventually (Iio_mem_nhds (half_pos hδ))).exists
  let B := ⌈max C D⌉₊
  have hCB : C ≤ (B : ℝ) + 1 := (le_max_left C D).trans ((Nat.le_ceil _).trans (by linarith))
  have hDB : D ≤ (B : ℝ) + 1 := (le_max_right C D).trans ((Nat.le_ceil _).trans (by linarith))
  refine ⟨B, k, m, hCB, fun w hw => ⟨?_, ?_⟩, hm0, hlow⟩
  · exact mem_closedBall_zero_iff.2 ((hD w hw).trans hDB)
  · apply mem_iInter.2
    intro y
    by_contra hn
    have hy : dist (F w) y.val < 2 * aa k := not_le.1 hn
    apply y.property
    apply hd (mem_cthickening_of_dist_le y.val (F w) δ _ (mem_image_of_mem F hw) ?_)
    rw [dist_comm]
    linarith

theorem family_parameters {U V : Window} (A : AnalyticCircles F z r)
    (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hKV : cthickening t (sphere z r) ⊆ points V)
    (hm : MapsTo F (cthickening t (sphere z r)) (points U)) :
    ∃ i B k l : ℕ,
      (∀ a s, 0 < s → s ≤ aa k →
        (familyCurve A ht.le htδ a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0) ∧
      ∀ w ∈ cthickening t (sphere z r), F w ∈ buffer U ((B : ℝ) + 1) (aa k) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z A.delta).prod
    (isCompact_closedBall (0 : ℂ) A.radius)).exists_bound_of_continuousOn A.continuous
  obtain ⟨B, k, m, hCB, hbuf, hm0, hlow⟩ := compact_room
    ((isCompact_sphere z r).cthickening) hKV hF hi hm C
  obtain ⟨i, hiR⟩ := (rr_tendsto.eventually (Iio_mem_nhds A.radius_gt)).exists
  obtain ⟨l, hl⟩ := (mm_tendsto.eventually (Iio_mem_nhds (mul_pos hm0 hr))).exists
  refine ⟨i, B, k, l, ?_, hbuf⟩
  intro a s hs hsa
  have hmem (u : UnitCircle) := shifted_circle_tube (z := z) A.orientation ht.le hr.le a
    (show ‖u.val‖ = 1 by simp)
  refine ⟨⟨hs, hsa⟩, ?_, ?_, A.extend (z + t • a.val), ?_, ?_, fun _ => rfl⟩
  · intro u
    change A.extend _ _ ∈ _
    rw [A.agrees _ (shifted_mem ht.le htδ a)]
    exact hbuf _ (hmem u)
  · intro u v
    change mm l * (1 / 2 : ℝ) ^ 0 * ‖u.val - v.val‖ ≤ ‖A.extend _ _ - A.extend _ _‖
    rw [A.agrees _ (shifted_mem ht.le htδ a), A.agrees _ (shifted_mem ht.le htδ a), pow_zero, mul_one]
    have hh := hlow _ (hmem u) _ (hmem v)
    rw [show z + t • a.val + r • turn A.orientation u.val -
      (z + t • a.val + r • turn A.orientation v.val) =
      r • (turn A.orientation u.val - turn A.orientation v.val) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, turn_dist, ← mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)).trans hh
  · exact (A.analytic _ (shifted_mem ht.le htδ a)).mono (closedBall_subset_closedBall hiR.le)
  · intro w hw
    exact (hC (z + t • a.val, w) ⟨shifted_mem ht.le htδ a, closedBall_subset_closedBall hiR.le hw⟩).trans hCB

end CriticalFK.P60
