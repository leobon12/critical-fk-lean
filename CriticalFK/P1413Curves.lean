import CriticalFK.P02WeightedGeometry
import CriticalFK.P46Internal
import HigherDimLQGMetric.Coord.RecoveryHelpers

/-! P1413: effect of a bump on curve lengths. The bump is 0 off the closed ball of radius 3r, nonnegative, and a positive
constant on the closed ball of radius 2r. A curve which avoids the large ball keeps its length; every curve from
outside the middle ball into the small ball becomes longer by a fixed positive amount. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1413
open P02 HigherDimLQGMetric

variable {V : Window}

theorem code_eq {ξ : ℝ} {g : ℂ → ℝ} (hg : Continuous g) {d d' : Distance V} (hd : IsLocalLengthMetric d)
    (h : ∀ x y, d' (x, y) = weylDistance ξ g d x y) (p : C(unitInterval, V)) :
    curveLength d' p = weightedLength ξ g d p := by
  have e : d' = weightedCode ξ g hg d hd := by
    ext ⟨x, y⟩
    rw [h, weightedCode_apply]
  rw [e, curveLength_weightedCode]

/-- A curve on which the bump vanishes. -/
theorem length_off {ξ : ℝ} {g : ℂ → ℝ} (d : Distance V) (p : C(unitInterval, V)) (h : ∀ t, g (p t) = 0) :
    weightedLength ξ g d p ≤ curveLength d p := by
  rw [weightedLength_eq_library, curveLength_eq_curveLengthWith]
  refine (weightedLengthWith_le_ofReal_mul_curveLengthWith (M := 1) fun t _ => ?_).trans ?_
  · rw [extendCurve, h, mul_zero, Real.exp_zero]
  · rw [ENNReal.ofReal_one, one_mul]

theorem length_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {g : ℂ → ℝ} (h0 : ∀ z, 0 ≤ g z) (d : Distance V) (p : C(unitInterval, V)) :
    curveLength d p ≤ weightedLength ξ g d p := by
  rw [weightedLength_eq_library, curveLength_eq_curveLengthWith]
  have h := ofReal_mul_curveLengthWith_le_weightedLengthWith (δ := fun x y => d (x, y))
    (w := fun x : V => Real.exp (ξ * g x)) (P := extendCurve p) (m := 1) zero_le_one
    fun t _ => Real.one_le_exp (mul_nonneg hξ (h0 _))
  rwa [ENNReal.ofReal_one, one_mul] at h

/-- The last time at which a curve that ends in the small ball is on the circle of radius 2r. -/
theorem last_time (p : C(unitInterval, V)) {c : ℂ} {r : ℝ} (hr : 0 < r) (h0 : 2 * r ≤ dist (p 0 : ℂ) c)
    (h1 : dist (p 1 : ℂ) c ≤ r) :
    ∃ u ∈ Icc (0 : ℝ) 1, dist (extendCurve p u : ℂ) c = 2 * r ∧
      ∀ t ∈ Icc u 1, dist (extendCurve p t : ℂ) c ≤ 2 * r := by
  have hc : Continuous fun t => dist (extendCurve p t : ℂ) c :=
    (continuous_subtype_val.comp (continuous_extendCurve p)).dist continuous_const
  have e0 : extendCurve p 0 = p 0 := extendCurve_coe p 0
  have e1 : extendCurve p 1 = p 1 := extendCurve_coe p 1
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ {t | 2 * r ≤ dist (extendCurve p t : ℂ) c}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨u, ⟨hu, hur⟩, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by
    change 2 * r ≤ dist (extendCurve p 0 : ℂ) c
    rwa [e0]⟩
  have hlt : ∀ t ∈ Ioc u 1, dist (extendCurve p t : ℂ) c < 2 * r := fun t ht => by
    by_contra h
    exact absurd (hmax ⟨⟨hu.1.trans ht.1.le, ht.2⟩, not_lt.1 h⟩) (not_le.2 ht.1)
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne hu.2 fun h => ?_
    change 2 * r ≤ dist (extendCurve p u : ℂ) c at hur
    rw [h, e1] at hur
    linarith
  have hle : ∀ t ∈ Icc u 1, dist (extendCurve p t : ℂ) c ≤ 2 * r := by
    have h2 : closure (Ioc u 1) ⊆ {t | dist (extendCurve p t : ℂ) c ≤ 2 * r} :=
      closure_minimal (fun t ht => (hlt t ht).le) (isClosed_le hc continuous_const)
    rwa [closure_Ioc hu1.ne] at h2
  exact ⟨u, hu, le_antisymm (hle u ⟨le_rfl, hu.2⟩) hur, hle⟩

/-- Distance between the small ball and the circle. -/
theorem exists_gap {d : Distance V} (hd : IsLocalLengthMetric d) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hV : Metric.closedBall c (3 * r) ⊆ (V : Set ℂ)) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ x y : V, dist (x : ℂ) c = 2 * r → dist (y : ℂ) c ≤ r → δ ≤ d (x, y) := by
  have hc (K : Set ℂ) (hK : IsCompact K) (hs : K ⊆ (V : Set ℂ)) : IsCompact {x : V | (x : ℂ) ∈ K} :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
  have h1 := hc (Metric.sphere c (2 * r)) (isCompact_sphere _ _)
    ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hV)
  have h2 := hc (Metric.closedBall c r) (isCompact_closedBall _ _)
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hV)
  rcases ({x : V | (x : ℂ) ∈ Metric.sphere c (2 * r)} ×ˢ {x : V | (x : ℂ) ∈ Metric.closedBall c r}).eq_empty_or_nonempty
    with he | hne
  · refine ⟨1, one_pos, fun x y hx hy => ?_⟩
    have : (x, y) ∈ ({x : V | (x : ℂ) ∈ Metric.sphere c (2 * r)} ×ˢ {x : V | (x : ℂ) ∈ Metric.closedBall c r}) :=
      ⟨hx, hy⟩
    rw [he] at this
    exact this.elim
  · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (h1.prod h2).exists_isMinOn hne d.continuous.continuousOn
    refine ⟨d (a, b), ?_, fun x y hx hy => hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)⟩
    refine pos_iff_ne_zero.2 fun h => ?_
    have e := hd.metric.2.1 _ _ h
    have ha' : dist (a : ℂ) c = 2 * r := ha
    have hb' : dist (b : ℂ) c ≤ r := hb
    rw [e] at ha'
    linarith

theorem length_through {ξ κ : ℝ} (hξ : 0 ≤ ξ) {g : ℂ → ℝ} (h0 : ∀ z, 0 ≤ g z) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h2 : ∀ z ∈ Metric.closedBall c (2 * r), g z = κ) (hκ : 0 ≤ κ) {d : Distance V} (hd : IsLocalLengthMetric d)
    {δ : ℝ≥0∞} (hδ : ∀ x y : V, dist (x : ℂ) c = 2 * r → dist (y : ℂ) c ≤ r → δ ≤ d (x, y))
    (p : C(unitInterval, V)) (hp0 : 2 * r ≤ dist (p 0 : ℂ) c) (hp1 : dist (p 1 : ℂ) c ≤ r) :
    curveLength d p + ENNReal.ofReal (Real.exp (ξ * κ) - 1) * δ ≤ weightedLength ξ g d p := by
  obtain ⟨u, hu, hur, hle⟩ := last_time p hr hp0 hp1
  let D : V → V → ℝ≥0∞ := fun x y => d (x, y)
  let w : V → ℝ := fun x => Real.exp (ξ * g x)
  have tri : ∀ x y z, D x z ≤ D x y + D y z := hd.metric.2.2.2
  have a1 : curveLengthWith D (extendCurve p) 0 u ≤ weightedLengthWith D w (extendCurve p) 0 u := by
    have h := ofReal_mul_curveLengthWith_le_weightedLengthWith (δ := D) (w := w) (P := extendCurve p) (m := 1) hu.1
      fun t _ => Real.one_le_exp (mul_nonneg hξ (h0 _))
    rwa [ENNReal.ofReal_one, one_mul] at h
  have a2 : ENNReal.ofReal (Real.exp (ξ * κ)) * curveLengthWith D (extendCurve p) u 1 ≤
      weightedLengthWith D w (extendCurve p) u 1 :=
    ofReal_mul_curveLengthWith_le_weightedLengthWith hu.2 fun t ht => by
      change Real.exp (ξ * κ) ≤ Real.exp (ξ * g (extendCurve p t))
      rw [h2 _ (hle t ht)]
  have a3 : δ ≤ curveLengthWith D (extendCurve p) u 1 := by
    refine (hδ (extendCurve p u) (extendCurve p 1) hur ?_).trans
      (le_partitionSup_single (g := fun s t => D (extendCurve p s) (extendCurve p t)) hu.2)
    rw [show extendCurve p 1 = p 1 from extendCurve_coe p 1]; exact hp1
  have he : 1 ≤ Real.exp (ξ * κ) := Real.one_le_exp (mul_nonneg hξ hκ)
  have e1 : ENNReal.ofReal (Real.exp (ξ * κ)) = 1 + ENNReal.ofReal (Real.exp (ξ * κ) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
  rw [weightedLength_eq_library, curveLength_eq_curveLengthWith]
  change curveLengthWith D (extendCurve p) 0 1 + _ ≤ weightedLengthWith D w (extendCurve p) 0 1
  rw [← weightedLengthWith_add tri hu.1 hu.2, ← curveLengthWith_add (δ := D) (P := extendCurve p)
    (fun a b c _ _ _ _ => tri _ _ _) hu.1 hu.2, add_assoc]
  refine add_le_add a1 (le_trans ?_ a2)
  rw [e1, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul' le_rfl a3)

end CriticalFK.P1413
