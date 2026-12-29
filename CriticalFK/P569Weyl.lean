import CriticalFK.P46Internal
import CriticalFK.P02WeightedGeometry

/-! P569: a bounded weight which lives in one small ball changes internal distances by at most a
multiple of the internal diameter of the ball. Paths are cut at the first and the last visit. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open P02

variable {O : Window} {d d' : Distance O} {ξ M : ℝ} {f : ℂ → ℝ}

/-- `d'` is the metric `d` with the weight `exp (ξ f)`. -/
def Weighted (ξ : ℝ) (f : ℂ → ℝ) (d d' : Distance O) : Prop :=
  ∀ x y : O, d' (x, y) = weylDistance ξ f d x y

theorem weighted_length (hf : Continuous f) (hd : IsLocalLengthMetric d) (h : Weighted ξ f d d')
    (p : C(unitInterval, O)) : curveLength d' p = weightedLength ξ f d p := by
  have : d' = weightedCode ξ f hf d hd := by
    ext ⟨x, y⟩
    rw [h, weightedCode_apply]
  rw [this, curveLength_weightedCode]

theorem weighted_length_le (hξ : 0 ≤ ξ) (hf : Continuous f) (hd : IsLocalLengthMetric d)
    (h : Weighted ξ f d d') {p : C(unitInterval, O)} (hM : ∀ t, f (p t) ≤ M) :
    curveLength d' p ≤ ENNReal.ofReal (Real.exp (ξ * M)) * curveLength d p := by
  rw [weighted_length hf hd h, weightedLength]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  have h2 : ∑ i ∈ Finset.range n, d (p (t i), p (t (i + 1))) ≤ curveLength d p :=
    le_iSup_of_le n (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le h0 (le_iSup_of_le h1 le_rfl))))
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
  refine (iInf₂_le (t i) ⟨le_rfl, ht (Nat.le_succ i)⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM _) hξ)

/-- The rough bound in every set. -/
theorem weighted_internal_le (hξ : 0 ≤ ξ) (hf : Continuous f) (hd : IsLocalLengthMetric d)
    (h : Weighted ξ f d d') (hM : ∀ z, f z ≤ M) (A : Set O) (x y : O) :
    internalDistance d' A x y ≤ ENNReal.ofReal (Real.exp (ξ * M)) * internalDistance d A x y := by
  have hpos : ENNReal.ofReal (Real.exp (ξ * M)) ≠ 0 := by simp [Real.exp_pos]
  conv_rhs => unfold internalDistance
  simp only [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
  exact (iInf_le_of_le p (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le hA le_rfl)))).trans
    (weighted_length_le hξ hf hd h fun t => hM _)

/-- A piece of a curve, run in unit time. -/
def piece (p : C(unitInterval, O)) (a b : ℝ) : C(unitInterval, O) :=
  ⟨fun t => extendCurve p (a + (b - a) * t.1), (continuous_extendCurve p).comp (by fun_prop)⟩

theorem piece_length (hd : IsLocalLengthMetric d) (p : C(unitInterval, O)) {a b : ℝ} (hab : a ≤ b) :
    curveLength d (piece p a b) = @LQGMetric.MetricGeometry.curveLength O
      (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) a b := by
  rw [curveLength_eq_library d hd]
  let φ : ℝ → ℝ := fun t => a + (b - a) * t
  have hφ : MonotoneOn φ (Icc 0 1) := fun s _ t _ hst =>
    add_le_add_right (mul_le_mul_of_nonneg_left hst (sub_nonneg.2 hab)) a
  have h1 := @LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn O
    (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) φ 0 1 zero_le_one
    (by fun_prop) hφ
  have h2 : φ 0 = a := by simp [φ]
  have h3 : φ 1 = b := by simp [φ]
  rw [h2, h3] at h1
  rw [← h1]
  refine @LQGMetric.MetricGeometry.curveLength_congr O (metricSpace d hd).toPseudoEMetricSpace _ _ _ _ ?_
  intro t ht
  change piece p a b (projIcc 0 1 zero_le_one t) = _
  rw [projIcc_of_mem _ ht]
  rfl

/-- Two disjoint pieces are not longer than the curve. -/
theorem pieces_le (hd : IsLocalLengthMetric d) (p : C(unitInterval, O)) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (h1 : b ≤ 1) : curveLength d (piece p 0 a) + curveLength d (piece p b 1) ≤ curveLength d p := by
  rw [piece_length hd p h0, piece_length hd p h1, curveLength_eq_library d hd,
    ← @LQGMetric.MetricGeometry.curveLength_add O (metricSpace d hd).toPseudoEMetricSpace (extendCurve p)
      0 b 1 (h0.trans hab) h1]
  exact add_le_add (@LQGMetric.MetricGeometry.curveLength_mono O (metricSpace d hd).toPseudoEMetricSpace
    (extendCurve p) 0 a 0 b le_rfl hab) le_rfl

theorem extend_eq (p : C(unitInterval, O)) (t : unitInterval) : extendCurve p t.1 = p t := by
  change p (projIcc 0 1 zero_le_one t.1) = p t
  rw [projIcc_val]

/-- A weight which vanishes outside the ball of radius `R` around `c`: the new internal distance is at most the old one
plus the price of one crossing of the ball. -/
theorem weighted_internal_add (hξ : 0 ≤ ξ) (hf : Continuous f) (hd : IsLocalLengthMetric d)
    (hd' : IsLocalLengthMetric d') (h : Weighted ξ f d d') (hM : ∀ z, f z ≤ M) {c : ℂ} {R : ℝ}
    (hsupp : ∀ z ∉ Metric.closedBall c R, f z = 0) {A : Set O} {ρ : ℝ≥0∞}
    (hρ : ∀ u v : O, u.1 ∈ Metric.closedBall c R → v.1 ∈ Metric.closedBall c R →
      internalDistance d A u v ≤ ρ) (x y : O) :
    internalDistance d' A x y ≤ internalDistance d A x y + ENNReal.ofReal (Real.exp (ξ * M)) * ρ := by
  conv_rhs => unfold internalDistance
  simp only [ENNReal.iInf_add]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
  have hAe : ∀ r, extendCurve p r ∈ A := fun r => hA _
  have hz : ∀ q : C(unitInterval, O), (∀ t, f (q t) = 0) → curveLength d' q ≤ curveLength d q := by
    intro q hq
    have := weighted_length_le (M := 0) hξ hf hd h (p := q) fun t => (hq t).le
    simpa using this
  have hin : ∀ q : C(unitInterval, O), (∀ t, q t ∈ A) → internalDistance d' A (q 0) (q 1) ≤ curveLength d' q :=
    fun q hq => iInf_le_of_le q (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le_of_le hq le_rfl)))
  let T : Set unitInterval := {t | (p t).1 ∈ Metric.closedBall c R}
  have hT : IsClosed T := Metric.isClosed_closedBall.preimage (continuous_subtype_val.comp p.continuous)
  rcases T.eq_empty_or_nonempty with hE | hN
  · rw [← h0, ← h1]
    refine ((hin p hA).trans (hz p fun t => hsupp _ fun ht => ?_)).trans le_self_add
    exact (hE ▸ (ht : t ∈ T) : t ∈ (∅ : Set unitInterval))
  obtain ⟨a, haT, ha⟩ := hT.isCompact.exists_isLeast hN
  obtain ⟨b, hbT, hb⟩ := hT.isCompact.exists_isGreatest hN
  have hab : a.1 ≤ b.1 := ha hbT
  -- the weight vanishes along the two outer pieces, unless they are constant
  have left : internalDistance d' A x (p a) ≤ curveLength d (piece p 0 a.1) := by
    rcases a.2.1.eq_or_lt with h2 | h2
    · have : a = 0 := Subtype.ext h2.symm
      rw [this, ← h0, P46.internalDistance_self d' hd' (hA 0)]
      exact bot_le
    have h3 : ∀ r ∈ Ico (0:ℝ) a.1, f (extendCurve p r) = 0 := fun r hr => hsupp _ fun hc => by
      have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.le.trans a.2.2⟩
      have h4 : (⟨r, hr1⟩ : unitInterval) ∈ T := by
        change (p ⟨r, hr1⟩).1 ∈ Metric.closedBall c R
        rw [← extend_eq p ⟨r, hr1⟩]
        exact hc
      exact absurd (ha h4) (not_le.2 hr.2)
    have h4 : ∀ r ∈ Icc (0:ℝ) a.1, f (extendCurve p r) = 0 := by
      have hc : IsClosed {r : ℝ | f (extendCurve p r) = 0} := isClosed_eq
        (hf.comp (continuous_subtype_val.comp (continuous_extendCurve p))) continuous_const
      rw [← closure_Ico h2.ne]
      exact fun r hr => closure_minimal h3 hc hr
    have h5 := (hin (piece p 0 a.1) fun t => hAe _).trans (hz _ fun t => h4 _ ⟨by
      have := t.2.1; have := a.2.1; simp only [zero_add, sub_zero]; positivity, by
      have := t.2.2; have := a.2.1; simp only [zero_add, sub_zero]; nlinarith⟩)
    have e0 : piece p 0 a.1 0 = x := by
      change extendCurve p (0 + (a.1 - 0) * (0:unitInterval).1) = x
      rw [← h0, ← extend_eq p 0]; simp
    have e1 : piece p 0 a.1 1 = p a := by
      change extendCurve p (0 + (a.1 - 0) * (1:unitInterval).1) = p a
      rw [← extend_eq p a]; simp
    rwa [e0, e1] at h5
  have right : internalDistance d' A (p b) y ≤ curveLength d (piece p b.1 1) := by
    rcases b.2.2.eq_or_lt with h2 | h2
    · have : b = 1 := Subtype.ext h2
      rw [this, ← h1, P46.internalDistance_self d' hd' (hA 1)]
      exact bot_le
    have h3 : ∀ r ∈ Ioc b.1 (1:ℝ), f (extendCurve p r) = 0 := fun r hr => hsupp _ fun hc => by
      have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨b.2.1.trans hr.1.le, hr.2⟩
      have h4 : (⟨r, hr1⟩ : unitInterval) ∈ T := by
        change (p ⟨r, hr1⟩).1 ∈ Metric.closedBall c R
        rw [← extend_eq p ⟨r, hr1⟩]
        exact hc
      exact absurd (hb h4) (not_le.2 hr.1)
    have h4 : ∀ r ∈ Icc b.1 (1:ℝ), f (extendCurve p r) = 0 := by
      have hc : IsClosed {r : ℝ | f (extendCurve p r) = 0} := isClosed_eq
        (hf.comp (continuous_subtype_val.comp (continuous_extendCurve p))) continuous_const
      rw [← closure_Ioc h2.ne]
      exact fun r hr => closure_minimal h3 hc hr
    have h5 := (hin (piece p b.1 1) fun t => hAe _).trans (hz _ fun t => h4 _ ⟨by
      have := t.2.1; nlinarith, by
      have := t.2.2; nlinarith⟩)
    have e0 : piece p b.1 1 0 = p b := by
      change extendCurve p (b.1 + (1 - b.1) * (0:unitInterval).1) = p b
      rw [← extend_eq p b]; simp
    have e1 : piece p b.1 1 1 = y := by
      change extendCurve p (b.1 + (1 - b.1) * (1:unitInterval).1) = y
      rw [← h1, ← extend_eq p 1]; simp
    rwa [e0, e1] at h5
  have mid : internalDistance d' A (p a) (p b) ≤ ENNReal.ofReal (Real.exp (ξ * M)) * ρ :=
    (weighted_internal_le hξ hf hd h hM A _ _).trans (mul_le_mul_right (hρ _ _ haT hbT) _)
  calc internalDistance d' A x y
      ≤ internalDistance d' A x (p a) + (internalDistance d' A (p a) (p b) + internalDistance d' A (p b) y) :=
        (P46.internalDistance_triangle d' hd' A _ (p a) _).trans
          (add_le_add le_rfl (P46.internalDistance_triangle d' hd' A _ (p b) _))
    _ ≤ curveLength d (piece p 0 a.1) + (ENNReal.ofReal (Real.exp (ξ * M)) * ρ + curveLength d (piece p b.1 1)) :=
        add_le_add left (add_le_add mid right)
    _ = (curveLength d (piece p 0 a.1) + curveLength d (piece p b.1 1)) + ENNReal.ofReal (Real.exp (ξ * M)) * ρ := by ring
    _ ≤ _ := add_le_add (pieces_le hd p a.2.1 hab b.2.2) le_rfl

/-- Distances to a set (exits) have the same bound. -/
theorem weighted_exit_add {A B : Set O} {ρ : ℝ≥0∞} {x : O}
    (h : ∀ y, internalDistance d' A x y ≤ internalDistance d A x y + ρ) :
    (⨅ q ∈ B, internalDistance d' A x q) ≤ (⨅ q ∈ B, internalDistance d A x q) + ρ := by
  simp only [ENNReal.iInf_add]
  exact iInf₂_mono fun q _ => h q

#print axioms weighted_internal_add
end CriticalFK.P569
