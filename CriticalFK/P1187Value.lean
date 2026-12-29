import CriticalFK.P1074Tests

/-! P1187: the harmonic representative of a random distribution, read by a function
which is jointly measurable in the sample and the point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1187
open P1074 S10

/-- The value at a rational point. -/
def ratValue {U : Window} (g : Fld U) (i : ℕ) : ℝ := liminf (fun n => g (probe U i n)) atTop

/-- The value at any point, along the nearest rational points. -/
def value {U : Window} (g : Fld U) (y : ℂ) : ℝ :=
  liminf (fun m => ratValue g (SimpleFunc.nearestPtInd rationalPoint m y)) atTop

theorem measurable_pick {Ω : Type} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ}
    (hF : ∀ i, Measurable (F i)) {e : ℕ → ℂ → ℕ} (he : ∀ m, Measurable (e m)) :
    Measurable fun p : Ω × ℂ => liminf (fun m => F (e m p.2) p.1) atTop := by
  have h2 : Measurable fun q : Ω × ℕ => F q.2 q.1 := measurable_from_prod_countable_left hF
  exact Measurable.liminf fun m => h2.comp (measurable_fst.prodMk ((he m).comp measurable_snd))

theorem measurable_ratValue {Ω : Type} [MeasurableSpace Ω] {U : Window} {g : Ω → Fld U}
    (hg : Measurable g) (i : ℕ) : Measurable fun ω => ratValue (g ω) i := by
  have h0 : ∀ n, Measurable fun ω => g ω (probe U i n) := fun n =>
    (LQGMetric.measurable_distOn_apply (probe U i n)).comp hg
  unfold ratValue
  generalize probe U i = q at h0
  exact Measurable.liminf h0

theorem measurable_value {Ω : Type} [MeasurableSpace Ω] {U : Window} {g : Ω → Fld U}
    (hg : Measurable g) : Measurable fun p : Ω × ℂ => value (g p.1) p.2 := by
  have h1 := measurable_ratValue hg
  have h3 : ∀ m, Measurable fun y => SimpleFunc.nearestPtInd rationalPoint m y := fun m =>
    SimpleFunc.measurable _
  unfold value
  exact measurable_pick h1 h3

theorem value_eq {U W : Window} (hWU : W ≤ U) {g : Fld U} {v : ℂ → ℝ}
    (hv : Harmonic (points W) v)
    (hrep : ∀ φ : Test U, tsupport φ ⊆ points W → g φ = ∫ z, v z * φ z) {y : ℂ}
    (hy : y ∈ points W) : value g y = v y := by
  have hr : ∀ i, rationalPoint i ∈ points W → ratValue g i = v (rationalPoint i) := by
    intro i hi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ hi
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)
    filter_upwards [h1] with n hn
    have hB := (Metric.closedBall_subset_ball hn).trans hball
    rw [hrep _ ((probe_support i n (hB.trans hWU)).trans hB), probe_reads hWU hv i n hB]
  have ht : Tendsto (fun m => rationalPoint (SimpleFunc.nearestPtInd rationalPoint m y))
      atTop (𝓝 y) := SimpleFunc.tendsto_nearestPt (e := rationalPoint)
    (P202.denseRange_rationalPoint.closure_range ▸ mem_univ y)
  refine Tendsto.liminf_eq (((hv y hy).1.continuousAt.tendsto.comp ht).congr' ?_)
  filter_upwards [ht.eventually (W.isOpen.mem_nhds hy)] with m hm
  exact (hr _ hm).symm

end CriticalFK.P1187
