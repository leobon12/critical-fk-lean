import CriticalFK.P46Chains

/-! Local comparisons control lengths, including for the directed chain infimum. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open P02

theorem exists_rational_disk {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ r : RationalDisk, 0 < r.2.2 ∧ z ∈ points (diskWindow r) ∧
      Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z hz
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  let r : RationalDisk := (a, b, c)
  have hdist : dist z (diskCenter r) < ε / 4 := by
    rw [dist_eq_norm]
    have hre : |(z - diskCenter r).re| < ε / 8 := by
      simp only [diskCenter, r, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_self, add_zero]
      rw [abs_lt]
      constructor <;> linarith
    have him : |(z - diskCenter r).im| < ε / 8 := by
      simp only [diskCenter, r, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, add_zero, zero_add]
      rw [abs_lt]
      constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  refine ⟨r, by dsimp [r]; exact_mod_cast (show 0 < (c : ℝ) by linarith),
    hdist.trans hc, ?_⟩
  intro w hw
  apply hball
  have hw' : dist w (diskCenter r) ≤ (c : ℝ) := hw
  have ht := dist_triangle w (diskCenter r) z
  rw [dist_comm (diskCenter r) z] at ht
  change dist w z < ε
  linarith

/-- A directed triangle inequality and local agreement suffice. Symmetrization
is used only to apply the library's partition-length lemma. -/
theorem distance_le_curveLength_of_local {U : Window}
    (d : U → U → ℝ≥0∞) (hd0 : ∀ x, d x x = 0)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (e : Distance U) (he : SupercriticalLQGUniqueness.IsExtMetric e)
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, d y z = e (y, z))
    (p : C(unitInterval, U)) : d (p 0) (p 1) ≤ curveLength e p := by
  let A := PseudoEMetricSpace.ofEDist (fun x y : U => e (x, y))
    he.1 he.2.2.1 he.2.2.2
  let B := PseudoEMetricSpace.ofEDist (fun x y : U => max (d x y) (d y x))
    (fun x => by simp [hd0]) (fun x y => max_comm _ _) (fun x y z => by
      apply max_le
      · exact (hdt x y z).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _))
      · exact (hdt z y x).trans (by
          rw [add_comm]
          exact add_le_add (le_max_right _ _) (le_max_right _ _)))
  have hl : @LQGMetric.MetricGeometry.curveLength U B (extendCurve p) 0 1 =
      @LQGMetric.MetricGeometry.curveLength U A (extendCurve p) 0 1 := by
    apply @LQGMetric.MetricGeometry.curveLength_comp_eq_of_locally U A U B
      (id : U → U) (extendCurve p) 0 1
    intro t ht
    obtain ⟨N, hN, hn⟩ := hloc (extendCurve p t)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((continuous_extendCurve p).continuousAt.preimage_mem_nhds hN)
    refine ⟨ε, hε, fun s _ s' _ hs hs' => ?_⟩
    change max (d (extendCurve p s) (extendCurve p s'))
      (d (extendCurve p s') (extendCurve p s)) = e (extendCurve p s, extendCurve p s')
    rw [hn _ (hball hs) _ (hball hs'), hn _ (hball hs') _ (hball hs), he.2.2.1]
    exact max_self _
  have hb := @LQGMetric.MetricGeometry.edist_le_curveLength U B
    (extendCurve p) 0 1 zero_le_one
  have heq : curveLength e p =
      @LQGMetric.MetricGeometry.curveLength U A (extendCurve p) 0 1 := by
    rw [curveLength_eq_curveLengthWith]
    exact @HigherDimLQGMetric.curveLengthWith_edist U A (extendCurve p) 0 1
  rw [hl, ← heq] at hb
  change max (d (extendCurve p 0) (extendCurve p 1))
    (d (extendCurve p 1) (extendCurve p 0)) ≤ _ at hb
  simpa [extendCurve] using (le_max_left _ _).trans hb

end CriticalFK.P46
