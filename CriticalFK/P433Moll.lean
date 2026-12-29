import MoT.S24BRBH

/-! P433, part F: the size near 0 of the difference of two fields which differ by a continuous function, as a Borel function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open scoped ENNReal NNReal
namespace CriticalFK.P433

/-- One bump at a point of the half-disk. -/
theorem exists_bump {z : ℂ} (hz : z ∈ points halfUnit) (n : ℕ) : ∃ ψ : HTest, (∀ w, 0 ≤ ψ w) ∧ (∫ w, ψ w = 1) ∧ Continuous ψ ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ points halfUnit ∩ Metric.closedBall z (1 / ((n : ℝ) + 1)) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 halfUnit.isOpen z hz
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set R := min (r / 2) (1 / ((n : ℝ) + 1)) with hR
  have hR0 : 0 < R := lt_min (by linarith) hn
  let f : ContDiffBump z := ⟨R / 2, R, by linarith, by linarith⟩
  have h1 : tsupport (f.normed volume) = Metric.closedBall z R := f.tsupport_normed_eq
  have h2 : Metric.closedBall z R ⊆ points halfUnit := fun w hw => hb (by
    have h3 : dist w z ≤ R := hw
    exact Metric.mem_ball.2 (by linarith [min_le_left (r / 2) (1 / ((n : ℝ) + 1))]))
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_⟩, fun w => f.nonneg_normed w, f.integral_normed,
    f.continuous_normed, f.hasCompactSupport_normed, ?_⟩
  · rw [h1]; exact h2.trans half_ball_half
  · show tsupport (f.normed volume) ⊆ _
    rw [h1]
    exact subset_inter h2 (Metric.closedBall_subset_closedBall (min_le_right _ _))
where half_ball_half : points halfUnit ⊆ (hWin : Set ℂ) := half_le

theorem dense_half : ∃ z : ℕ → ℂ, (∀ k, z k ∈ points halfUnit) ∧ ∀ O : Set ℂ, IsOpen O → (O ∩ points halfUnit).Nonempty → ∃ k, z k ∈ O := by
  have hne : Nonempty (points halfUnit) := ⟨⟨(1 / 2 : ℝ) * Complex.I, S11ZA.mem_ballWin.2 ⟨by simp; norm_num, by show 0 < (((1 / 2 : ℝ) : ℂ) * Complex.I).im; simp⟩⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (points halfUnit)
  refine ⟨fun k => u k, fun k => (u k).2, fun O hO ⟨x, hx, hx'⟩ => ?_⟩
  obtain ⟨k, hk⟩ := hu.exists_mem_open (hO.preimage continuous_subtype_val) ⟨⟨x, hx'⟩, hx⟩
  exact ⟨k, hk⟩

/-- The size of `h₁ - h₂` near 0. -/
def szPt : ℕ → ℂ := dense_half.choose
theorem szPt_mem (k : ℕ) : szPt k ∈ points halfUnit := dense_half.choose_spec.1 k
def szT (k n : ℕ) : HTest := (exists_bump (szPt_mem k) n).choose
def szV (p : HField × HField) (k : ℕ) : ℝ := limUnder atTop fun n => p.1 (szT k n) - p.2 (szT k n)
def sz (r : ℝ) (p : HField × HField) : ℝ≥0∞ := ⨆ k, if ‖szPt k‖ < r then ENNReal.ofReal |szV p k| else 0

theorem measurable_szV (k : ℕ) : Measurable fun p => szV p k :=
  measurable_limUnder fun n => ((LQGMetric.measurable_distOn_apply (szT k n)).comp measurable_fst).sub
    ((LQGMetric.measurable_distOn_apply (szT k n)).comp measurable_snd)

theorem measurable_sz (r : ℝ) : Measurable (sz r) := by
  refine .iSup fun k => ?_
  by_cases h : ‖szPt k‖ < r
  · simp only [h, ite_true]; exact ((measurable_szV k).abs).ennreal_ofReal
  · simp only [h, ite_false]; exact measurable_const

theorem sz_mono {r s : ℝ} (h : r ≤ s) (p : HField × HField) : sz r p ≤ sz s p :=
  iSup_mono fun k => by
    by_cases h1 : ‖szPt k‖ < r
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le h)]
    · rw [ite_eq_right h1]; exact zero_le

theorem szV_eq {p : HField × HField} {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.ball 0 1))
    (e : restrictField halfUnit p.1 = restrictField halfUnit p.2 + regular halfUnit g) (k : ℕ) : szV p k = g (szPt k) := by
  set z := szPt k
  have hz := szPt_mem k
  have hs := fun n => (exists_bump hz n).choose_spec
  have key : ∀ n, p.1 (szT k n) - p.2 (szT k n) = ∫ w, g w * szT k n w := fun n => by
    obtain ⟨ψ, h1, h2⟩ := rest_test half_le (szT k n) ((hs n).2.2.2.2.trans inter_subset_left)
    rw [h2, h2, e, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont (hg.mono half_ball))]
    simp only [h1]; ring
  refine Tendsto.limUnder_eq ?_
  simp only [key]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := half_ball hz
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (Metric.isOpen_ball.mem_nhds hzb)) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p0, p1, p2, p3, p4⟩ := hs n
  have i1 : Integrable (szT k n : ℂ → ℝ) := p2.integrable_of_hasCompactSupport p3
  have i2 : Integrable fun w => g w * szT k n w := by
    refine Continuous.integrable_of_hasCompactSupport ?_ p3.mul_left
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport (szT k n : ℂ → ℝ)
    · exact (hg.continuousAt (Metric.isOpen_ball.mem_nhds (half_ball (p4 hw).1))).mul p2.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with v hv
      rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
  have e1 : (∫ w, g w * szT k n w) - g z = ∫ w, (g w - g z) * szT k n w := by
    simp only [sub_mul]
    rw [integral_sub i2 (i1.const_mul _), integral_const_mul]
    have : ∫ w, szT k n w = 1 := p1
    rw [this, mul_one]
  rw [Real.dist_eq, e1]
  refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (i1.const_mul (ε / 2)) (Eventually.of_forall fun w => ?_))) ?_
  · show |(g w - g z) * szT k n w| ≤ ε / 2 * szT k n w
    have p0' : 0 ≤ szT k n w := p0 w
    rw [abs_mul, abs_of_nonneg p0']
    by_cases hw : w ∈ tsupport (szT k n : ℂ → ℝ)
    · refine mul_le_mul_of_nonneg_right ?_ p0'
      have h4 : dist w z ≤ 1 / ((n : ℝ) + 1) := (p4 hw).2
      have h5 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      exact (h3 (h4.trans_lt (h5.trans_lt hN))).le
    · have : szT k n w = 0 := image_eq_zero_of_notMem_tsupport hw
      rw [this]; simp
  · rw [integral_const_mul]
    have : ∫ w, szT k n w = 1 := p1
    rw [this]; linarith

/-- The size bounds the function, also on the real line. -/
theorem sz_bound {p : HField × HField} {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.ball 0 1))
    (e : restrictField halfUnit p.1 = restrictField halfUnit p.2 + regular halfUnit g) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (h0 : 0 ≤ z.im) (hz : ‖z‖ < r) :
    ENNReal.ofReal |g z| ≤ sz r p := by
  by_contra hc
  push Not at hc
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_le hr)
  have hca : ContinuousAt (fun w => ENNReal.ofReal |g w|) z :=
    ENNReal.continuous_ofReal.continuousAt.comp (hg.continuousAt (Metric.isOpen_ball.mem_nhds hzb)).abs
  have h1 : ∀ᶠ w in 𝓝 z, sz r p < ENNReal.ofReal |g w| ∧ ‖w‖ < r :=
    (hca.eventually (lt_mem_nhds hc)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds hz))
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 h1
  have hne : (O ∩ points halfUnit).Nonempty := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hOo z hzO
    have h2 : z + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ O := hb (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    refine ⟨_, h2, S11ZA.mem_ballWin.2 ⟨(hO _ h2).2.trans_le hr, ?_⟩⟩
    have h4 : (z + ((ε / 2 : ℝ) : ℂ) * Complex.I).im = z.im + ε / 2 := by simp
    show 0 < (z + ((ε / 2 : ℝ) : ℂ) * Complex.I).im
    rw [h4]; linarith
  obtain ⟨k, hk⟩ := dense_half.choose_spec.2 O hOo hne
  have hk : szPt k ∈ O := hk
  have h3 := hO _ hk
  refine absurd h3.1 (not_lt.2 ?_)
  refine le_trans ?_ (le_iSup _ k)
  show ENNReal.ofReal |g (szPt k)| ≤ _
  rw [ite_eq_left h3.2, szV_eq hg e]

/-- The size tends to 0 when the function vanishes at 0. -/
theorem sz_small {p : HField × HField} {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.ball 0 1)) (h0 : g 0 = 0)
    (e : restrictField halfUnit p.1 = restrictField halfUnit p.2 + regular halfUnit g) : Tendsto (fun r => sz r p) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hca : Tendsto (fun w => ENNReal.ofReal |g w|) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.continuousAt.comp (hg.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).abs).tendsto
    simpa [h0, Function.comp_def] using this
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hca.eventually (ge_mem_nhds hε))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine iSup_le fun k => ?_
  by_cases h : ‖szPt k‖ < r
  · rw [ite_eq_left h, szV_eq hg e]
    exact h1 _ (mem_ball_zero_iff.2 (h.trans hr.2))
  · rw [ite_eq_right h]; exact zero_le

end CriticalFK.P433
