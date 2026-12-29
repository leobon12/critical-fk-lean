import CriticalFK.P205Chart
import CriticalFK.P205Max
import IGBlueprint.Lib.N80_1GreenDisk

/-! P205: the inverse of a disk chart on the sphere, collars, and the logarithm with one
pole in the disk. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
namespace CriticalFK.P205

variable {f : SphereMap} {V S : Region}

/-- The disk coordinate of a point of the sphere. -/
def inv (f : SphereMap) (x : Sph) : ℂ := value (InverseOn f disc x)

theorem inv_spec (hf : Extended f disc V) {x : Sph} (hx : x ∈ V) :
    ‖inv f x‖ < 1 ∧ f (pt (inv f x)) = x := by
  obtain ⟨y, hy, hy'⟩ := hf.1.2.2.1.surjOn hx
  obtain ⟨⟨w, hw, hw'⟩, h2⟩ :=
    Classical.epsilon_spec (p := fun y => y ∈ disc ∧ f y = x) ⟨y, hy, hy'⟩
  have h3 : InverseOn f disc x = pt w := hw'.symm
  have h4 : inv f x = w := by unfold inv; rw [h3]; rfl
  rw [h4]
  exact ⟨mem_ball_zero_iff.1 hw, by rw [← h2, hw']⟩

theorem inv_ball (hf : Extended f disc V) {x : Sph} (hx : x ∈ V) : inv f x ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.2 (inv_spec hf hx).1

theorem inv_chart (hf : Extended f disc V) {w : ℂ} (hw : ‖w‖ < 1) : inv f (f (pt w)) = w := by
  have h1 := inv_spec hf (disc_in hf hw)
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn
    (Lib.N74_1Full.mem_disc (mem_ball_zero_iff.2 h1.1))
    (Lib.N74_1Full.mem_disc (mem_ball_zero_iff.2 hw)) h1.2)

theorem inv_cont (hf : Extended f disc V) : ContinuousOn (inv f) V := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨(fun z => f (pt z)) '' (closedBall 0 1 ∩ C),
    (((isCompact_closedBall (0:ℂ) 1).inter_right hC).image_of_continuousOn
      ((chart_cont hf).mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := inv_spec hf h2
    exact ⟨⟨inv f x, ⟨mem_closedBall_zero_iff.2 h3.1.le, h1⟩, h3.2⟩, h2⟩
  · rintro ⟨⟨w, ⟨h1, h2⟩, rfl⟩, h3⟩
    have h4 : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 h1) fun h => disc_out hf h h3
    refine ⟨?_, h3⟩
    show inv f (f (pt w)) ∈ C
    rwa [inv_chart hf h4]

/-- A closed part of the region stays away from the circle. -/
theorem exists_avoid (hf : Extended f disc V) (hS : IsClosed S) (hSV : S ⊆ V) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → f (pt w) ∉ S := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, one_pos, fun w _ _ => by rw [h]; exact notMem_empty _⟩
  obtain ⟨x, hx, hm⟩ := hS.isCompact.exists_isMaxOn h ((inv_cont hf).mono hSV).norm
  refine ⟨‖inv f x‖, norm_nonneg _, (inv_spec hf (hSV hx)).1, fun w h1 h2 h3 => ?_⟩
  have h4 : ‖inv f (f (pt w))‖ ≤ ‖inv f x‖ := hm h3
  rw [inv_chart hf h2] at h4
  exact absurd h1 (not_lt.2 h4)

/-- The chart tends to its boundary value. -/
theorem chart_tendsto (hf : Extended f disc V) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun w => f (pt w)) (𝓝[ball 0 1] ζ) (𝓝 (f (pt ζ))) :=
  (chart_cont hf ζ (mem_closedBall_zero_iff.2 hζ.le)).tendsto.mono_left
    (nhdsWithin_mono _ ball_subset_closedBall)

/-- The part of the region inside a smaller disk is compact. -/
theorem inner_compact (hf : Extended f disc V) {r : ℝ} (hr : r < 1) :
    IsCompact ((fun z => f (pt z)) '' closedBall 0 r) ∧ (fun z => f (pt z)) '' closedBall 0 r ⊆ V := by
  refine ⟨(isCompact_closedBall (0:ℂ) r).image_of_continuousOn
    ((chart_cont hf).mono (closedBall_subset_closedBall hr.le)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact disc_in hf ((mem_closedBall_zero_iff.1 hw).trans_lt hr)

/-- The disk automorphism which sends `a` to zero. -/
def blaschke (a w : ℂ) : ℂ := (w - a) / (1 - (starRingEnd ℂ) a * w)

theorem blaschke_den {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : 1 - (starRingEnd ℂ) a * w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have h1 := congrArg norm h
  rw [norm_one, norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg w]

theorem blaschke_id (a w : ℂ) : ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 - ‖w - a‖ ^ 2 =
    (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem blaschke_circle {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) : ‖blaschke a w‖ = 1 := by
  have h1 := blaschke_id a w
  rw [hw, one_pow, sub_self, mul_zero, sub_eq_zero] at h1
  have h2 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  unfold blaschke
  rw [norm_div, ← h2, div_self (norm_ne_zero_iff.2 (blaschke_den ha hw.le))]

theorem blaschke_lt {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : ‖blaschke a w‖ < 1 := by
  have h1 := blaschke_id a w
  have h2 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg w])
  unfold blaschke
  rw [norm_div, div_lt_one (norm_pos_iff.2 (blaschke_den ha hw.le))]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

theorem blaschke_analytic {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (blaschke a) w :=
  (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (blaschke_den ha hw)

theorem blaschke_ne {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (h : w ≠ a) : blaschke a w ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 h) (blaschke_den ha hw)

/-- The logarithm with its pole at `a`, zero on the circle. -/
def dip (a w : ℂ) : ℝ := Real.log ‖blaschke a w‖

theorem dip_harmonic {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (h : w ≠ a) : HarmonicAt (dip a) w :=
  (blaschke_analytic ha hw).harmonicAt_log_norm (blaschke_ne ha hw h)

theorem dip_circle {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) : dip a w = 0 := by
  unfold dip; rw [blaschke_circle ha hw, Real.log_one]

theorem dip_neg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) (h : w ≠ a) : dip a w < 0 :=
  Real.log_neg (norm_pos_iff.2 (blaschke_ne ha hw.le h)) (blaschke_lt ha hw)

theorem dip_nonpos {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : dip a w ≤ 0 :=
  Real.log_nonpos (norm_nonneg _) (blaschke_lt ha hw).le

/-- Away from its pole the logarithm is bounded. -/
theorem dip_bound {a : ℂ} (ha : ‖a‖ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ w, ‖w‖ < 1 → η ≤ ‖w - a‖ → |dip a w| ≤ C := by
  refine ⟨-Real.log (η / 2), fun w hw h => ?_⟩
  rw [abs_of_nonpos (dip_nonpos ha hw)]
  refine neg_le_neg (Real.log_le_log (by positivity) ?_)
  unfold blaschke
  rw [norm_div]
  have h1 : ‖1 - (starRingEnd ℂ) a * w‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg w]
  have h2 : 0 < ‖1 - (starRingEnd ℂ) a * w‖ := norm_pos_iff.2 (blaschke_den ha hw.le)
  rw [div_le_div_iff₀ two_pos h2]
  nlinarith

/-- Near its pole the logarithm is below any level. -/
theorem dip_deep {a : ℂ} (ha : ‖a‖ < 1) (M : ℝ) :
    ∃ η > 0, ∀ w, ‖w‖ < 1 → w ≠ a → ‖w - a‖ < η → dip a w < -M := by
  have h1 : Tendsto (fun w => ‖blaschke a w‖) (𝓝 a) (𝓝 0) := by
    have h2 := (blaschke_analytic ha ha.le).continuousAt.norm.tendsto
    have h3 : blaschke a a = 0 := by simp [blaschke]
    rwa [h3, norm_zero] at h2
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const (Real.exp_pos (-M)))
  refine ⟨η, hη, fun w hw hwa h => ?_⟩
  have h3 := h2 (by rwa [dist_eq_norm])
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (blaschke_ne ha hw.le hwa))).2 h3

end CriticalFK.P205
