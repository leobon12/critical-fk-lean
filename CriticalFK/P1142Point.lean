import CriticalFK.P25Mean

/-! P1142, deterministic part: in a cell of the union, the mean at the base point is close to the
weighted average of the mean of whichever single set has the comparable conformal radius. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1142
open P25 P25.Disc

variable {O VA VB : Set ℂ} {z : ℂ} {φ f φA fA φB fB : ℂ → ℂ}

/-- The part of the disc where the conformal radii are comparable is measurable. -/
theorem meas_part (hO : Cell O z φ f) (hA : Cell VA z φA fA) (hOA : O ⊆ VA) (c : ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 1) :
    MeasurableSet (ball (0 : ℂ) ρ ∩ {x | c * cr φA (f x) ≤ cr φ (f x)}) := by
  obtain ⟨hd, -, hm, -, hh⟩ := hO.trans_props hA hOA
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ
  have hhm := hyp_cont hd hm
  have e : ball (0 : ℂ) ρ ∩ {x | c * cr φA (f x) ≤ cr φ (f x)} =
      ball 0 ρ \ (ball 0 1 ∩ hyp (fun x => φA (f x)) ⁻¹' Iio c) := by
    ext x
    have q : ∀ hx : x ∈ ball (0 : ℂ) 1,
        c * cr φA (f x) ≤ cr φ (f x) ↔ c ≤ hyp (fun x => φA (f x)) x := fun hx => by
      rw [hh x hx, le_div_iff₀ (hA.cr_pos (hOA (hO.mf hx)))]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun h' => not_lt.2 ((q (hsub hx)).1 h) h'.2⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (q (hsub hx)).2 (not_lt.1 fun h' => h ⟨hsub hx, h'⟩)⟩
  rw [e]
  exact measurableSet_ball.diff (hhm.isOpen_inter_preimage isOpen_ball isOpen_Iio).measurableSet

theorem close_sum (hO : Cell O z φ f) (hA : Cell VA z φA fA) (hB : Cell VB z φB fB)
    (hOA : O ⊆ VA) (hOB : O ⊆ VB)
    (hcov : ∀ y ∈ O, infDist y VAᶜ ≤ infDist y Oᶜ ∨ infDist y VBᶜ ≤ infDist y Oᶜ)
    {u uA uB q : ℂ → ℝ}
    (q1 : ∀ y ∈ O, 1 / 48 * cr φA y ≤ cr φ y → q y = uA y)
    (q2 : ∀ y ∈ O, ¬ 1 / 48 * cr φA y ≤ cr φ y → q y = uB y)
    {η T ε : ℝ} (hη : 0 < η) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      ∫⁻ y, dens O φ ρ y * ENNReal.ofReal |u y - q y| ≤ ENNReal.ofReal ε * mass (ball 0 ρ) +
        ENNReal.ofReal (48 ^ 2) *
          ((∫⁻ y, dens VA φA ρ y * part O φ φA (1 / 48) η T (fun y => u y - uA y) y) +
          ∫⁻ y, dens VB φB ρ y * part O φ φB (1 / 48) η T (fun y => u y - uB y) y) := by
  obtain ⟨RA, hRA, h1⟩ := one_side hO hA hOA (fun y => u y - uA y)
    (show (0 : ℝ) < 1 / 48 by norm_num) hη hT (half_pos hε)
  obtain ⟨RB, hRB, h2⟩ := one_side hO hB hOB (fun y => u y - uB y)
    (show (0 : ℝ) < 1 / 48 by norm_num) hη hT (half_pos hε)
  refine ⟨max RA RB, max_lt hRA hRB, fun ρ hρ hρ1 => ?_⟩
  have hρA : RA < ρ := (le_max_left _ _).trans_lt hρ
  have hρB : RB < ρ := (le_max_right _ _).trans_lt hρ
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  have e : ((1 / 48 : ℝ) ^ 2)⁻¹ = 48 ^ 2 := by norm_num
  rw [e] at h1 h2
  set SA : Set ℂ := ball 0 ρ ∩ {x | 1 / 48 * cr φA (f x) ≤ cr φ (f x)} with hSA
  set SB : Set ℂ := ball 0 ρ ∩ {x | 1 / 48 * cr φB (f x) ≤ cr φ (f x)} with hSB
  have mA : MeasurableSet SA := meas_part hO hA hOA _ hρ1.le
  have hcovS : ball (0 : ℂ) ρ \ SA ⊆ SB := fun x hx => by
    have hfx := hO.mf (hsub hx.1)
    have k := (hO.cr_koebe hfx).1
    rcases hcov _ hfx with h | h
    · exact absurd ⟨hx.1, show 1 / 48 * cr φA (f x) ≤ cr φ (f x) by
        have := (hA.cr_koebe (hOA hfx)).2; linarith⟩ hx.2
    · exact ⟨hx.1, show 1 / 48 * cr φB (f x) ≤ cr φ (f x) by
        have := (hB.cr_koebe (hOB hfx)).2; linarith⟩
  rw [← hO.lintegral_dens hρ1.le fun y => ENNReal.ofReal |u y - q y|]
  calc _ = ∫⁻ x in SA ∪ (ball 0 ρ \ SA),
          ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |u (f x) - q (f x)| := by
        rw [union_sdiff_cancel inter_subset_left]
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in SA, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |u (f x) - uA (f x)|) +
        ∫⁻ x in ball 0 ρ \ SA, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |u (f x) - uB (f x)| := by
        refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
        · refine setLIntegral_congr_fun mA fun x hx => ?_
          rw [q1 _ (hO.mf (hsub hx.1)) hx.2]
        · refine setLIntegral_congr_fun (measurableSet_ball.diff mA) fun x hx => ?_
          rw [q2 _ (hO.mf (hsub hx.1)) fun h => hx.2 ⟨hx.1, h⟩]
    _ ≤ _ := add_le_add (h1 ρ hρA hρ1) ((lintegral_mono_set hcovS).trans (h2 ρ hρB hρ1))
    _ = _ := by
        have : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        rw [this]; ring

theorem dens_meas (hO : Cell O z φ f) {ρ : ℝ} (hρ : ρ ≤ 1) {u : ℂ → ℝ} (hu : ContinuousOn u O) :
    AEStronglyMeasurable (fun y => (dens O φ ρ y).toReal * u y) volume := by
  have hs : MeasurableSet (O ∩ {y | ‖φ y‖ < ρ}) := by
    rw [← hO.image_ball hρ]
    exact (isOpen_image isOpen_ball (hO.df.mono (ball_subset_ball hρ))
      (hO.injf.mono (ball_subset_ball hρ))).measurableSet
  have e : (fun y => (dens O φ ρ y).toReal * u y) = (O ∩ {y | ‖φ y‖ < ρ}).indicator
      fun y => ‖deriv φ y‖ ^ 2 * wt ‖φ y‖ * u y := by
    funext y
    by_cases hy : y ∈ O ∩ {y | ‖φ y‖ < ρ}
    · have h1 : ‖φ y‖ < 1 := by simpa using hO.mφ hy.1
      have h0 : 0 ≤ wt ‖φ y‖ := wt_nonneg le_rfl ⟨norm_nonneg _, h1⟩
      rw [dens, indicator_of_mem hy, indicator_of_mem hy, ENNReal.toReal_ofReal (by positivity)]
    · rw [dens, indicator_of_notMem hy, indicator_of_notMem hy]; simp
  rw [e, aestronglyMeasurable_indicator_iff hs]
  have c1 : ContinuousOn (fun y => ‖deriv φ y‖ ^ 2 * wt ‖φ y‖ * u y) O := by
    refine ((((hO.dφ.deriv hO.isOpen).continuousOn.norm).pow 2).mul ?_).mul hu
    exact (wt_cont le_rfl).comp hO.dφ.continuousOn.norm fun y hy =>
      ⟨norm_nonneg _, by simpa using hO.mφ hy⟩
  exact (c1.mono inter_subset_left).aestronglyMeasurable hs

/-- The mean value property in the cell, with integrability. -/
theorem mean_int (hO : Cell O z φ f) {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u O)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) :
    Integrable (fun y => (dens O φ ρ y).toReal * u y) ∧
      ∫ y, (dens O φ ρ y).toReal * u y = u z * (mass (ball 0 ρ)).toReal := by
  obtain ⟨r, hr, hr1⟩ := exists_between hρ
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hg : InnerProductSpace.HarmonicOnNhd (fun x => u (f x)) (ball 0 1) :=
    LQGMetric.harmonicOnNhd_comp_holo hO.isOpen isOpen_ball hu hO.df hO.mf
  have hgc : ContinuousOn (fun x => u (f x)) (closedBall 0 r) := fun x hx =>
    (hg x (hcl hx)).1.continuousAt.continuousWithinAt
  have huc : ContinuousOn u O := fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hgc
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMg : ∀ x ∈ closedBall (0 : ℂ) r, 0 ≤ u (f x) + M := fun x hx => by
    have h1 := hM₀ x hx
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (u (f x)), le_max_left M₀ 0]
  have hmt : mass (ball 0 ρ) ≠ ⊤ := (mass_lt_top hρ).ne
  -- the two nonnegative functions
  have key : ∀ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v O →
      (∀ x ∈ closedBall (0 : ℂ) r, 0 ≤ v (f x)) →
      Integrable (fun y => (dens O φ ρ y).toReal * v y) ∧
      ∫ y, (dens O φ ρ y).toReal * v y = v z * (mass (ball 0 ρ)).toReal := by
    intro v hv hv0
    have hvf : InnerProductSpace.HarmonicOnNhd (fun x => v (f x)) (ball 0 r) := fun x hx =>
      LQGMetric.harmonicOnNhd_comp_holo hO.isOpen isOpen_ball hv hO.df hO.mf x
        (hcl (ball_subset_closedBall hx))
    have hw : ∀ x ∈ ball (0 : ℂ) ρ, 0 ≤ wt ‖x‖ := fun x hx =>
      wt_nonneg hr1.le ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).trans hr⟩
    have hwm : Measurable fun x : ℂ => ENNReal.ofReal (wt ‖x‖) := by unfold wt; fun_prop
    have hrad := lintegral_radial hr.le hvf (fun x hx => hv0 x (ball_subset_closedBall hx))
      (wt_cont hr1.le) fun t ht => wt_nonneg hr1.le ht
    have hz0 : 0 ≤ v z := by
      have := hv0 0 (mem_closedBall_self (hρ0.trans hr).le); rwa [hO.zero] at this
    have hL : ∫⁻ y, dens O φ ρ y * ENNReal.ofReal (v y) =
        ENNReal.ofReal (v z) * mass (ball 0 ρ) := by
      rw [← hO.lintegral_dens hρ.le fun y => ENNReal.ofReal (v y)]
      calc _ = ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖ * v (f x)) :=
            setLIntegral_congr_fun measurableSet_ball fun x hx => by
              rw [ENNReal.ofReal_mul (hw x hx)]
        _ = _ := hrad
        _ = _ := by
            rw [mass, ← lintegral_const_mul _ hwm]
            refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
            rw [ENNReal.ofReal_mul (hw x hx), mul_comm, hO.zero]
    have hd : ∀ y, 0 ≤ (dens O φ ρ y).toReal * v y := fun y => by
      by_cases hy : y ∈ O ∩ {y | ‖φ y‖ < ρ}
      · refine mul_nonneg ENNReal.toReal_nonneg ?_
        have := hv0 (φ y) (by
          rw [mem_closedBall_zero_iff]; exact (hy.2.trans hr).le)
        rwa [hO.right y hy.1] at this
      · rw [dens, indicator_of_notMem hy]; simp
    have hdt : ∀ y, dens O φ ρ y ≠ ⊤ := fun y => by
      by_cases hy : y ∈ O ∩ {y | ‖φ y‖ < ρ}
      · rw [dens, indicator_of_mem hy]; exact ENNReal.ofReal_ne_top
      · rw [dens, indicator_of_notMem hy]; simp
    have hm := dens_meas hO hρ.le (u := v)
      fun x hx => (hv x hx).1.continuousAt.continuousWithinAt
    have e : ∀ y, ENNReal.ofReal ((dens O φ ρ y).toReal * v y) =
        dens O φ ρ y * ENNReal.ofReal (v y) := fun y => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hdt y)]
    constructor
    · refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hd), lintegral_congr e, hL]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmt.lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hd) hm, lintegral_congr e, hL,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hz0]
  have hcM : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => M) O := fun x _ =>
    InnerProductSpace.harmonicAt_const M
  obtain ⟨i1, e1⟩ := key (fun y => u y + M) (fun x hx => (hu x hx).add (hcM x hx)) hMg
  obtain ⟨i2, e2⟩ := key (fun _ => M) hcM fun _ _ => hM0
  have e : (fun y => (dens O φ ρ y).toReal * u y) = fun y =>
      (dens O φ ρ y).toReal * (u y + M) - (dens O φ ρ y).toReal * M := by funext y; ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, e1, e2]; ring

/-- The mean at the base point against the weighted average of a second function. -/
theorem mean_close (hO : Cell O z φ f) {u q w : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u O)
    (hq : Measurable q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hw : w =ᵐ[volume] fun y => (dens O φ ρ y).toReal) :
    ENNReal.ofReal |u z - (mass (ball 0 ρ)).toReal⁻¹ * ∫ y, w y * q y| * mass (ball 0 ρ) ≤
      ∫⁻ y, dens O φ ρ y * ENNReal.ofReal |u y - q y| := by
  have hmt : mass (ball 0 ρ) ≠ ⊤ := (mass_lt_top hρ).ne
  have hm0 : 0 < (mass (ball 0 ρ)).toReal := ENNReal.toReal_pos (mass_pos hρ0 hρ) hmt
  by_cases hfin : ∫⁻ y, dens O φ ρ y * ENNReal.ofReal |u y - q y| = ⊤
  · rw [hfin]; exact le_top
  obtain ⟨i1, e1⟩ := mean_int hO hu hρ0 hρ
  have huc : ContinuousOn u O := fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  have hdt : ∀ y, dens O φ ρ y ≠ ⊤ := fun y => by
    by_cases hy : y ∈ O ∩ {y | ‖φ y‖ < ρ}
    · rw [dens, indicator_of_mem hy]; exact ENNReal.ofReal_ne_top
    · rw [dens, indicator_of_notMem hy]; simp
  have m1 : AEStronglyMeasurable (fun y => (dens O φ ρ y).toReal) volume := by
    simpa using dens_meas hO hρ.le (u := fun _ => 1) continuousOn_const
  have m2 : AEStronglyMeasurable (fun y => (dens O φ ρ y).toReal * (u y - q y)) volume := by
    simp only [mul_sub]
    exact i1.1.sub (m1.mul hq.aestronglyMeasurable)
  have e : ∀ y, ENNReal.ofReal ‖(dens O φ ρ y).toReal * (u y - q y)‖ =
      dens O φ ρ y * ENNReal.ofReal |u y - q y| := fun y => by
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hdt y)]
  have i2 : Integrable (fun y => (dens O φ ρ y).toReal * (u y - q y)) := by
    refine ⟨m2, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_congr e]
    exact lt_top_iff_ne_top.2 hfin
  have i3 : Integrable (fun y => (dens O φ ρ y).toReal * q y) := by
    refine (i1.sub i2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have e2 : ∫ y, w y * q y = ∫ y, (dens O φ ρ y).toReal * q y :=
    integral_congr_ae (hw.mono fun y hy => by simp only; rw [hy])
  have e3 : (u z - (mass (ball 0 ρ)).toReal⁻¹ * ∫ y, w y * q y) * (mass (ball 0 ρ)).toReal =
      ∫ y, (dens O φ ρ y).toReal * (u y - q y) := by
    simp only [mul_sub]
    rw [integral_sub i1 i3, e1, e2]; field_simp
  calc _ = ENNReal.ofReal |∫ y, (dens O φ ρ y).toReal * (u y - q y)| := by
        rw [← e3, abs_mul, abs_of_pos hm0, ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_toReal hmt]
    _ ≤ ENNReal.ofReal (∫ y, ‖(dens O φ ρ y).toReal * (u y - q y)‖) :=
        ENNReal.ofReal_le_ofReal (by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
    _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal i2.norm (Eventually.of_forall fun _ => norm_nonneg _),
          lintegral_congr e]

end CriticalFK.P1142
