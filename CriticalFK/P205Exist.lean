import CriticalFK.P205Inverse
import CriticalFK.P205Solve
import CriticalFK.P205Vanish

/-! P205: the bounded harmonic function on a region minus a closed set, with a constant on the
boundary of the region and two constants on the two sides of the set. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
namespace CriticalFK.P205

variable {f F : SphereMap} {V S : Region}

/-- The two values on the circle of the chart of the complement of the set. -/
def step (c l : ℝ) (ζ : ℂ) : ℝ := c + l * (if ζ.im > 0 then -1 else 1)

theorem step_continuousAt (c l : ℝ) {ζ : ℂ} (h : ζ.im ≠ 0) : ContinuousAt (step c l) ζ := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · refine (continuousAt_const (y := c + l * 1)).congr ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1] with w hw
    have : ¬ w.im > 0 := not_lt.2 (le_of_lt hw)
    simp only [step, ite_eq_right this]
  · refine (continuousAt_const (y := c + l * (-1))).congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1] with w hw
    have : w.im > 0 := hw
    simp only [step, ite_eq_left this]

theorem step_measurable (c l : ℝ) : Measurable (step c l) :=
  measurable_const.add (measurable_const.mul (Measurable.ite
    (measurableSet_lt measurable_const Complex.measurable_im) measurable_const measurable_const))

theorem step_bound (c l : ℝ) (ζ : ℂ) : |step c l ζ| ≤ |c| + |l| := by
  unfold step
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  split_ifs <;> simp

/-- The bounded harmonic function in the disk with these two values. -/
theorem exists_step (c l : ℝ) : ∃ B : ℂ → ℝ, HarmonicOnNhd B (ball 0 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, |B z| ≤ |c| + |l|) ∧
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.im ≠ 0 → Tendsto B (𝓝[ball 0 1] ζ) (𝓝 (step c l ζ)) := by
  have hcis : Continuous fun s : ℝ => Complex.exp (s * Complex.I) := by fun_prop
  obtain ⟨B, h1, h2, h3⟩ := Root80_5.exists_disk_poisson
    (fun s => step c l (Complex.exp (s * Complex.I)))
    ((step_measurable c l).comp hcis.measurable) (fun s => by
      simp only
      congr 1
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]) (fun s => step_bound c l _)
  refine ⟨B, h1, h2, fun ζ hζ hi => ?_⟩
  have he : Complex.exp ((ζ.arg : ℂ) * Complex.I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ, Complex.ofReal_one, one_mul] at this
  have h4 := h3 ζ.arg (ContinuousAt.comp (f := fun s : ℝ => Complex.exp (s * Complex.I))
    (g := step c l) (by rw [he]; exact step_continuousAt c l hi) hcis.continuousAt)
  simpa only [he] using h4

/-- The plane points of the region off the set. -/
def cutArea (V S : Region) : Set ℂ := {z | pt z ∈ V ∧ pt z ∉ S}

theorem cutArea_open (hV : IsOpen V) (hS : IsClosed S) : IsOpen (cutArea V S) :=
  (hV.inter hS.isOpen_compl).preimage OnePoint.continuous_coe

theorem ball_neBot {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (𝓝[ball (0:ℂ) 1] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact hζ.le

theorem circle_closure (hf : Extended f disc V) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : f (pt ζ) ∈ closure V := by
  have := ball_neBot hζ
  refine mem_closure_of_tendsto (chart_tendsto hf hζ) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using disc_in hf (mem_ball_zero_iff.1 hw)

theorem collar_ball {ρ : ℝ} (hρ : ρ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∀ᶠ w in 𝓝[ball (0:ℂ) 1] ζ, ρ < ‖w‖ ∧ ‖w‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (show ρ < ‖ζ‖ by rwa [hζ]))] with w h1 h2
  exact ⟨h2, mem_ball_zero_iff.1 h1⟩

/-- **Existence.** -/
theorem exists_mean (hf : Extended f disc V) (hF : Extended F disc Sᶜ) (hS : IsClosed S)
    (hSV : S ⊆ V) {z₀ : Sph} (hz₀ : z₀ ∉ closure V) (d c l : ℝ) :
    ∃ u : ℂ → ℝ, (∃ C, ∀ z, |u z| ≤ C) ∧ HarmonicOnNhd u (cutArea V S) ∧
      (∀ z ∉ cutArea V S, u z = 0) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun w => u (localCoord f w)) (𝓝[ball 0 1] ζ) (𝓝 d)) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.im ≠ 0 →
        Tendsto (fun w => u (localCoord F w)) (𝓝[ball 0 1] ζ) (𝓝 (step c l ζ)) := by
  classical
  have hVo : IsOpen V := hf.1.2.1.1
  have hzS : z₀ ∈ Sᶜ := fun h => hz₀ (subset_closure (hSV h))
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_step c l
  have hcirc : ∀ {w : ℂ}, w ∈ sphere (0:ℂ) 1 → ‖w‖ = 1 := fun h => mem_sphere_zero_iff_norm.1 h
  have hfout : ∀ w ∈ sphere (0:ℂ) 1, f (pt w) ∈ Sᶜ := fun w hw h => disc_out hf (hcirc hw) (hSV h)
  have hFout : ∀ w ∈ sphere (0:ℂ) 1, F (pt w) ∈ V := fun w hw =>
    hSV (not_not.1 (disc_out hF (hcirc hw)))
  set p : ℂ → ℂ := fun w => inv F (f (pt w)) with hp
  set q : ℂ → ℂ := fun w => inv f (F (pt w)) with hq
  set a := inv F z₀ with ha
  have ha1 : ‖a‖ < 1 := (inv_spec hF hzS).1
  have hpc : ContinuousOn p (sphere 0 1) :=
    (inv_cont hF).comp ((chart_cont hf).mono sphere_subset_closedBall) hfout
  have hqc : ContinuousOn q (sphere 0 1) :=
    (inv_cont hf).comp ((chart_cont hF).mono sphere_subset_closedBall) hFout
  have hpb : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1 := fun w hw => inv_ball hF (hfout w hw)
  have hqb : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1 := fun w hw => inv_ball hf (hFout w hw)
  have hpa : ∀ w ∈ sphere (0:ℂ) 1, p w ≠ a := fun w hw h => by
    have h1 := (inv_spec hF (hfout w hw)).2
    have h2 := (inv_spec hF hzS).2
    have h3 : f (pt w) = z₀ := by rw [← h1, ← h2]; exact congrArg (fun x => F (pt x)) h
    exact hz₀ (h3 ▸ circle_closure hf (hcirc hw))
  set γ : ℂ → ℝ := fun w => dip a (p w) with hγ
  have hdipc : ∀ w, ‖w‖ < 1 → w ≠ a → ContinuousAt (dip a) w := fun w h1 h2 =>
    (dip_harmonic ha1 h1.le h2).1.continuousAt
  have hγc : Data γ := fun w hw =>
    (hdipc _ (mem_ball_zero_iff.1 (hpb w hw)) (hpa w hw)).comp_continuousWithinAt (hpc w hw)
  have hγ0 : ∀ w ∈ sphere (0:ℂ) 1, γ w < 0 := fun w hw =>
    dip_neg ha1 (mem_ball_zero_iff.1 (hpb w hw)) (hpa w hw)
  have hBc : ContinuousOn B (ball 0 1) := fun w hw =>
    (hB1 w hw).1.continuousAt.continuousWithinAt
  have hrD : Data fun w => d + (-1) * B (p w) :=
    (data_const d).add (Data.mul (-1) (hBc.comp hpc hpb))
  obtain ⟨ε, G, hG, hfix⟩ := exists_fixed hpc hpb hqc hqb hγc hγ0 hrD
  set K : ℂ → ℝ := fun ζ => pois G (q ζ) with hK
  have hKD : Data K := data_comp hG hqc hqb
  set e := ε * pois G 0 with he
  set E : Sph → ℝ := fun x => pois G (inv f x) + B (inv F x) - pois K (inv F x) -
    e * dip a (inv F x) with hE
  -- bounds
  obtain ⟨C₁, hC₁⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hG
  obtain ⟨C₂, hC₂⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hKD
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ x ∈ V, x ∉ S → η ≤ ‖inv F x - a‖ := by
    have h1 : ContinuousAt (fun w => F (pt w)) a :=
      ((chart_cont hF).mono ball_subset_closedBall).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha1))
    have h2 : (closure V)ᶜ ∈ 𝓝 (F (pt a)) := by
      rw [(inv_spec hF hzS).2]; exact isClosed_closure.isOpen_compl.mem_nhds hz₀
    obtain ⟨η, hη, h3⟩ := Metric.mem_nhds_iff.1 (h1 h2)
    refine ⟨η, hη, fun x hx hxS => not_lt.1 fun h => ?_⟩
    have h4 := h3 (mem_ball_iff_norm.2 h)
    simp only [mem_preimage, (inv_spec hF hxS).2] at h4
    exact h4 (subset_closure hx)
  obtain ⟨C₃, hC₃⟩ := dip_bound ha1 hη
  have hEb : ∀ x ∈ V, x ∉ S → |E x| ≤ C₁ + (|c| + |l|) + C₂ + |e| * C₃ := by
    intro x hx hxS
    have h1 := pois_bound hG hC₁ (inv_ball hf hx)
    have h2 := hB2 _ (inv_ball hF hxS)
    have h3 := pois_bound hKD hC₂ (inv_ball hF hxS)
    have h4 := hC₃ _ (inv_spec hF hxS).1 (hfar x hx hxS)
    have h5 : |e * dip a (inv F x)| ≤ |e| * C₃ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    simp only [hE]
    rw [abs_le] at h1 h2 h3 h5 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
  -- the limits of the four terms
  have hinvf : ∀ x ∈ V, ContinuousAt (inv f) x := fun x hx =>
    (inv_cont hf).continuousAt (hVo.mem_nhds hx)
  have hinvF : ∀ x ∈ Sᶜ, ContinuousAt (inv F) x := fun x hx =>
    (inv_cont hF).continuousAt (hS.isOpen_compl.mem_nhds hx)
  have hPc : ∀ {G : ℂ → ℝ}, Data G → ∀ z ∈ ball (0:ℂ) 1, ContinuousAt (pois G) z := fun h z hz =>
    (pois_harmonic h z hz).1.continuousAt
  refine ⟨fun z => if z ∈ cutArea V S then E (pt z) else 0,
    ⟨C₁ + (|c| + |l|) + C₂ + |e| * C₃, fun z => ?_⟩, fun z hz => ?_, fun z hz => ite_eq_right hz,
    fun ζ hζ => ?_, fun ζ hζ hi => ?_⟩
  · simp only
    split_ifs with h
    · exact hEb _ h.1 h.2
    · rw [abs_zero]
      have h1 := (norm_nonneg _).trans (hC₁ 1 (by simp))
      have h2 := (norm_nonneg _).trans (hC₂ 1 (by simp))
      have h3 : 0 ≤ C₃ := by
        have hx : f (pt 0) ∈ V := disc_in hf (by simp)
        by_contra hneg
        have h4 : ∀ x ∈ V, x ∈ S := fun x hx => by
          by_contra hxS
          have := (abs_nonneg _).trans (hC₃ _ (inv_spec hF hxS).1 (hfar x hx hxS))
          exact hneg this
        have h5 : V = S := Subset.antisymm h4 hSV
        have h6 : IsClopen V := ⟨h5 ▸ hS, hVo⟩
        have h7 : V = univ := h6.eq_univ ⟨_, hx⟩
        exact hz₀ (by rw [h7, closure_univ]; trivial)
      positivity
  · have hO := cutArea_open hVo hS
    have h1 : AnalyticAt ℂ (coord f) z :=
      (coord_diff hf).analyticAt ((flat_open hVo).mem_nhds hz.1)
    have h2 : AnalyticAt ℂ (coord F) z :=
      (coord_diff hF).analyticAt ((flat_open hS.isOpen_compl).mem_nhds hz.2)
    have hb1 : coord f z ∈ ball (0:ℂ) 1 := inv_ball hf hz.1
    have hb2 : coord F z ∈ ball (0:ℂ) 1 := inv_ball hF hz.2
    have hne : coord F z ≠ a := fun h => by
      have h3 : η ≤ ‖coord F z - a‖ := hfar _ hz.1 hz.2
      rw [h, sub_self, norm_zero] at h3
      linarith
    have k1 := Lib.N80GreenDisk.harmonicAt_comp (u := pois G) (pois_harmonic hG _ hb1) h1
    have k2 := Lib.N80GreenDisk.harmonicAt_comp (u := B) (hB1 _ hb2) h2
    have k3 := Lib.N80GreenDisk.harmonicAt_comp (u := pois K) (pois_harmonic hKD _ hb2) h2
    have k4 := Lib.N80GreenDisk.harmonicAt_comp (u := dip a)
      (dip_harmonic ha1 (mem_ball_zero_iff.1 hb2).le hne) h2
    refine (harmonicAt_congr_nhds ?_).1 (((k1.add k2).sub k3).sub (k4.const_smul (c := e)))
    filter_upwards [hO.mem_nhds hz] with y hy
    simp only [ite_eq_left hy]
    rfl
  · -- the outer boundary
    have hζs : ζ ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.2 hζ
    have t0 := chart_tendsto hf hζ
    have t1 : Tendsto (fun w => inv F (f (pt w))) (𝓝[ball 0 1] ζ) (𝓝 (p ζ)) :=
      (hinvF _ (hfout ζ hζs)).tendsto.comp t0
    have k1 := pois_tendsto hG hζs
    have k2 := (hBc.continuousAt (isOpen_ball.mem_nhds (hpb ζ hζs))).tendsto.comp t1
    have k3 := (hPc hKD _ (hpb ζ hζs)).tendsto.comp t1
    have k4 := (hdipc _ (mem_ball_zero_iff.1 (hpb ζ hζs)) (hpa ζ hζs)).tendsto.comp t1
    have k5 := ((k1.add k2).sub k3).sub (k4.const_mul e)
    have h1 : G ζ + B (p ζ) - pois K (p ζ) - e * dip a (p ζ) = d := by
      have h2 := hfix ζ hζs
      unfold loopOp at h2
      rw [h2]
      ring
    rw [← h1]
    refine k5.congr' ?_
    obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
    obtain ⟨ρ', -, hρ', hav⟩ := exists_avoid hf hS hSV
    filter_upwards [collar_ball hρ hζ, collar_ball hρ' hζ] with w h2 h3
    have h4 : pt (localCoord f w) = f (pt w) := pt_local (hfin w h2.1 h2.2)
    have h5 : localCoord f w ∈ cutArea V S := by
      show pt _ ∈ V ∧ pt _ ∉ S
      rw [h4]; exact ⟨disc_in hf h2.2, hav w h3.1 h3.2⟩
    simp only [ite_eq_left h5, hE, h4, inv_chart hf h2.2, Function.comp_apply]
  · -- the two sides of the set
    have hζs : ζ ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.2 hζ
    have t0 := chart_tendsto hF hζ
    have t1 : Tendsto (fun w => inv f (F (pt w))) (𝓝[ball 0 1] ζ) (𝓝 (q ζ)) :=
      (hinvf _ (hFout ζ hζs)).tendsto.comp t0
    have k1 := (hPc hG _ (hqb ζ hζs)).tendsto.comp t1
    have k2 := hB3 ζ hζ hi
    have k3 := pois_tendsto hKD hζs
    have hζa : ζ ≠ a := fun h => by rw [h] at hζ; linarith
    have k4 : Tendsto (dip a) (𝓝[ball 0 1] ζ) (𝓝 (dip a ζ)) :=
      ((dip_harmonic ha1 hζ.le hζa).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have k5 := ((k1.add k2).sub k3).sub (k4.const_mul e)
    have h1 : pois G (q ζ) + step c l ζ - K ζ - e * dip a ζ = step c l ζ := by
      rw [dip_circle ha1 hζ]
      simp only [hK]
      ring
    rw [h1] at k5
    refine k5.congr' ?_
    obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hF
    filter_upwards [collar_ball hρ hζ, t0 (hVo.mem_nhds (hFout ζ hζs))] with w h2 h3
    have h4 : pt (localCoord F w) = F (pt w) := pt_local (hfin w h2.1 h2.2)
    have h5 : localCoord F w ∈ cutArea V S := by
      show pt _ ∈ V ∧ pt _ ∉ S
      rw [h4]; exact ⟨h3, disc_in hF h2.2⟩
    simp only [ite_eq_left h5, hE, h4, inv_chart hF h2.2, Function.comp_apply]

end CriticalFK.P205
