import CriticalFK.P106Tail
import CriticalFK.S05Statements2

/-! P106: the two normalizations determine the tail chart. -/
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {g : Geometry}

/-- A chart read in the half-plane of the remaining domain. -/
def aut (g : Geometry) (s : ℝ≥0) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  fwdMap (drv g) s (Complex.exp (F (Complex.log z)))

theorem fwd_bij (hg : Gen g) (s : ℝ≥0) : BijOn (fwdMap (drv g) s) (dom g s) QuantumZipper.H := by
  have h := QuantumZipper.K3.isConformalOnto_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg
  exact ⟨QuantumZipper.FwdHolo.mapsTo_fwdMap hg.drv_cont s.coe_nonneg, h.injOn, h.image_eq.symm.subset⟩

theorem exp_bij (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) :
    BijOn Complex.exp (stripDomain (targetComponent (fieldParent h) g s)) (dom g s) := by
  rw [strip_target h hg]
  refine ⟨fun u hu => hu.2, fun u hu v hv e => S06P9.conf_exp.inj hu.1 hv.1 e, fun w hw => ?_⟩
  exact ⟨Complex.log w, ⟨log_mem hw.1, by rw [exp_log hw.1]; exact hw⟩, exp_log hw.1⟩

theorem log_bij : BijOn Complex.log QuantumZipper.H (points quantumStrip) :=
  ⟨fun _ hz => log_mem hz, S06P9.conf_log.inj, fun u hu => ⟨_, exp_mem hu, log_exp hu⟩⟩

theorem aut_conf (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) {F : ℂ → ℂ}
    (hF : TailChart (targetComponent (fieldParent h) g s) F) :
    IsConformalBijection (aut g s F) QuantumZipper.H QuantumZipper.H := by
  have hb := ((fwd_bij hg s).comp (exp_bij h hg s)).comp (hF.2.1.comp log_bij)
  refine ⟨fun z hz => ?_, hb⟩
  have h1 : DifferentiableAt ℂ Complex.log z :=
    S06P9.conf_log.diff.differentiableAt (hWin.isOpen.mem_nhds hz)
  have h2 : DifferentiableAt ℂ F (Complex.log z) :=
    hF.1.differentiableAt (quantumStrip.isOpen.mem_nhds (log_mem hz))
  have h3 : Complex.exp (F (Complex.log z)) ∈ dom g s :=
    (exp_bij h hg s).mapsTo (hF.2.1.mapsTo (log_mem hz))
  have h4 : DifferentiableAt ℂ (fwdMap (drv g) s) (Complex.exp (F (Complex.log z))) :=
    (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hg.drv_cont s.coe_nonneg h3).differentiableAt
  exact (h4.comp z (Complex.differentiableAt_exp.comp z (h2.comp z h1))).differentiableWithinAt

/-- The chart in the half-plane is asymptotic to the identity. -/
theorem aut_ratio (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) {F : ℂ → ℂ}
    (hF : TailChart (targetComponent (fieldParent h) g s) F) :
    Tendsto (fun z => aut g s F z / z) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 1) := by
  obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hH : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H, z ∈ QuantumZipper.H :=
    mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun z => Complex.exp (F (Complex.log z) - Complex.log z))
      (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 1) := by
    have h2 : Tendsto (fun z => F (Complex.log z) - Complex.log z)
        (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨R, hR⟩ := hF.2.2 ε hε
      filter_upwards [hH, hn.eventually_gt_atTop (Real.exp R)] with z hz hzR
      rw [dist_zero_right]
      refine hR _ (log_mem hz) ?_
      rw [Complex.log_re]
      exact (Real.lt_log_iff_exp_lt ((Real.exp_pos R).trans hzR)).2 hzR
    have := (Complex.continuous_exp.tendsto 0).comp h2
    rwa [Complex.exp_zero] at this
  have h3 : Tendsto (fun z => (aut g s F z - Complex.exp (F (Complex.log z))) / z)
      (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z => C / ‖z‖) ?_ (hn.const_div_atTop C)
    filter_upwards [hH] with z hz
    have h4 : Complex.exp (F (Complex.log z)) ∈ dom g s :=
      (exp_bij h hg s).mapsTo (hF.2.1.mapsTo (log_mem hz))
    have h5 := hC _ ((fwd_bij hg s).mapsTo h4)
    rw [Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg h4] at h5
    rw [norm_div, ← norm_neg (aut g s F z - _), neg_sub]
    gcongr
    exact h5
  have h6 := h3.add h1
  rw [zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [hH] with z hz
  have hz0 : z ≠ 0 := fun h0 => by
    have : 0 < z.im := hz
    rw [h0] at this; simp at this
  rw [Complex.exp_sub, exp_log hz, ← add_div, sub_add_cancel]

/-- **Uniqueness of the tail chart.** -/
theorem chart_unique (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) {F : ℂ → ℂ}
    (hF : TailChart (targetComponent (fieldParent h) g s) F) (ht : TipEnd (fieldParent h) g s F) :
    EqOn F (tc g s) (points quantumStrip) := by
  set l := Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H with hl
  have hr := aut_ratio h hg s hF
  have hn : Tendsto (fun z : ℂ => ‖z‖) l atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hray : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) atTop l := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
    · refine tendsto_abs_atTop_atTop.congr fun x => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      show 0 < ((x : ℂ) * Complex.I).im
      simpa using hx
  have hne : ∀ᶠ z in l, z ≠ 0 := by
    filter_upwards [hn.eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.1 hz
  have hinf : Tendsto (aut g s F) l (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have h1 := (hr.norm).pos_mul_atTop (by simp) hn
    refine h1.congr' ?_
    filter_upwards [hne] with z hz
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  obtain ⟨a, b, -, hab⟩ := Lib.N1_1.affine_of_aut_H (aut_conf h hg s hF) hinf
  have ha : a = 1 := by
    have h1 := hr.comp hray
    have h2 : Tendsto (fun x : ℝ => (a : ℂ) + (b : ℂ) * ((x : ℂ) * Complex.I)⁻¹) atTop (𝓝 a) := by
      have h3 : Tendsto (fun x : ℝ => ((x : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp (tendsto_inf.1 hray).1
      simpa using tendsto_const_nhds.add (h3.const_mul (b : ℂ))
    have h4 := tendsto_nhds_unique (h1.congr' ?_) h2
    · exact_mod_cast h4.symm
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') Complex.I_ne_zero
    show aut g s F ((x : ℂ) * Complex.I) / ((x : ℂ) * Complex.I) = _
    rw [hab _ (show 0 < ((x : ℂ) * Complex.I).im by simpa using hx), add_div,
      mul_div_cancel_right₀ _ hx0, div_eq_mul_inv]
  have hb : b = 0 := by
    by_contra hb0
    have hpos : 0 < |b| := abs_pos.2 hb0
    have h1 := ht (Real.log (|b| / 2))
    obtain ⟨y, ⟨u, hu, hur, hue⟩, hy⟩ :=
      (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < |b| / 2 by positivity))).exists
    have hyH : (y : ℂ) * Complex.I ∈ QuantumZipper.H := show 0 < ((y : ℂ) * Complex.I).im by
      simpa using hy.1
    rw [tip_eq h hg s hy.1] at hue
    have h2 : Complex.exp (F u) = fwdMapInv (drv g) s ((y : ℂ) * Complex.I) :=
      cayley_bij.injOn ((exp_bij h hg s).mapsTo (hF.2.1.mapsTo hu)).1 (inv_mem hg s hyH).1 hue
    have h3 : aut g s F (Complex.exp u) = (y : ℂ) * Complex.I := by
      unfold aut
      rw [log_exp hu, h2]
      exact QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hyH
    rw [hab _ (exp_mem hu), ha, Complex.ofReal_one, one_mul] at h3
    have h4 : (b : ℂ) = (y : ℂ) * Complex.I - Complex.exp u := by rw [← h3]; ring
    have h5 : |b| ≤ y + Real.exp u.re := by
      have := norm_sub_le ((y : ℂ) * Complex.I) (Complex.exp u)
      rw [← h4, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hy.1.le, Complex.norm_exp] at this
      exact this
    have h6 := (Real.lt_log_iff_exp_lt (show (0 : ℝ) < |b| / 2 by positivity)).1 hur
    linarith [hy.2]
  intro u hu
  have h1 := hab _ (exp_mem hu)
  rw [ha, hb, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero] at h1
  unfold aut at h1
  rw [log_exp hu] at h1
  have h2 := (exp_bij h hg s).mapsTo (hF.2.1.mapsTo hu)
  have h3 := Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg h2
  rw [h1] at h3
  unfold tc
  rw [h3, log_exp (hF.2.1.mapsTo hu).2]

/-- **The chosen chart.** -/
theorem tailChart_spec (γ : ℝ) (h : S04.StripField) (hg : Gen g) (t : ℝ≥0) :
    TailChart (targetComponent (fieldParent h) g (completeAt γ (fieldParent h) g t)) (tailChart γ h g t) ∧
    TipEnd (fieldParent h) g (completeAt γ (fieldParent h) g t) (tailChart γ h g t) := by
  have hx : ∃ F, TailChart (targetComponent (fieldParent h) g (completeAt γ (fieldParent h) g t)) F ∧
      TipEnd (fieldParent h) g (completeAt γ (fieldParent h) g t) F :=
    ⟨_, tc_tailChart h hg _, tc_tip h hg _⟩
  have he : tailChart γ h g t = hx.choose := dite_eq_left hx
  rw [he]
  exact hx.choose_spec

theorem tailChart_eq (γ : ℝ) (h : S04.StripField) (hg : Gen g) (t : ℝ≥0) :
    EqOn (tailChart γ h g t) (tc g (completeAt γ (fieldParent h) g t)) (points quantumStrip) :=
  chart_unique h hg _ (tailChart_spec γ h hg t).1 (tailChart_spec γ h hg t).2

end CriticalFK.P106
