import CriticalFK.P106Target
import CriticalFK.P106Far
import CriticalFK.P106Expand
import IGBlueprint.Lib.N1_1Aut

/-! P106: the explicit tail chart `u ↦ log f_s⁻¹(e^u)`. -/
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (fwdMap fwdMapInv fwdHull)

/-- The explicit chart of the remaining strip. -/
def tc (g : Geometry) (s : ℝ≥0) (u : ℂ) : ℂ := Complex.log (fwdMapInv (drv g) s (Complex.exp u))

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < Real.pi := by
  have ho : IsOpen stripArea :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  show z ∈ interior stripArea ↔ _
  rw [ho.interior_eq]; rfl

theorem exp_mem {z : ℂ} (hz : z ∈ points quantumStrip) : Complex.exp z ∈ QuantumZipper.H :=
  S06P9.conf_exp.maps hz

theorem log_mem {z : ℂ} (hz : z ∈ QuantumZipper.H) : Complex.log z ∈ points quantumStrip :=
  S06P9.conf_log.maps hz

theorem log_exp {z : ℂ} (hz : z ∈ points quantumStrip) : Complex.log (Complex.exp z) = z :=
  Complex.log_exp (by linarith [(mem_strip.1 hz).1, Real.pi_pos]) (mem_strip.1 hz).2.le

theorem exp_log {z : ℂ} (hz : z ∈ QuantumZipper.H) : Complex.exp (Complex.log z) = z :=
  Complex.exp_log fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this

variable {g : Geometry}

theorem inv_mem (hg : Gen g) (s : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    fwdMapInv (drv g) s z ∈ dom g s :=
  Lib.N5_4Fin.fwdMapInv_mem hg.drv_cont hg.drv_zero s.coe_nonneg hz

theorem tc_exp (hg : Gen g) (s : ℝ≥0) {u : ℂ} (hu : u ∈ points quantumStrip) :
    Complex.exp (tc g s u) = fwdMapInv (drv g) s (Complex.exp u) :=
  exp_log (inv_mem hg s (exp_mem hu)).1

theorem strip_target (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) :
    stripDomain (targetComponent (fieldParent h) g s) =
      {u | u ∈ points quantumStrip ∧ Complex.exp u ∈ dom g s} := by
  ext u
  unfold stripDomain
  rw [target_eq h hg]
  constructor
  · rintro ⟨⟨z, hz, he⟩, hu⟩
    refine ⟨hu, ?_⟩
    have : z = Complex.exp u := cayley_bij.injOn hz.1 (exp_mem hu) he
    rwa [← this]
  · rintro ⟨hu, he⟩
    exact ⟨⟨_, he, rfl⟩, hu⟩

theorem tc_diff (hg : Gen g) (s : ℝ≥0) : DifferentiableOn ℂ (tc g s) (points quantumStrip) := by
  have h1 := QuantumZipper.RS.differentiableOn_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg
  exact S06P9.conf_log.diff.comp (h1.comp S06P9.conf_exp.diff fun z hz => exp_mem hz)
    fun z hz => (inv_mem hg s (exp_mem hz)).1

theorem tc_bij (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) : BijOn (tc g s) (points quantumStrip)
    (stripDomain (targetComponent (fieldParent h) g s)) := by
  rw [strip_target h hg]
  refine ⟨fun u hu => ⟨log_mem (inv_mem hg s (exp_mem hu)).1, ?_⟩, fun u hu v hv e => ?_,
    fun w hw => ?_⟩
  · rw [tc_exp hg s hu]; exact inv_mem hg s (exp_mem hu)
  · have e1 := congrArg Complex.exp e
    rw [tc_exp hg s hu, tc_exp hg s hv] at e1
    have e2 := QuantumZipper.RS.injOn_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg (exp_mem hu)
      (exp_mem hv) e1
    exact S06P9.conf_exp.inj hu hv e2
  · have h1 : fwdMap (drv g) s (Complex.exp w) ∈ QuantumZipper.H :=
      QuantumZipper.FwdHolo.mapsTo_fwdMap hg.drv_cont s.coe_nonneg hw.2
    refine ⟨Complex.log (fwdMap (drv g) s (Complex.exp w)), log_mem h1, ?_⟩
    unfold tc
    rw [exp_log h1, Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg hw.2, log_exp hw.1]

/-- **The chart near the right end**: a holomorphic extension over the edges, with
the exponential error. -/
theorem tc_tail (hg : Gen g) (s : ℝ≥0) : ∃ (E : ℂ → ℂ) (R C : ℝ), 0 ≤ C ∧
    DifferentiableOn ℂ E {z | R < z.re} ∧ (∀ z : ℂ, R < z.re → ‖E z‖ ≤ C * Real.exp (-z.re)) ∧
    ∀ z ∈ points quantumStrip, R < z.re → tc g s z = z + E z := by
  obtain ⟨Ψ, ρ, C, -, hd, he, hb⟩ := far_extension hg.drv_cont hg.drv_zero s.coe_nonneg
  obtain ⟨R, C', hC', h1, h2, h3⟩ := log_error hd hb
  refine ⟨_, R, C', hC', h1, h2, fun z hz hR => ?_⟩
  obtain ⟨hne, hq⟩ := h3 z hR
  have hH := inv_mem hg s (exp_mem hz)
  have hv : fwdMapInv (drv g) s (Complex.exp z) = Ψ (Complex.exp z) := (he (exp_mem hz)).symm
  unfold tc
  rw [hv] at hH ⊢
  set q := Ψ (Complex.exp z) / Complex.exp z with hqd
  have hq0 : q ≠ 0 := div_ne_zero hne (Complex.exp_ne_zero z)
  have hqre : 0 < q.re := by
    have h4 := (Complex.abs_re_le_norm _).trans hq
    rw [Complex.sub_re, Complex.one_re] at h4
    linarith [(abs_le.1 h4).1]
  have hexp : Complex.exp (z + Complex.log q) = Ψ (Complex.exp z) := by
    rw [Complex.exp_add, Complex.exp_log hq0, hqd]; field_simp
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hqre)
  have him : (Complex.log q).im = q.arg := Complex.log_im q
  have hzs := mem_strip.1 hz
  have hls := mem_strip.1 (log_mem hH.1)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((Complex.exp_log hne).trans hexp.symm)
  have him2 := congrArg Complex.im hn
  simp only [Complex.add_im, him, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at him2
  have ha := abs_lt.1 harg
  have hn0 : n = 0 := by
    have hp := Real.pi_pos
    have h5 : (n : ℝ) < 1 := by
      by_contra hc
      have : 1 * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) := by gcongr; exact not_lt.1 hc
      nlinarith
    have h6 : (-1 : ℝ) < n := by
      by_contra hc
      have : (n : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) := by gcongr; exact not_lt.1 hc
      nlinarith
    have h7 : n < 1 := by exact_mod_cast h5
    have h8 : -1 < n := by exact_mod_cast h6
    omega
  rw [hn, hn0]; simp

theorem tc_limit (hg : Gen g) (s : ℝ≥0) :
    ∀ ε > 0, ∃ R : ℝ, ∀ u ∈ points quantumStrip, R < u.re → ‖tc g s u - u‖ < ε := by
  obtain ⟨E, R, C, hC, -, hb, he⟩ := tc_tail hg s
  intro ε hε
  have h1 : Tendsto (fun x : ℝ => C * Real.exp (-x)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  rw [mul_zero] at h1
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (h1.eventually_lt_const hε)
  refine ⟨max R R', fun u hu hR => ?_⟩
  have h2 := (le_max_left R R').trans_lt hR
  rw [he u hu h2, add_sub_cancel_left]
  exact (hb u h2).trans_lt (hR' _ ((le_max_right R R').trans hR.le))

theorem tc_tailChart (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) :
    TailChart (targetComponent (fieldParent h) g s) (tc g s) :=
  ⟨tc_diff hg s, tc_bij h hg s, tc_limit hg s⟩

theorem tip_eq (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) {y : ℝ} (hy : 0 < y) :
    tipApproach (fieldParent h) g s y =
      S04.cayley (fwdMapInv (drv g) s ((y : ℂ) * Complex.I)) :=
  chart_half h (le_of_lt (inv_mem hg s (show 0 < ((y : ℂ) * Complex.I).im by simpa using hy)).1)

theorem tc_tip (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) :
    TipEnd (fieldParent h) g s (tc g s) := by
  intro R
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos R)] with y hy
  have hH : (y : ℂ) * Complex.I ∈ QuantumZipper.H := show 0 < ((y : ℂ) * Complex.I).im by
    simpa using hy.1
  refine ⟨Complex.log ((y : ℂ) * Complex.I), log_mem hH, ?_, ?_⟩
  · rw [Complex.log_re, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hy.1.le]
    exact (Real.log_lt_iff_lt_exp hy.1).2 hy.2
  · unfold S04.compactify
    rw [tc_exp hg s (log_mem hH), exp_log hH, tip_eq h hg s hy.1]

end CriticalFK.P106
