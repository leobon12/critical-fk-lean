import CriticalFK.P324Bridge
import CriticalFK.S15DefsGeometry
import CriticalFK.P30Clock

/-! P571: a rectifiable curve has a straight tangent at almost every point of its arclength; near such a point it
makes a directional passage at every small scale, for one rational axis. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

/-- Lengths of the initial pieces. -/
def len (γ : Curve ℂ) (t : Time) : ℝ := (eVariationOn γ (Icc ⟨0, by norm_num⟩ t)).toReal

section
variable {γ : Curve ℂ} (hγ : eVariationOn γ univ < ∞)
include hγ

theorem var_ne_top (s : Set Time) : eVariationOn γ s ≠ ∞ :=
  ((eVariationOn.mono γ (subset_univ s)).trans_lt hγ).ne

theorem len_add {s t : Time} (h : s ≤ t) :
    len γ t = len γ s + (eVariationOn γ (Icc s t)).toReal := by
  have h1 := eVariationOn.Icc_add_Icc γ (s := univ) (a := (⟨0, by norm_num⟩ : Time)) s.2.1 h
    (mem_univ s)
  simp only [univ_inter] at h1
  rw [len, len, ← ENNReal.toReal_add (var_ne_top hγ _) (var_ne_top hγ _), h1]

theorem dist_le_len {s t : Time} (h : s ≤ t) : dist (γ s) (γ t) ≤ len γ t - len γ s := by
  rw [len_add hγ h, add_sub_cancel_left, dist_edist]
  exact ENNReal.toReal_mono (var_ne_top hγ _)
    (eVariationOn.edist_le γ (left_mem_Icc.2 h) (right_mem_Icc.2 h))

theorem len_continuous : Continuous (len γ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hb : BoundedVariationOn γ univ := hγ.ne
  have h1 := hb.tendsto_eVariationOn_Icc_zero_left (x := x) γ.continuous.continuousWithinAt
  have h2 := hb.tendsto_eVariationOn_Icc_zero_right (x := x) γ.continuous.continuousWithinAt
  simp only [univ_inter, nhdsWithin_univ] at h1 h2
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2)
  simp only [ENNReal.toReal_zero, add_zero] at h3
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h3)
  rcases le_total y x with h | h
  · have := len_add hγ h
    rw [Real.dist_eq, this, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · have := len_add hγ h
    rw [Real.dist_eq, this, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- A rectifiable curve is a Lipschitz curve after an increasing change of the clock. -/
theorem lipschitz_clock : ∃ (Φ : Time ≃ₜ Time) (f : ℝ → ℂ) (K : ℝ≥0), StrictMono Φ ∧
    LipschitzWith K f ∧ ∀ t, γ t = f (Φ t) := by
  set o : Time := ⟨1, by norm_num⟩
  set z : Time := ⟨0, by norm_num⟩
  have hz : len γ z = 0 := by
    rw [len, eVariationOn.subsingleton γ (by rw [Icc_self]; exact subsingleton_singleton)]; rfl
  have hmono : Monotone (len γ) := fun s t h => by
    rw [len_add hγ h]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hL0 : 0 ≤ len γ o := ENNReal.toReal_nonneg
  have hL : 0 < 1 + len γ o := by linarith
  let φ : Time → Time := fun t => ⟨((t : ℝ) + len γ t) / (1 + len γ o),
    div_nonneg (add_nonneg t.2.1 ENNReal.toReal_nonneg) hL.le,
    (div_le_one hL).2 (add_le_add t.2.2 (hmono t.2.2))⟩
  have hφ : StrictMono φ := fun s t h => by
    refine Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right ?_ hL)
    exact add_lt_add_of_lt_of_le h (hmono h.le)
  have hφc : Continuous φ :=
    ((continuous_subtype_val.add (len_continuous hγ)).div_const _).subtype_mk _
  have hφs : Function.Surjective φ := by
    intro y
    have h0 : φ z = z := Subtype.ext (by change ((0 : ℝ) + len γ z) / _ = 0; rw [hz]; simp)
    have h1 : φ o = o := Subtype.ext (by change ((1 : ℝ) + len γ o) / _ = 1; exact div_self hL.ne')
    have := intermediate_value_univ z o hφc
    exact this ⟨by rw [h0]; exact y.2.1, by rw [h1]; exact y.2.2⟩
  let Φ : Time ≃ₜ Time := (hφ.orderIsoOfSurjective φ hφs).toHomeomorph
  have hΦ : ∀ t, Φ t = φ t := fun _ => rfl
  refine ⟨Φ, fun r => γ (Φ.symm (projIcc 0 1 zero_le_one r)), ⟨1 + len γ o, hL.le⟩, hφ, ?_, ?_⟩
  · have key : ∀ s t : Time, s ≤ t → dist (γ s) (γ t) ≤ (1 + len γ o) * dist (Φ s) (Φ t) := by
      intro s t h
      refine (dist_le_len hγ h).trans ?_
      rw [Subtype.dist_eq, hΦ, hΦ, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (show ((φ s : Time) : ℝ) ≤ φ t from hφ.monotone h))]
      change _ ≤ (1 + len γ o) * (((t : ℝ) + len γ t) / (1 + len γ o) -
        ((s : ℝ) + len γ s) / (1 + len γ o))
      rw [← sub_div, mul_div_cancel₀ _ hL.ne']
      have : (s : ℝ) ≤ t := h
      linarith
    have key' : ∀ s t : Time, dist (γ s) (γ t) ≤ (1 + len γ o) * dist (Φ s) (Φ t) := fun s t => by
      rcases le_total s t with h | h
      · exact key s t h
      · rw [dist_comm (γ s), dist_comm (Φ s)]; exact key t s h
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (key' _ _).trans ?_
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    simpa using (LipschitzWith.projIcc zero_le_one).dist_le_mul x y
  · intro t
    simp only [projIcc_val, Φ.symm_apply_apply]

/-- A set of positive arclength contains a point where the curve has a nonzero derivative. -/
theorem tangent_point {S : Set ℂ} (hS : MeasurableSet S) (h : arcMeasure γ S ≠ 0) :
    ∃ (Φ : Time ≃ₜ Time) (f : ℝ → ℂ) (u : ℝ) (v : ℂ), StrictMono Φ ∧ (∀ t, γ t = f (Φ t)) ∧
      u ∈ Ioo (0 : ℝ) 1 ∧ v ≠ 0 ∧ HasDerivAt f v u ∧ f u ∈ S := by
  obtain ⟨Φ, f, K, hΦ, hf, hγf⟩ := lipschitz_clock hγ
  let η : Curve ℂ := ⟨fun t => f t, hf.continuous.comp continuous_subtype_val⟩
  have h1 : arcMeasure γ = arcMeasure η := by
    have e : γ = η.comp (⟨Φ, Φ.continuous⟩ : C(Time, Time)) := by ext1 t; exact hγf t
    rw [e]; exact arcMeasure_comp_eq η _ Φ.surjective (Or.inl hΦ.monotone)
  rw [h1, P324.arcMeasure_eq hf η fun _ => rfl, P324.speed_apply hf hS] at h
  by_contra hno
  apply h
  have hE : MeasurableSet (f ⁻¹' S ∩ Icc 0 1) :=
    (hf.continuous.measurable hS).inter measurableSet_Icc
  rw [← lintegral_indicator hE]
  have hae : (f ⁻¹' S ∩ Icc 0 1).indicator (fun t => ‖deriv f t‖ₑ) =ᵐ[volume] fun _ => 0 := by
    have h2 : ∀ᵐ t : ℝ, t ∉ ({0, 1} : Set ℝ) :=
      (Set.toFinite ({0, 1} : Set ℝ)).countable.ae_notMem volume
    filter_upwards [h2] with t ht
    by_cases hm : t ∈ f ⁻¹' S ∩ Icc 0 1
    · rw [indicator_of_mem hm]
      by_contra hd
      have hd' : deriv f t ≠ 0 := fun e => hd (by simp [e])
      have hdiff : DifferentiableAt ℝ f t := by
        by_contra hnd; exact hd' (deriv_zero_of_not_differentiableAt hnd)
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      exact hno ⟨Φ, f, t, deriv f t, hΦ, hγf, ⟨lt_of_le_of_ne hm.2.1 (Ne.symm ht.1),
        lt_of_le_of_ne hm.2.2 ht.2⟩, hd', hdiff.hasDerivAt, hm.1⟩
    · rw [indicator_of_notMem hm]
  rw [lintegral_congr_ae hae, lintegral_zero]

end

/-- The coordinate along and across an axis. -/
def coord (θ : ℝ) (x w : ℂ) : ℂ := Complex.exp (-θ * Complex.I) * (w - x)

theorem exists_axis {v : ℂ} (hv : v ≠ 0) : ∃ q : ℚ,
    |(Complex.exp (-((q : ℝ) : ℂ) * Complex.I) * v).im| ≤ ‖v‖ / 100 ∧
    99 / 100 * ‖v‖ ≤ (Complex.exp (-((q : ℝ) : ℂ) * Complex.I) * v).re := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v.arg - 1 / 100 < v.arg by linarith)
  refine ⟨q, ?_⟩
  set δ := v.arg - q
  have hδ : 0 < δ ∧ δ < 1 / 100 := ⟨by simp only [δ]; linarith, by simp only [δ]; linarith⟩
  have e : Complex.exp (-((q : ℝ) : ℂ) * Complex.I) * v = (‖v‖ : ℂ) * Complex.exp (δ * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; simp only [δ]; push_cast; ring
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [e, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  constructor
  · rw [abs_mul, abs_of_pos hn]
    have h1 : |Real.sin δ| ≤ 1 / 100 := (Real.abs_sin_le_abs).trans (by
      rw [abs_of_pos hδ.1]; exact hδ.2.le)
    nlinarith
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h2 : 99 / 100 ≤ Real.cos δ := by nlinarith [hδ.1, hδ.2]
    have := mul_le_mul_of_nonneg_left h2 hn.le
    linarith

/-- **Directional passages near a tangent.** -/
theorem passage {γ : Curve ℂ} {Φ : Time ≃ₜ Time} {f : ℝ → ℂ} {u : ℝ} {v : ℂ} (hΦ : StrictMono Φ)
    (hγ : ∀ t, γ t = f (Φ t)) (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ≠ 0) (hd : HasDerivAt f v u) :
    ∃ q : ℚ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∃ t₁ t₂ : Time, t₁ < t₂ ∧
      (∀ t ∈ Icc t₁ t₂, |(coord (q : ℝ) (f u) (γ t)).im| < s / 4 ∧
        |(coord (q : ℝ) (f u) (γ t)).re| < 3 * s) ∧
      (coord (q : ℝ) (f u) (γ t₁)).re < -s ∧ s < (coord (q : ℝ) (f u) (γ t₂)).re := by
  obtain ⟨q, hq1, hq2⟩ := exists_axis hv
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def (c := ‖v‖ / 100) (by positivity)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  set m := min ε (min u (1 - u))
  have hm : 0 < m := lt_min hε (lt_min hu.1 (by linarith [hu.2]))
  refine ⟨q, ‖v‖ * m / 2, by positivity, fun s hs hs' => ?_⟩
  set h := 3 * s / (2 * ‖v‖) with hh
  have hpos : 0 < h := by positivity
  have hhv : h * ‖v‖ = 3 / 2 * s := by rw [hh]; field_simp
  have hlt : h < m := by
    rw [hh, div_lt_iff₀ (by positivity)]
    nlinarith
  have hm1 : m ≤ ε := min_le_left _ _
  have hm2 : m ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ 1 - u := (min_le_right _ _).trans (min_le_right _ _)
  set w := Complex.exp (-((q : ℝ) : ℂ) * Complex.I) * v with hw
  have hwn : ‖w‖ = ‖v‖ := by
    rw [hw, norm_mul, show -((q : ℝ) : ℂ) * Complex.I = ((-(q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hwre : w.re ≤ ‖v‖ := hwn ▸ (le_abs_self _).trans (Complex.abs_re_le_norm w)
  -- the coordinate at the time u + τ
  have key : ∀ τ : ℝ, |τ| ≤ h → |(coord (q : ℝ) (f u) (f (u + τ))).im - τ * w.im| ≤ 3 / 200 * s ∧
      |(coord (q : ℝ) (f u) (f (u + τ))).re - τ * w.re| ≤ 3 / 200 * s := by
    intro τ hτ
    have h2 : ‖f (u + τ) - f u - τ • v‖ ≤ ‖v‖ / 100 * ‖τ‖ :=
      hb (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    have h3 : coord (q : ℝ) (f u) (f (u + τ)) - (τ : ℂ) * w =
        Complex.exp (-((q : ℝ) : ℂ) * Complex.I) * (f (u + τ) - f u - τ • v) := by
      rw [coord, hw, Complex.real_smul]; ring
    have h4 : ‖coord (q : ℝ) (f u) (f (u + τ)) - (τ : ℂ) * w‖ ≤ 3 / 200 * s := by
      rw [h3, norm_mul, show -((q : ℝ) : ℂ) * Complex.I = ((-(q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      refine h2.trans ?_
      rw [Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left hτ hn.le
      linarith
    have h5 := (Complex.abs_im_le_norm _).trans h4
    have h6 := (Complex.abs_re_le_norm _).trans h4
    simp only [Complex.sub_im, Complex.sub_re, Complex.im_ofReal_mul, Complex.re_ofReal_mul] at h5 h6
    exact ⟨h5, h6⟩
  obtain ⟨t₁, ht₁⟩ := Φ.surjective ⟨u - h, by linarith, by linarith⟩
  obtain ⟨t₂, ht₂⟩ := Φ.surjective ⟨u + h, by linarith [hu.1], by linarith⟩
  have e₁ : γ t₁ = f (u + -h) := by rw [hγ, ht₁, ← sub_eq_add_neg]
  have e₂ : γ t₂ = f (u + h) := by rw [hγ, ht₂]
  have hwp : 99 / 100 * (3 / 2 * s) ≤ h * w.re := by
    have := mul_le_mul_of_nonneg_left hq2 hpos.le
    nlinarith
  refine ⟨t₁, t₂, ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [← hΦ.lt_iff_lt, ht₁, ht₂]
    exact Subtype.mk_lt_mk.2 (by linarith)
  · set τ := ((Φ t : Time) : ℝ) - u
    have hτ : |τ| ≤ h := by
      have h7 : (Φ t₁ : ℝ) ≤ Φ t := hΦ.monotone ht.1
      have h8 : (Φ t : ℝ) ≤ Φ t₂ := hΦ.monotone ht.2
      rw [ht₁] at h7; rw [ht₂] at h8
      simp only at h7 h8
      rw [abs_le]; constructor <;> simp only [τ] <;> linarith
    have e : γ t = f (u + τ) := by rw [hγ]; congr 1; simp only [τ]; ring
    obtain ⟨k1, k2⟩ := key τ hτ
    rw [e]
    have k3 : |τ * w.im| ≤ h * (‖v‖ / 100) := by
      rw [abs_mul]; exact mul_le_mul hτ hq1 (abs_nonneg _) hpos.le
    have k4 : |τ * w.re| ≤ h * ‖v‖ := by
      rw [abs_mul]
      refine mul_le_mul hτ ?_ (abs_nonneg _) hpos.le
      exact hwn ▸ Complex.abs_re_le_norm w
    rw [abs_le] at k1 k2 k3 k4
    constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  · obtain ⟨-, k2⟩ := key (-h) (by rw [abs_neg, abs_of_pos hpos])
    rw [e₁]; rw [abs_le] at k2; linarith [k2.1, k2.2]
  · obtain ⟨-, k2⟩ := key h (by rw [abs_of_pos hpos])
    rw [e₂]; rw [abs_le] at k2; linarith [k2.1, k2.2]

end CriticalFK.P571

#print axioms CriticalFK.P571.tangent_point
#print axioms CriticalFK.P571.passage
