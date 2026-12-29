import CriticalFK.P202Measurable
import CriticalFK.P202Green
import IGBlueprint.Lib.N27_3K1Fib

/-! P202: the probability that a two-valued set comes near a point, from the characteristic function alone. For
the bump `φ` of size `r` with total mass `t`, both sides of the identity are compared: the variance of the whole
field is `t² log (R / r)`, and the conditional variance is bounded when the set comes near. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem cis_eq (u : ℝ) : cis u = Complex.exp ((u : ℂ) * Complex.I) := rfl

theorem re_shift (m v s : ℝ) : (cis (-s) * charGaussian m v).re = Real.exp (-(v / 2)) * Real.cos (m - s) := by
  unfold cis charGaussian
  rw [← Complex.exp_add, show ((-s : ℝ) : ℂ) * Complex.I + (Complex.I * (m : ℂ) - (v : ℂ) / 2) =
    ((-(v / 2) : ℝ) : ℂ) + ((m - s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem locInt_const (c : ℝ) (s : Set ℂ) : LocallyIntegrableOn (fun _ : ℂ => c) s :=
  (locallyIntegrable_const c).locallyIntegrableOn s

theorem isProbability_gff {U : Window} (hU : ZBAdmissible U) (c : ℝ) : IsProbabilityMeasure (gffLaw U fun _ => c) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw hU (locInt_const c _)

theorem gff_char_const {U : Window} (hU : ZBAdmissible U) (c : ℝ) (φ : Test U) :
    ∫ h, cis (h φ) ∂gffLaw U (fun _ => c) = charGaussian (c * ∫ z, φ z) (greenCov (points U) φ φ) := by
  have h := Lib.N26_1Fin.gff_char hU (Lib.N25_2.gff_gffLaw hU (locInt_const c _)) φ
  simp only [id, integral_const_mul] at h
  exact h

theorem embed_z (V : Window) (A : Layer) : Measurable fun z : ℂ => (((V, A), z) : (Window × Layer) × ℂ) :=
  Measurable.prodMk (f := fun _ : ℂ => (V, A)) (g := fun z : ℂ => z) measurable_const measurable_id

theorem measurable_layerMean_z (V : Window) (A : Layer) : Measurable fun z : ℂ => layerMean V A z := by
  have h := embed_z V A
  have h2 := measurable_layerMean
  generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
  have e : (fun z : ℂ => layerMean V A z) = fun z => g ((V, A), z) := by rw [← hg]
  rw [e]
  exact h2.comp h

/-- The mean against a test, compared with the constant. -/
theorem abs_mean_sub_le {U : Window} {A : Layer} {c a b m t : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) (hv : volume (A.trace ∩ points U) = 0)
    {φ : Test U} (h0 : ∀ z, 0 ≤ φ z) (hI : ∫ z, φ z = t) :
    |(∫ z, layerMean U A z * φ z) - c * t| ≤ m * t := by
  have hm : 0 ≤ m := (abs_nonneg a).trans ha
  have hφi : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hae : ∀ᵐ z ∂volume, ‖(layerMean U A z - c) * φ z‖ ≤ m * φ z := by
    have h1 : ∀ᵐ z ∂volume, z ∉ A.trace ∩ points U := measure_eq_zero_iff_ae_notMem.1 hv
    filter_upwards [h1] with z hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    by_cases hz0 : φ z = 0
    · rw [hz0, mul_zero, mul_zero]
    · have hzU : z ∈ points U := φ.tsupport_subset (subset_tsupport _ hz0)
      exact mul_le_mul_of_nonneg_right (abs_layerMean_sub_le ha hb hl ⟨hzU, fun h => hz ⟨h, hzU⟩⟩) (h0 z)
  have hmeas : AEStronglyMeasurable (fun z => (layerMean U A z - c) * φ z) volume :=
    (((measurable_layerMean_z U A).sub_const c).mul φ.continuous.measurable).aestronglyMeasurable
  have hi : Integrable fun z => (layerMean U A z - c) * φ z := (hφi.const_mul m).mono' hmeas hae
  have e : (∫ z, layerMean U A z * φ z) - c * t = ∫ z, (layerMean U A z - c) * φ z := by
    rw [← hI, ← integral_const_mul]
    have hj : Integrable fun z => layerMean U A z * φ z := by
      refine (hi.add (hφi.const_mul c)).congr (ae_of_all _ fun z => ?_)
      show (layerMean U A z - c) * φ z + c * φ z = _
      ring
    rw [← integral_sub hj (hφi.const_mul c)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (layerMean U A z - c) * φ z
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hφi.const_mul m) hae).trans (le_of_eq ?_)
  rw [integral_const_mul, hI]

/-- **One layer.** If the conditional variance of a test is at most `v` on an event and the variance is at least
`g`, the event has probability at most `2 exp (v / 2) exp (- g / 2)`. -/
theorem coupling_event_le {U : Window} (hU : ZBAdmissible U) {c a b m : ℝ} (hm : 0 < m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P) (φ : Test U) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφI : ∫ w, φ w = 1 / m) {E : Set (Fld U × Layer)} {v g₀ : ℝ} (hg₀ : g₀ ≤ greenCov (points U) φ φ)
    (hE : ∀ x, ValidLayer U x.2 → IsConnected (x.2.trace ∪ (points U)ᶜ) → x ∈ E →
      greenCov (points U \ x.2.trace) φ φ ≤ v) :
    P.real E ≤ 2 * Real.exp (v / 2) * Real.exp (-(g₀ / 2)) := by
  obtain ⟨hprob, hfst, hae, hchar⟩ := hP
  set t : ℝ := 1 / m with ht
  set G := greenCov (points U) φ φ with hG
  let M : Fld U × Layer → ℝ := fun x => ∫ w, layerMean U x.2 w * φ w
  let V : Fld U × Layer → ℝ := fun x => greenCov (points U \ x.2.trace) φ φ
  -- the identity
  have h1 : ∫ x, charGaussian (M x) (V x) ∂P = charGaussian (c * t) G := by
    have h := hchar univ MeasurableSet.univ φ
    simp only [preimage_univ, Measure.restrict_univ] at h
    rw [← h, ← hφI, hG, ← gff_char_const hU c φ, ← hfst]
    exact (integral_map measurable_fst.aemeasurable
      (Lib.N27_1Fin.cis_cont.comp_aestronglyMeasurable
        (measurable_distOn_apply φ).aestronglyMeasurable)).symm
  have hcne : charGaussian (c * t) G ≠ 0 := Complex.exp_ne_zero _
  have hi : Integrable (fun x => charGaussian (M x) (V x)) P := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact hcne h1.symm
  let g : Fld U × Layer → ℝ := fun x => Real.exp (-(V x / 2)) * Real.cos (M x - c * t)
  have hge : ∀ x, (cis (-(c * t)) * charGaussian (M x) (V x)).re = g x := fun x => re_shift _ _ _
  have hgi : Integrable g P := by
    have := (hi.const_mul (cis (-(c * t)))).re
    refine this.congr (ae_of_all _ fun x => ?_)
    exact hge x
  have h2 : ∫ x, g x ∂P = Real.exp (-(G / 2)) := by
    have e1 : ∫ x, g x ∂P = (∫ x, cis (-(c * t)) * charGaussian (M x) (V x) ∂P).re := by
      have h := (Complex.reCLM.integral_comp_comm (hi.const_mul (cis (-(c * t)))))
      refine Eq.trans ?_ h
      exact integral_congr_ae (ae_of_all _ fun x => (hge x).symm)
    rw [e1, integral_const_mul, h1, re_shift, sub_self, Real.cos_zero, mul_one]
  have hcos : ∀ᵐ x ∂P, 1 / 2 ≤ Real.cos (M x - c * t) := by
    filter_upwards [hae] with x hx
    have h := abs_mean_sub_le ha hb hx.2.2.2 hx.2.1 hφ0 hφI
    rw [ht, mul_one_div_cancel hm.ne'] at h
    have h3 : |M x - c * t| ≤ Real.pi / 3 := by
      have : (3 : ℝ) < Real.pi := Real.pi_gt_three
      exact h.trans (by linarith)
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
  have hg0 : 0 ≤ᵐ[P] g := by
    filter_upwards [hcos] with x hx
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  set ε := Real.exp (-(v / 2)) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hsub : ∀ᵐ x ∂P, x ∈ E → ε ≤ g x := by
    filter_upwards [hae, hcos] with x hx hc hhit
    have hcov : V x ≤ v := hE x hx.1 hx.2.2.1 hhit
    have h4 : Real.exp (-(v / 2)) ≤ Real.exp (-(V x / 2)) := Real.exp_le_exp.2 (by linarith)
    calc ε = Real.exp (-(v / 2)) * (1 / 2) := by rw [hε]; ring
      _ ≤ g x := mul_le_mul h4 hc (by norm_num) (Real.exp_pos _).le
  have h5 := mul_meas_ge_le_integral_of_nonneg hg0 hgi ε
  rw [h2] at h5
  have h6 : P.real E ≤ P.real {x | ε ≤ g x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have h7 : Real.exp (-(G / 2)) ≤ Real.exp (-(g₀ / 2)) := Real.exp_le_exp.2 (by linarith)
  have h8 : P.real {x | ε ≤ g x} ≤ Real.exp (-(g₀ / 2)) / ε := by
    rw [le_div_iff₀ hε0, mul_comm]; exact h5.trans h7
  refine (h6.trans h8).trans (le_of_eq ?_)
  rw [hε, Real.exp_neg (v / 2)]
  have hpos := Real.exp_pos (v / 2)
  field_simp

/-- **One layer near a point.** -/
theorem coupling_hit_le {U : Window} (hU : ZBAdmissible U) {c a b m : ℝ} (hm : 0 < m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P) {z : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 4 * r < R)
    (hB : closedBall z R ⊆ points U) (hne : points U ≠ univ) :
    P.real {x | (x.2.trace ∩ ball z (r / 2)).Nonempty} ≤
      2 * Real.exp (upC / (2 * m ^ 2)) * Real.exp (-(Real.log (R / (4 * r)) / (128 * m ^ 2))) := by
  set t : ℝ := 1 / m with ht
  have ht0 : 0 < t := by positivity
  have hB2 : closedBall z (2 * r) ⊆ (U : Set ℂ) := (closedBall_subset_closedBall (by linarith)).trans hB
  have h := coupling_event_le hU hm ha hb hP (bump z r hr hB2 t)
    (fun w => mul_nonneg ht0.le (Lib.N30_2AnnulusBumps.annulusBump_nonneg z r hr hB2 w)) (integral_bump hr hB2 t)
    (E := {x | (x.2.trace ∩ ball z (r / 2)).Nonempty}) (v := t ^ 2 * upC) (le_cov hr hB2 t hU hR hB)
    fun x _ hc hhit => ?_
  · refine h.trans (le_of_eq ?_)
    congr 3
    · rw [ht]; field_simp
    · rw [ht]; field_simp; ring
  · have hA : IsOpen (points U \ x.2.trace) := U.isOpen.sdiff x.2.closed.isClosed
    refine cov_le_of_hit (A := ⟨points U \ x.2.trace, hA⟩) (K := x.2.trace ∪ (points U)ᶜ) hr hB2 t hU
      (fun w hw => hw.1) ?_ hc.isPreconnected ?_ ?_
    · rintro w (hw | hw) h
      exacts [h.2 hw, hw h.1]
    · obtain ⟨w, hw, hwb⟩ := hhit
      exact ⟨w, Or.inl hw, (mem_ball.1 hwb).le⟩
    · obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 hne
      refine ⟨w, Or.inr hw, ?_⟩
      by_contra h
      exact hw (hB2 (mem_closedBall.2 (not_le.1 h).le))

end CriticalFK.P202
