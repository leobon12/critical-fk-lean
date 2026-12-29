import CriticalFK.P130Field
import MoT.S03F2C
import MoT.S03F3M
import QuantumZipper.Proofs.GFF.K3.HalfDiscTV

/-! P155, part 5: a Laplacian of a test of a small ball, with zero vertical means, is orthogonal to the lateral
field outside the ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT Laplacian
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

theorem ker_latH : S03F1.Ker hWin latH := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · have h : S03F1.kerH z w = S03F1.kerH w z := S03F1.kerH_symm z w
    unfold S03F1.kerH at h
    unfold latH
    rw [h, max_comm]
  · have h1 := (S03F1.ker_kerH hWin).int φ ψ
    have hc : ContinuousOn (fun p : ℂ × ℂ => 2 * Real.log (max ‖p.1‖ ‖p.2‖) * φ p.1 * ψ p.2) (tsupport φ ×ˢ tsupport ψ) := by
      refine ((continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun p hp => ?_)).mul
        (φ.contDiff.continuous.comp continuous_fst).continuousOn).mul (ψ.contDiff.continuous.comp continuous_snd).continuousOn
      have h0 : p.1 ≠ 0 := (S03F3.half_ne (φ.tsupport_subset hp.1) (φ.tsupport_subset hp.1)).1
      exact (lt_of_lt_of_le (norm_pos_iff.2 h0) (le_max_left _ _)).ne'
    have h2 : Integrable (fun p : ℂ × ℂ => 2 * Real.log (max ‖p.1‖ ‖p.2‖) * φ p.1 * ψ p.2) (volume.prod volume) := by
      refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1
        (hc.integrableOn_compact (φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact))
      have hp' : 2 * Real.log (max ‖p.1‖ ‖p.2‖) * φ p.1 * ψ p.2 ≠ 0 := hp
      exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp')), subset_tsupport _ (right_ne_zero_of_mul hp')⟩
    refine (h1.add h2).congr (ae_of_all _ fun p => ?_)
    show S03F1.kerH p.1 p.2 * φ p.1 * ψ p.2 + _ = latH p.1 p.2 * φ p.1 * ψ p.2
    unfold S03F1.kerH latH; ring

/-- Functions of the real part do not see functions of zero vertical means. -/
theorem re_pair {k : ℝ → ℝ} (hk : Continuous k) {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, ∫ y : ℝ, f (x + (y : ℂ) * Complex.I) = 0) : ∫ z, k z.re * f z = 0 := by
  have hi : Integrable fun z : ℂ => k z.re * f z :=
    ((hk.comp Complex.continuous_re).mul hf).integrable_of_hasCompactSupport hc.mul_left
  have e := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (fun z : ℂ => k z.re * f z)
  rw [← e]
  have hi' : Integrable (fun p : ℝ × ℝ => (fun z : ℂ => k z.re * f z) (Complex.measurableEquivRealProd.symm p)) (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod, integral_prod _ hi']
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  show ∫ y : ℝ, k _ * f _ = 0
  have e2 : ∀ y : ℝ, Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := fun y => by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  simp only [e2]
  have e3 : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun y => by simp
  simp only [e3, integral_const_mul, h0, mul_zero]

/-- **The potential vanishes outside the ball.** -/
theorem pot_zero {z₀ : ℂ} {ρ : ℝ} (hS : Metric.ball z₀ ρ ⊆ points quantumStrip) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Metric.ball z₀ ρ) (h0 : ∀ x : ℝ, ∫ y : ℝ, Δ f (x + (y : ℂ) * Complex.I) = 0)
    {w : ℂ} (hw : w ∈ points quantumStrip) (hwb : w ∉ Metric.ball z₀ ρ) :
    ∫ z, latH (Complex.exp w) (Complex.exp z) * Δ f z = 0 := by
  have f2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast)
  have dc := QuantumZipper.K3.hasCompactSupport_laplacian_K3 hc
  have dC := QuantumZipper.K3.continuous_laplacian_K3 f2
  have hexp := S06O2.conf_exp
  have him : ∀ {z : ℂ}, z ∈ points quantumStrip → 0 < (Complex.exp z).im := fun hz => hexp.maps hz
  have H1 : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖Complex.exp w - Complex.exp z‖) (Metric.ball z₀ ρ) := fun z hz => by
    refine AnalyticAt.harmonicAt_log_norm (f := fun z => Complex.exp w - Complex.exp z) (by fun_prop) (sub_ne_zero.2 fun h => ?_)
    exact hwb (by rw [hexp.inj hw (hS hz) h]; exact hz)
  have H2 : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖star (Complex.exp w) - Complex.exp z‖) (Metric.ball z₀ ρ) := fun z hz => by
    refine AnalyticAt.harmonicAt_log_norm (f := fun z => star (Complex.exp w) - Complex.exp z) (by fun_prop) (sub_ne_zero.2 fun h => ?_)
    have h1 := him (hS hz)
    rw [← h] at h1
    have h2 := him hw
    simp at h1; linarith
  have K1 := LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic Metric.isOpen_ball H1 f2 hc hs
  have K2 := LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic Metric.isOpen_ball H2 f2 hc hs
  have K3 := re_pair (k := fun x => 2 * max w.re x) (by fun_prop) dC dc h0
  have ii : ∀ {H : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd H (Metric.ball z₀ ρ) → Integrable fun z => H z * Δ f z := fun {H} hH => by
    have hsub : tsupport (Δ f) ⊆ tsupport f := closure_minimal (fun z hz => by
      by_contra h; exact hz (QuantumZipper.K3.laplacian_eq_zero_of_notMem_tsupport h)) (isClosed_tsupport f)
    have hco : ContinuousOn (fun z => H z * Δ f z) (tsupport f) :=
      ContinuousOn.mul (fun z hz => (hH z (hs hz)).1.continuousAt.continuousWithinAt) dC.continuousOn
    exact (integrableOn_iff_integrable_of_support_subset fun z hz => hsub (subset_tsupport _ (right_ne_zero_of_mul hz))).1
      (hco.integrableOn_compact hc.isCompact)
  have i3 : Integrable fun z : ℂ => 2 * max w.re z.re * Δ f z :=
    (Continuous.mul (by fun_prop) dC).integrable_of_hasCompactSupport dc.mul_left
  have e : ∀ z, latH (Complex.exp w) (Complex.exp z) * Δ f z = -(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z) -
      Real.log ‖star (Complex.exp w) - Complex.exp z‖ * Δ f z + 2 * max w.re z.re * Δ f z := fun z => by
    have e1 : ‖Complex.exp w - star (Complex.exp z)‖ = ‖star (Complex.exp w) - Complex.exp z‖ := by
      rw [← norm_star, star_sub, star_star]
    have e2 : Real.log (max ‖Complex.exp w‖ ‖Complex.exp z‖) = max w.re z.re := by
      rw [S03F3.logmax (norm_pos_iff.2 (Complex.exp_ne_zero _)) (norm_pos_iff.2 (Complex.exp_ne_zero _)), S03F3.norm_exp_log, S03F3.norm_exp_log]
    unfold latH
    rw [e1, e2]; ring
  simp only [e]
  have i1 : Integrable fun z => -(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z) := (ii H1).neg
  have q1 : ∫ z, (-(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z) - Real.log ‖star (Complex.exp w) - Complex.exp z‖ * Δ f z) =
      (∫ z, -(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z)) - ∫ z, Real.log ‖star (Complex.exp w) - Complex.exp z‖ * Δ f z :=
    integral_sub i1 (ii H2)
  have q2 : ∫ z, (-(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z) - Real.log ‖star (Complex.exp w) - Complex.exp z‖ * Δ f z +
      2 * max w.re z.re * Δ f z) = (∫ z, (-(Real.log ‖Complex.exp w - Complex.exp z‖ * Δ f z) -
        Real.log ‖star (Complex.exp w) - Complex.exp z‖ * Δ f z)) + ∫ z, 2 * max w.re z.re * Δ f z :=
    integral_add (i1.sub (ii H2)) i3
  rw [q2, q1, integral_neg, K1, K2, K3]
  simp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Independence of the inside and the outside.** -/
theorem indep_out {Y : Ω → HField} (hY : S03F1.IsGauss hWin latH P Y) {z₀ : ℂ} {ρ : ℝ} (hS : Metric.ball z₀ ρ ⊆ points quantumStrip)
    {ι : Type} (τ : ι → Test quantumStrip)
    (hτ : ∀ i, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball z₀ ρ ∧ (∀ z, τ i z = -Δ f z) ∧
      ∀ x : ℝ, ∫ y : ℝ, τ i (x + (y : ℂ) * Complex.I) = 0)
    {V : Window} (hV : V ≤ quantumStrip) (hVb : Disjoint (points V) (Metric.ball z₀ ρ)) :
    IndepFun (fun o i => S03F1.comp quantumStrip Complex.exp (Y o) (τ i))
      (fun o => restrictField V (S03F1.comp quantumStrip Complex.exp (Y o))) P := by
  have := hY.prob
  have hexp := S06O2.conf_exp
  have H := S03F1.isGauss_iff_gau.1 hY
  choose p hp he using fun φ : Test quantumStrip => S03F3.push_eval hexp φ
  have G := H.gaussian ker_latH
  let X : ι ⊕ Test V → (⊤ : Submodule ℝ HTest) := Sum.elim (fun i => ⟨p (τ i), trivial⟩) fun ψ => ⟨p (asTest quantumStrip ψ), trivial⟩
  have G2 := G.comp_right X
  have h1 : IndepFun (fun o i => S03F1.comp quantumStrip Complex.exp (Y o) (τ i))
      (fun o (ψ : Test V) => restrictField V (S03F1.comp quantumStrip Complex.exp (Y o)) ψ) P := by
    simp only [S03F1.restrict_eval hV, he]
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun i o => Y o (p (τ i)))
      (Y := fun (ψ : Test V) o => Y o (p (asTest quantumStrip ψ))) ?_ (fun i => H.aem _) (fun ψ => H.aem _) fun i ψ => ?_
    · have e : (Sum.elim (fun i o => Y o (p (τ i))) fun (ψ : Test V) o => Y o (p (asTest quantumStrip ψ))) =
          (fun (φ : (⊤ : Submodule ℝ HTest)) o => Y o φ) ∘ X := by
        funext x; rcases x with i | ψ <;> rfl
      exact Eq.mpr (congrArg (fun q => IsGaussianProcess q P) e) G2
    rw [H.cov ker_latH trivial trivial, S03F1.pair_symm ker_latH]
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := hτ i
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    show ∫ w, latH y w * p (asTest quantumStrip ψ) y * p (τ i) w = 0
    by_cases hy : p (asTest quantumStrip ψ) y = 0
    · simp [hy]
    have hy2 : y ∈ Complex.exp '' points quantumStrip := by_contra fun h => hy ((hp _).off y h)
    obtain ⟨w, hw, rfl⟩ := hy2
    have hψ : ψ w ≠ 0 := fun h => hy (by
      have h2 := (hp (asTest quantumStrip ψ)).val w hw
      rw [S03F1.asTest_apply hV, h] at h2
      refine (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 ?_))
      rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)
    have hwV : w ∈ points V := by_contra fun h => hψ (S03F1.test_off ψ h)
    rw [(hp (τ i)).integral hexp.diff hexp.inj hexp.maps fun u => latH (Complex.exp w) u * p (asTest quantumStrip ψ) (Complex.exp w)]
    have h3 := pot_zero hS f1 f2 f3 (fun x => by
      have := f5 x
      simp only [f4, integral_neg, neg_eq_zero] at this
      exact this) hw (fun h => (Set.disjoint_left.1 hVb) hwV h)
    calc _ = ∫ z, -p (asTest quantumStrip ψ) (Complex.exp w) * (latH (Complex.exp w) (Complex.exp z) * Δ f z) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          show latH (Complex.exp w) (Complex.exp z) * _ * τ i z = _
          rw [f4]; ring
      _ = 0 := by rw [integral_const_mul, h3, mul_zero]
  rw [IndepFun_iff_Indep] at h1 ⊢
  exact indep_of_indep_of_le_right h1 (S03F2.comap_field_le _)
end CriticalFK.P155
