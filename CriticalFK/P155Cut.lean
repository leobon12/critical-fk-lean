import CriticalFK.P155Smear
import CriticalFK.P155Log
import CriticalFK.P155Vert
import MoT.Anc3Def

/-! P155, part 4: near a point of the strip the lateral field is a continuous function plus pairings with
Laplacians of tests of a small ball, all of whose vertical means are zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT Laplacian Convolution
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

section Conv
variable {g : ℂ → ℝ} (hg : LocallyIntegrable g) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

/-- The convolution, written out. -/
def cnv (g φ : ℂ → ℝ) (x : ℂ) : ℝ := ∫ t, g t * φ (x - t)

theorem cnv_eq (g φ : ℂ → ℝ) : cnv g φ = g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := rfl

include hg hφ hc in
theorem cnv_smooth : ContDiff ℝ ∞ (cnv g φ) := by
  rw [cnv_eq]; exact hc.contDiff_convolution_right _ hg hφ

theorem dv_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : ℂ) : ContDiff ℝ ∞ fun y => fderiv ℝ φ y v :=
  (hφ.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const

theorem dv_cpt {φ : ℂ → ℝ} (hc : HasCompactSupport φ) (v : ℂ) : HasCompactSupport fun y => fderiv ℝ φ y v :=
  (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) rfl

include hg hφ hc in
theorem cnv_dv (v : ℂ) : (fun x => fderiv ℝ (cnv g φ) x v) = cnv g fun y => fderiv ℝ φ y v := by
  funext x
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
  rw [cnv_eq, (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg h1 x).fderiv,
    convolution_precompR_apply _ hg (hc.fderiv (𝕜 := ℝ)) (h1.continuous_fderiv one_ne_zero)]
  rfl

theorem lap_dv {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : ℂ) : Δ φ x =
    fderiv ℝ (fun y => fderiv ℝ φ y 1) x 1 + fderiv ℝ (fun y => fderiv ℝ φ y Complex.I) x Complex.I := by
  exact QuantumZipper.K3.laplacian_eq_fderiv_fderiv (hφ.of_le (by norm_cast)) x

include hg hφ hc in
theorem cnv_lap (x : ℂ) : Δ (cnv g φ) x = cnv g (Δ φ) x := by
  have hi : ∀ v : ℂ, Integrable fun t => g t * fderiv ℝ (fun y => fderiv ℝ φ y v) (x - t) v := fun v => by
    have s := dv_smooth (dv_smooth hφ v) v
    have c := dv_cpt (dv_cpt hc v) v
    refine (hg.integrable_smul_left_of_hasCompactSupport (g := fun t => fderiv ℝ (fun y => fderiv ℝ φ y v) (x - t) v)
      (s.continuous.comp (by fun_prop)) (c.comp_homeomorph (Homeomorph.subLeft x))).congr (ae_of_all _ fun t => ?_)
    simp [mul_comm]
  rw [lap_dv (cnv_smooth hg hφ hc), cnv_dv hg hφ hc, cnv_dv hg hφ hc,
    congrFun (cnv_dv hg (dv_smooth hφ 1) (dv_cpt hc 1) 1) x,
    congrFun (cnv_dv hg (dv_smooth hφ Complex.I) (dv_cpt hc Complex.I) Complex.I) x]
  unfold cnv
  rw [← integral_add (hi 1) (hi Complex.I)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show _ = g t * Δ φ (x - t)
  rw [lap_dv hφ]; ring

/-- Supports of convolutions. -/
theorem cnv_supp {g φ : ℂ → ℝ} {δ r : ℝ} {z₀ : ℂ} (h1 : ∀ t, δ < ‖t‖ → g t = 0) (h2 : ∀ z, φ z ≠ 0 → z ∈ Metric.closedBall z₀ r)
    {x : ℂ} (hx : cnv g φ x ≠ 0) : x ∈ Metric.closedBall z₀ (r + δ) := by
  by_contra h
  have h' : r + δ < dist x z₀ := not_le.1 h
  refine hx (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))
  show g t * φ (x - t) = 0
  by_cases ht : δ < ‖t‖
  · rw [h1 t ht, zero_mul]
  · have : φ (x - t) = 0 := by
      by_contra hn
      have h3 : dist (x - t) z₀ ≤ r := h2 _ hn
      have h4 : dist x (x - t) = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel]
      linarith [dist_triangle x (x - t) z₀, not_lt.1 ht]
    rw [this, mul_zero]

theorem cnv_line {η φ : ℂ → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (h0 : ∀ x : ℝ, ∫ y : ℝ, φ (x + (y : ℂ) * Complex.I) = 0) (x : ℝ) :
    ∫ y : ℝ, cnv η φ (x + (y : ℂ) * Complex.I) = 0 := by
  have F1 : Integrable (Function.uncurry fun (y : ℝ) (t : ℂ) => η t * φ (x + (y : ℂ) * Complex.I - t)) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by simp only [Function.uncurry_def]; fun_prop) ?_
    have hK : IsCompact ((fun p : ℂ × ℂ => (p.1.im + p.2.im, p.2)) '' (tsupport φ ×ˢ tsupport η)) :=
      (hφc.isCompact.prod hηc.isCompact).image (by fun_prop)
    refine HasCompactSupport.intro hK fun p hp => ?_
    simp only [Function.uncurry_def]
    by_cases h2 : η p.2 = 0
    · rw [h2, zero_mul]
    by_cases h3 : φ (x + (p.1 : ℂ) * Complex.I - p.2) = 0
    · rw [h3, mul_zero]
    exact absurd ⟨(x + (p.1 : ℂ) * Complex.I - p.2, p.2), ⟨subset_tsupport _ h3, subset_tsupport _ h2⟩, by simp⟩ hp
  refine (integral_integral_swap F1).trans (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))
  show ∫ y : ℝ, η t * φ (x + (y : ℂ) * Complex.I - t) = 0
  rw [integral_const_mul]
  have e : ∫ y : ℝ, φ (x + (y : ℂ) * Complex.I - t) = ∫ y : ℝ, φ ((x - t.re : ℝ) + (y : ℂ) * Complex.I) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      (integral_sub_right_eq_self (fun y : ℝ => φ ((x - t.re : ℝ) + (y : ℂ) * Complex.I)) t.im)
    show φ _ = φ _
    congr 1
    apply Complex.ext <;> simp
  rw [e, h0, mul_zero]
end Conv

theorem mk_test {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z₀ : ℂ} {r : ℝ} (h : ∀ z, f z ≠ 0 → z ∈ Metric.closedBall z₀ r)
    (hU : Metric.closedBall z₀ r ⊆ points U) : HasCompactSupport f ∧ tsupport f ⊆ Metric.closedBall z₀ r ∧ ∃ F : Test U, ∀ z, F z = f z := by
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall z₀ r) fun z hz => by
    by_contra h'; exact hz (h z h')
  have hs : tsupport f ⊆ Metric.closedBall z₀ r := closure_minimal (fun z hz => h z hz) Metric.isClosed_closedBall
  exact ⟨hc, hs, ⟨f, hf, hc, hs.trans hU⟩, fun _ => rfl⟩

/-- **The rough part of the lateral field in a small ball.** -/
theorem cut {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points quantumStrip) :
    ∃ τ : Test (Anc.ballW z₀ (ρ / 2)) → Test quantumStrip,
      (∀ φ, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball z₀ ρ ∧ (∀ z, τ φ z = -Δ f z) ∧
        ∀ x : ℝ, ∫ y : ℝ, τ φ (x + (y : ℂ) * Complex.I) = 0) ∧
      ∀ (a : ℕ → C(ℝ, ℝ)) (Y : HField), S03F3.CosSeries a Y → ∃ c : ℂ → ℝ, Continuous c ∧ ∀ φ : Test (Anc.ballW z₀ (ρ / 2)),
        S03F1.comp quantumStrip Complex.exp Y (asTest quantumStrip φ) =
          S03F1.comp quantumStrip Complex.exp Y (τ φ) + ∫ z, c z * φ z := by
  set δ := ρ / 16 with hδ'
  have hδ : 0 < δ := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let m : ℝ → ℝ := b.normed volume
  have ms : ContDiff ℝ ∞ m := b.contDiff_normed
  have mc : HasCompactSupport m := b.hasCompactSupport_normed
  have m1 : ∫ h, m h = 1 := b.integral_normed
  have m0 : ∀ h, m h ≠ 0 → |h| ≤ δ := fun h hh => by
    by_contra h'
    refine hh ?_
    show b.normed volume h = 0
    rw [ContDiffBump.normed, b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.1 h').le), zero_div]
  have hBS : Anc.ballW z₀ (ρ / 2) ≤ quantumStrip := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hS
  have hη := eta_smooth hδ
  have hη0 := fun t => eta_zero hδ (t := t)
  have hηc : HasCompactSupport (eta hδ) := HasCompactSupport.intro (isCompact_closedBall 0 δ) fun t ht =>
    hη0 t (by simpa using ht)
  -- one test
  have main : ∀ φ : Test (Anc.ballW z₀ (ρ / 2)), ∃ (Ψ E τ : Test quantumStrip) (f : ℂ → ℝ),
      (∀ z, Ψ z = vsm m φ z) ∧ (∀ z, E z = cnv (eta hδ) (fun z => φ z - vsm m φ z) z) ∧
      (∀ z, τ z = φ z - vsm m φ z - cnv (eta hδ) (fun z => φ z - vsm m φ z) z) ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball z₀ ρ ∧ (∀ z, τ z = -Δ f z) ∧
      (∀ x : ℝ, ∫ y : ℝ, τ (x + (y : ℂ) * Complex.I) = 0) ∧
      (∀ z, φ z - vsm m φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2 + δ)) := by
    intro φ
    have φs : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
    have φc := φ.hasCompactSupport
    have φ0 : ∀ z, φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2) := fun z hz =>
      Metric.ball_subset_closedBall (by_contra fun h => hz (S03F1.test_off φ h))
    have ψs := vsm_smooth ms.continuous mc φs φc
    have ψ0 : ∀ z, vsm m φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2 + δ) := fun z hz => by
      by_contra h
      refine hz (vsm_zero fun t ht => ?_)
      by_contra hn
      have h3 : dist (z - (t : ℂ) * Complex.I) z₀ ≤ ρ / 2 := φ0 _ hn
      have h4 : dist z (z - (t : ℂ) * Complex.I) ≤ δ := by
        rw [dist_eq_norm, sub_sub_cancel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact m0 t ht
      have h5 : ρ / 2 + δ < dist z z₀ := not_le.1 h
      linarith [dist_triangle z (z - (t : ℂ) * Complex.I) z₀]
    have d0 : ∀ z, φ z - vsm m φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2 + δ) := fun z hz => by
      by_cases h : vsm m φ z = 0
      · rw [h, sub_zero] at hz; exact Metric.closedBall_subset_closedBall (by linarith) (φ0 z hz)
      · exact ψ0 z h
    have ds : ContDiff ℝ ∞ fun z => φ z - vsm m φ z := φs.sub ψs
    obtain ⟨ψc, -, Ψ, hΨ⟩ := mk_test (U := quantumStrip) ψs ψ0 ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    obtain ⟨dc, -, D, hD⟩ := mk_test (U := quantumStrip) ds d0 ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    have es := cnv_smooth hη.continuous.locallyIntegrable ds dc
    obtain ⟨ec, -, E, hE⟩ := mk_test (U := quantumStrip) es (fun z hz => cnv_supp hη0 d0 hz)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    have li := (tlog_int hδ).locallyIntegrable
    have fs := cnv_smooth li ds dc
    obtain ⟨fc, fsu, -⟩ := mk_test (U := quantumStrip) fs (fun z hz => cnv_supp (fun t ht => tlog_zero hδ ht.le) d0 hz)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    have dl : ∀ x : ℝ, ∫ y : ℝ, (φ (x + (y : ℂ) * Complex.I) - vsm m φ (x + (y : ℂ) * Complex.I)) = 0 := fun x => by
      have i : ∀ {u : ℂ → ℝ}, Continuous u → HasCompactSupport u → Integrable fun y : ℝ => u (x + (y : ℂ) * Complex.I) := fun {u} hu hc => by
        refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
        refine HasCompactSupport.intro (hc.isCompact.image Complex.continuous_im) fun y hy => ?_
        by_contra h
        exact hy ⟨_, subset_tsupport _ h, by simp⟩
      rw [integral_sub (i φs.continuous φc) (i ψs.continuous ψc), vsm_line ms.continuous mc m1 φs.continuous φc, sub_self]
    refine ⟨Ψ, E, D - E, _, hΨ, hE, fun z => ?_, fs, fc, fsu.trans (Metric.closedBall_subset_ball (by linarith)), fun z => ?_, fun x => ?_, d0⟩
    · show D z - E z = _
      rw [hD, hE]
    · show D z - E z = _
      rw [hD, hE, cnv_lap li ds dc]
      have := lap_point hδ ds dc z
      show _ = -(∫ t, tlog hδ t * Δ (fun z => φ z - vsm m φ z) (z - t))
      rw [this]; unfold cnv; ring
    · have i1 : Integrable fun y : ℝ => φ (x + (y : ℂ) * Complex.I) - vsm m φ (x + (y : ℂ) * Complex.I) := by
        refine Continuous.integrable_of_hasCompactSupport (ds.continuous.comp (by fun_prop)) ?_
        refine HasCompactSupport.intro (dc.isCompact.image Complex.continuous_im) fun y hy => ?_
        by_contra h
        exact hy ⟨_, subset_tsupport (fun z => φ z - vsm m φ z) h, by simp⟩
      have i2 : Integrable fun y : ℝ => cnv (eta hδ) (fun z => φ z - vsm m φ z) (x + (y : ℂ) * Complex.I) := by
        refine Continuous.integrable_of_hasCompactSupport (es.continuous.comp (by fun_prop)) ?_
        refine HasCompactSupport.intro (ec.isCompact.image Complex.continuous_im) fun y hy => ?_
        by_contra h
        exact hy ⟨_, subset_tsupport _ h, by simp⟩
      have e : ∀ y : ℝ, (D - E) (x + (y : ℂ) * Complex.I) = (φ (x + (y : ℂ) * Complex.I) - vsm m φ (x + (y : ℂ) * Complex.I)) -
          cnv (eta hδ) (fun z => φ z - vsm m φ z) (x + (y : ℂ) * Complex.I) := fun y => by
        show D _ - E _ = _
        rw [hD, hE]
      simp only [e]
      rw [integral_sub i1 i2, dl, cnv_line hη.continuous hηc ds.continuous dc dl, sub_zero]
  choose Ψ E τ f hΨ hE hτ fs fc fsu fl fv d0 using main
  refine ⟨τ, fun φ => ⟨f φ, fs φ, fc φ, fsu φ, fl φ, fv φ⟩, fun a Y H => ?_⟩
  set T := S03F1.comp quantumStrip Complex.exp Y
  obtain ⟨c2, c2c, h2⟩ := smear ms mc H
  obtain ⟨e, ec, he⟩ := kernel_pair T hη hδ (r := ρ / 2 + δ) (by positivity) hη0 (z₀ := z₀)
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
  have e2c := vsm_adj_cont ms.continuous mc ec
  refine ⟨fun z => c2 z + e z - ∫ h, m h * e (z + (h : ℂ) * Complex.I), (c2c.add ec).sub e2c, fun φ => ?_⟩
  have φs : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
  have φc := φ.hasCompactSupport
  have ψs := vsm_smooth ms.continuous mc φs φc
  have hA : ∀ z, asTest quantumStrip φ z = φ z := S03F1.asTest_apply hBS φ
  have k1 : T (Ψ φ) = ∫ z, c2 z * φ z := by
    rw [h2 (asTest quantumStrip φ) (Ψ φ) fun z => by rw [hΨ]; simp only [vsm, hA]]
    simp only [hA]
  have k2 : T (E φ) = ∫ z, e z * (φ z - vsm m φ z) := he _ (φs.continuous.sub ψs.continuous) (d0 φ) (E φ) (hE φ)
  have k3 : asTest quantumStrip φ = τ φ + Ψ φ + E φ := S06O2.test_ext fun z => by
    show _ = τ φ z + Ψ φ z + E φ z
    rw [hA, hτ, hΨ, hE]; ring
  have ii : ∀ {u : ℂ → ℝ}, Continuous u → Integrable fun z => u z * φ z := fun hu =>
    (hu.mul φs.continuous).integrable_of_hasCompactSupport φc.mul_left
  have ψc : HasCompactSupport (vsm m φ) := by
    have : (vsm m φ) = Ψ φ := funext fun z => (hΨ φ z).symm
    rw [this]; exact (Ψ φ).hasCompactSupport
  have k4 : ∫ z, e z * (φ z - vsm m φ z) = (∫ z, e z * φ z) - ∫ z, (∫ h, m h * e (z + (h : ℂ) * Complex.I)) * φ z := by
    have i5 : Integrable fun z => e z * vsm m φ z := (ec.mul ψs.continuous).integrable_of_hasCompactSupport ψc.mul_left
    have q : ∫ z, (e z * φ z - e z * vsm m φ z) = (∫ z, e z * φ z) - ∫ z, e z * vsm m φ z := integral_sub (ii ec) i5
    rw [← vsm_pair ms.continuous mc ec φs.continuous φc, ← q]
    exact integral_congr_ae (ae_of_all _ fun z => mul_sub _ _ _)
  rw [k3, map_add, map_add, k1, k2, k4, add_assoc]
  congr 1
  have q1 : ∫ z, (e z * φ z - (∫ h, m h * e (z + (h : ℂ) * Complex.I)) * φ z) = (∫ z, e z * φ z) -
      ∫ z, (∫ h, m h * e (z + (h : ℂ) * Complex.I)) * φ z := integral_sub (ii ec) (ii e2c)
  have q2 : ∫ z, (c2 z * φ z + (e z * φ z - (∫ h, m h * e (z + (h : ℂ) * Complex.I)) * φ z)) = (∫ z, c2 z * φ z) +
      ∫ z, (e z * φ z - (∫ h, m h * e (z + (h : ℂ) * Complex.I)) * φ z) := integral_add (ii c2c) ((ii ec).sub (ii e2c))
  rw [← q1, ← q2]
  exact integral_congr_ae (ae_of_all _ fun z => by show _ = (c2 z + e z - _) * φ z; ring)
end CriticalFK.P155
