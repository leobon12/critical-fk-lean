import CriticalFK.P1246Moment
import CriticalFK.P1246Defs
import IGBlueprint.Lib.N30_5FinMkCov

/-! P1246: the end of the annulus estimate on one fibre of the joint record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1246
open S10 P801 P1018 P1065 P1180

theorem mass_add (φ ψ : PlaneTest) : mass (φ + ψ) = mass φ + mass ψ :=
  integral_add (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

theorem mass_sub (φ ψ : PlaneTest) : mass (φ - ψ) = mass φ - mass ψ :=
  integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

theorem mass_lap {V : Set ℂ} (f : LQGMetric.MarkovZB.zsSub V) : mass (lap f) = 0 :=
  Lib.N25_1Fin.mass_lap f

theorem ex_int {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} (c : ℝ) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, ex c * f ω ∂Q = ex c * ∫⁻ ω, f ω ∂Q := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The end of the estimate.** Under `Q` the record `ℛ` is trivial. The union record has mean at
most `e` in the sense of the sign `σ`; then the loss of variance cannot tend to infinity. -/
theorem fibre_end {Ω : Type} {ℛ 𝒰 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G : Set Ω} {K g g' : Ω → PlaneField} {O' : Ω → Window}
    {A V : Window} {g₀ : PlaneField} {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {θ : ℕ → LQGMetric.MarkovZB.zsSub (points A)} {μ ν : ℕ → PlaneTest} {ρ : PlaneTest}
    (T : Approach A V g₀ e σ θ μ ν ρ) {W : S10.Wall} {s : Side} (hW : W.Valid)
    (hA : A ≤ sideWindow W s) {O : Ω → Window}
    (hR : FullRecordOn ℛ Q ⊤ G K g O) (hU : FullRecordOn 𝒰 Q ⊤ G K g' O')
    (hG : ∀ᵐ ω ∂Q, ω ∈ G) (hO : ∀ᵐ ω ∂Q, O ω = A) (hO' : ∀ᵐ ω ∂Q, O' ω ≤ A)
    (hg : ∀ᵐ ω ∂Q, g ω = g₀)
    (hb : ∀ᵐ ω ∂Q, ∀ φ : PlaneTest, (∀ z, 0 ≤ φ z) → tsupport φ ⊆ points A →
      σ * g' ω φ ≤ σ * (e * mass φ))
    {F : Set Ω} (hF : MeasurableSet F)
    (hl : ∀ᵐ ω ∂Q, ω ∈ F → Tendsto (fun n => greenCov (points A) (lap (θ n)) (lap (θ n)) -
      greenCov (points (O' ω)) (lap (θ n)) (lap (θ n))) atTop atTop) : Q F = 0 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have adm := P206.side_admissible hW s
  have admA := InteractingSLE.GFF.zbAdmissible_mono hA adm
  have hlap : ∀ n, tsupport (lap (θ n)) ⊆ points A := fun n =>
    (tsupport_lap (θ n)).trans (θ n).2.2.2
  have mR : ∀ φ : PlaneTest, tsupport φ ⊆ points A → ∀ l : ℝ, ∫⁻ ω, ex (l * K ω φ) ∂Q =
      ex (l * g₀ φ + l ^ 2 * greenCov (points A) φ φ / 2) := by
    intro φ hφ l
    rw [moment hR hG φ (W := fun _ => W) (s := s) (by
      filter_upwards [hO] with ω h
      exact ⟨hW, h ▸ hA, hφ.trans hA⟩) l]
    rw [lintegral_congr_ae (g := fun _ => ex (l * g₀ φ + l ^ 2 * greenCov (points A) φ φ / 2)) (by
      filter_upwards [hO, hg] with ω h1 h2
      rw [h1, h2]), lintegral_const, measure_univ, mul_one]
  have mU : ∀ φ : PlaneTest, tsupport φ ⊆ points A → ∀ l : ℝ,
      ∫⁻ ω, ex (l * g' ω φ + l ^ 2 * greenCov (points (O' ω)) φ φ / 2) ∂Q =
      ex (l * g₀ φ + l ^ 2 * greenCov (points A) φ φ / 2) := by
    intro φ hφ l
    rw [← mR φ hφ l, moment hU hG φ (W := fun _ => W) (s := s) (by
      filter_upwards [hO'] with ω h
      exact ⟨hW, h.trans hA, hφ.trans hA⟩) l]
  have mU' : ∀ φ : PlaneTest, tsupport φ ⊆ points A → ∀ l : ℝ, ∫⁻ ω, ex (l * g' ω φ) ∂Q ≤
      ex (l * g₀ φ + l ^ 2 * greenCov (points A) φ φ / 2) := by
    intro φ hφ l
    rw [← mU φ hφ l]
    refine lintegral_mono_ae ?_
    filter_upwards [hO'] with ω h
    have := mul_nonneg (sq_nonneg l) (Lib.N30_5FinMkCov.green_mono admA h φ).1
    exact ex_mono (by linarith)
  have meas : ∀ φ : PlaneTest, Measurable fun ω => g' ω φ := fun φ =>
    (LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ).comp (hU.gm.mono hU.le le_rfl)
  have mgr : ∀ φ : PlaneTest, Measurable fun ω => greenCov (points (O' ω)) φ φ := fun φ =>
    P1209.measurable_green (hU.om.mono hU.le le_rfl) φ
  refine laplace_end (N := fun n ω => σ * (e * mass (ν n) - g' ω (ν n)))
    (R := fun ω => σ * (g' ω ρ - e * mass ρ))
    (D := fun n ω => greenCov (points A) (lap (θ n)) (lap (θ n)) -
      greenCov (points (O' ω)) (lap (θ n)) (lap (θ n)))
    (fun n => measurable_const.sub (mgr _)) (((meas ρ).sub_const _).const_mul _)
    (fun n => ?_) (fun n s hs => ?_) (fun s hs => ?_) ?_ hF hl
  · filter_upwards [hO'] with ω h
    exact sub_nonneg.2 (Lib.N30_5FinMkCov.green_mono admA h _).2
  · set V₀ := greenCov (points A) (lap (θ n)) (lap (θ n)) with hV
    have h := mU (lap (θ n)) (hlap n) (s * σ)
    rw [T.zero n, mul_zero, zero_add, ← hV,
      show (s * σ) ^ 2 * V₀ / 2 = s ^ 2 * V₀ / 2 by rw [mul_pow, sq σ, hσ2, mul_one]] at h
    have h1 : ∫⁻ ω, ex (-(s ^ 2 * V₀ / 2)) * ex (s * σ * g' ω (lap (θ n)) +
        (s * σ) ^ 2 * greenCov (points (O' ω)) (lap (θ n)) (lap (θ n)) / 2) ∂Q = 1 := by
      rw [ex_int, h, ← ex_add, neg_add_cancel, ex_zero]
    rw [← h1]
    refine lintegral_mono_ae ?_
    filter_upwards [hb] with ω hb
    rw [← ex_add]
    refine ex_mono ?_
    have h2 := hb (μ n) (T.mu_nonneg n) (T.supp_mu n)
    have h3 : g' ω (lap (θ n)) = g' ω (μ n) - g' ω (ν n) + g' ω ρ := by
      rw [T.split n, map_add, map_sub]
    have h4 : mass (μ n) - mass (ν n) + mass ρ = 0 := by
      rw [← mass_sub, ← mass_add, ← T.split n, mass_lap]
    have h5 : σ * g' ω (lap (θ n)) ≤
        σ * (e * mass (ν n) - g' ω (ν n)) + σ * (g' ω ρ - e * mass ρ) := by
      have h6 : σ * (e * mass (μ n)) = σ * (e * mass (ν n)) - σ * (e * mass ρ) := by
        rw [show mass (μ n) = mass (ν n) - mass ρ by linarith]; ring
      rw [h3]; linarith
    have h7 := mul_le_mul_of_nonneg_left h5 hs.le
    rw [show (s * σ) ^ 2 = s ^ 2 by rw [mul_pow, sq σ, hσ2, mul_one]]
    linarith
  · refine ⟨fun n => ex (2 * s * (σ * (e * mass (ν n) - g₀ (ν n))) +
      (2 * s) ^ 2 * greenCov (points A) (ν n) (ν n) / 2), ?_, fun n => ?_⟩
    · have h := (T.height.const_mul (2 * s)).add ((T.energy.const_mul ((2 * s) ^ 2)).div_const 2)
      rw [mul_zero, mul_zero, zero_div, add_zero] at h
      have := (continuous_ex.tendsto 0).comp h
      rwa [ex_zero] at this
    · have h := mU' (ν n) (T.supp_nu n) (-(2 * s * σ))
      calc _ = ∫⁻ ω, ex (2 * s * (σ * (e * mass (ν n)))) * ex (-(2 * s * σ) * g' ω (ν n)) ∂Q :=
            lintegral_congr fun ω => by rw [← ex_add]; congr 1; ring
        _ ≤ ex (2 * s * (σ * (e * mass (ν n)))) * ex (-(2 * s * σ) * g₀ (ν n) +
              (-(2 * s * σ)) ^ 2 * greenCov (points A) (ν n) (ν n) / 2) := by
            rw [ex_int]
            exact mul_le_mul_right h _
        _ = _ := by
            rw [← ex_add, show (-(2 * s * σ)) ^ 2 = (2 * s) ^ 2 by
              rw [neg_sq, mul_pow, sq σ, hσ2, mul_one]]
            show ex _ = ex _
            congr 1; ring
  · have h := mU' ρ T.supp_rho (2 * σ)
    have h1 : ∫⁻ ω, ex (2 * (σ * (g' ω ρ - e * mass ρ))) ∂Q =
        ∫⁻ ω, ex (-(2 * σ * (e * mass ρ))) * ex (2 * σ * g' ω ρ) ∂Q :=
      lintegral_congr fun ω => by rw [← ex_add]; congr 1; ring
    rw [h1, ex_int]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

end CriticalFK.P1246
