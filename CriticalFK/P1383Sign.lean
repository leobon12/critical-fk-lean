import CriticalFK.P351Main
import CriticalFK.P1442Main

/-! P1383: a continuous injective map of the plane has one orientation: its differentials with determinant ≠ 0 have
determinants of one sign. No isotopy to the identity is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P1383
open CriticalFK.S15 CriticalFK.P29

theorem neg_turn {f : ℂ → ℂ} {x : ℂ} {A : ℂ →L[ℝ] ℂ} (hf : Continuous f) (hd : HasFDerivAt f A x)
    (hneg : (S16.differentialMatrix A).det < 0) : LocalTurn f x (-(2 * Real.pi * Complex.I)) := by
  obtain ⟨hA, m, hm, hAm⟩ := negative_linear_turn A hneg
  have herr : ∀ᶠ y in 𝓝 x, ‖f y - f x - A (y - x)‖ ≤ (m / 2) * ‖y - x‖ :=
    hd.isLittleO.bound (half_pos hm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp herr
  refine ⟨δ / 2, half_pos hδ, fun r hr hrR => ?_⟩
  let η : Curve ℂ := ⟨fun t => f (circleLoop x r t) - f x,
    (hf.comp (circleLoop x r).continuous).sub continuous_const⟩
  let γ : Curve ℂ := ⟨fun t => A (circleLoop x r t - x), by fun_prop⟩
  have hγeq : ∀ t, γ t = (r : ℂ) * A (unitLoop t) := by
    intro t
    change A (x + (r : ℂ) * unitLoop t - x) = _
    rw [add_sub_cancel_left, ← Complex.real_smul, map_smul, Complex.real_smul]
  have hγn : ∀ t, ‖γ t‖ = r * ‖A (unitLoop t)‖ := fun t => by
    rw [hγeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hγ : HasTurn γ (-(2 * Real.pi * Complex.I)) := by
    have hh := (hasTurn_const (Complex.ofReal_ne_zero.mpr hr.ne')).mul hA
    simpa only [zero_add, ← hγeq] using hh
  have hs : ∀ t, ‖η t - γ t‖ < ‖γ t‖ := by
    intro t
    have hdist := circleLoop_dist x hr.le t
    have h1 := hball (y := circleLoop x r t) (by rw [hdist]; linarith)
    rw [← dist_eq_norm (circleLoop x r t) x, hdist] at h1
    have h2 := hAm t
    have h3 : r * m ≤ ‖γ t‖ := by rw [hγn]; exact mul_le_mul_of_nonneg_left h2 hr.le
    refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h3)
    nlinarith [mul_pos hr hm]
  refine (hasTurn_perturb γ η ?_ ?_ hs _).1 hγ
  · change A (circleLoop x r 1 - x) = A (circleLoop x r 0 - x)
    rw [circleLoop_closed]
  · change f (circleLoop x r 1) - _ = f (circleLoop x r 0) - _
    rw [circleLoop_closed]

theorem hasTurn_conj {γ : Time → ℂ} {v : ℂ} (h : HasTurn γ v) : HasTurn (fun t => conj (γ t)) (conj v) := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨⟨fun t => conj (φ t), Complex.continuous_conj.comp φ.continuous⟩, fun t => ?_, ?_⟩
  · change Complex.exp (conj (φ t)) = conj (γ t)
    rw [← h1]; exact Complex.exp_conj _
  · rw [← h2, map_sub]; rfl

theorem conj_two_pi : conj (-(2 * Real.pi * Complex.I) : ℂ) = 2 * Real.pi * Complex.I := by
  simp
  exact map_ofNat (starRingEnd ℂ) 2

/-- The matrix of a differential after a conjugation. -/
theorem det_conj (A : ℂ →L[ℝ] ℂ) :
    (S16.differentialMatrix ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A)).det = -(S16.differentialMatrix A).det := by
  simp [S16.differentialMatrix, Matrix.det_fin_two]; ring

theorem pos_turn {f : ℂ → ℂ} {x : ℂ} {A : ℂ →L[ℝ] ℂ} (hf : Continuous f) (hd : HasFDerivAt f A x)
    (hpos : 0 < (S16.differentialMatrix A).det) : LocalTurn f x (2 * Real.pi * Complex.I) := by
  have h1 : HasFDerivAt (fun z => conj (f z)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hd
  obtain ⟨R, hR, h⟩ := neg_turn (Complex.continuous_conj.comp hf) h1 (by rw [det_conj]; linarith)
  refine ⟨R, hR, fun r hr hrR => ?_⟩
  have h2 := hasTurn_conj (h r hr hrR)
  rw [conj_two_pi] at h2
  simpa using h2

/-- The turn of circles of radius one does not depend on the centre. -/
theorem turn_const {G : ℂ → ℂ} (hc : Continuous G) (hi : Function.Injective G) (x y : ℂ) {v : ℂ}
    (h : HasTurn (fun t => G (circleLoop x 1 t) - G x) v) : HasTurn (fun t => G (circleLoop y 1 t) - G y) v := by
  let c : Time → ℂ := fun s => x + ((s : ℝ) : ℂ) * (y - x)
  have hcc : Continuous c := by fun_prop
  let H : C(Time × Time, ℂ) := ⟨fun p => G (circleLoop (c p.1) 1 p.2) - G (c p.1), by
    refine (hc.comp ?_).sub (hc.comp (hcc.comp continuous_fst))
    change Continuous fun p : Time × Time => c p.1 + ((1 : ℝ) : ℂ) * unitLoop p.2
    fun_prop⟩
  have h1 := hasTurn_homotopy H
    (fun p he => circleLoop_ne (c p.1) one_pos p.2 (hi (sub_eq_zero.1 he)))
    (fun s => by
      change G (circleLoop (c s) 1 1) - _ = G (circleLoop (c s) 1 0) - _
      rw [circleLoop_closed]) v
  have e0 : c 0 = x := by simp [c]
  have e1 : c 1 = y := by simp [c]
  have h2 := h1.1 (by change HasTurn (fun t => G (circleLoop (c 0) 1 t) - G (c 0)) v; rwa [e0])
  change HasTurn (fun t => G (circleLoop (c 1) 1 t) - G (c 1)) v at h2
  rwa [e1] at h2

/-- **One orientation.** -/
theorem one_sign {G : ℂ → ℂ} (hc : Continuous G) (hi : Function.Injective G) :
    (∀ x A, HasFDerivAt G A x → 0 ≤ (S16.differentialMatrix A).det) ∨
      ∀ x A, HasFDerivAt G A x → (S16.differentialMatrix A).det ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, A, hA, h1⟩, y, B, hB, h2⟩ := hcon
  have t1 := P351.LocalTurn.at_radius one_pos hc.continuousOn hi.injOn (neg_turn hc hA h1)
  have t2 := P351.LocalTurn.at_radius one_pos hc.continuousOn hi.injOn (pos_turn hc hB h2)
  have e := (turn_const hc hi x y t1).unique t2
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact hpi (self_eq_neg.1 e.symm)

/-- `P1442.Gap3_of` without a hypothesis on the orientation: the sign is not fixed. -/
theorem metric_limit {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}
    (hb : P541.PlaneBudgets f) (hl : P541.PlaneLimit f μ G) :
    P541.WeakPartials G ∧ ∀ᵐ z, DifferentiableAt ℝ G z ∧ (S16.differentialMatrix (fderiv ℝ G z)).det ≠ 0 := by
  have chart : ∀ R : ℝ, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0), (e : ℂ → ℂ) = G ∧
      e.source = Metric.ball 0 R ∧ ∀ z ∈ e.source, S16.quarterEccentricity e z ≤ (K : ℝ≥0∞) := by
    intro R
    obtain ⟨K, hK⟩ := P1442.quarter_limit hb hl R
    obtain ⟨e, he, hs⟩ := P1442.exists_chart hl.cont hl.inj R
    exact ⟨e, K, he, hs, by rw [he, hs]; exact quarter_bound_of_eventual hK⟩
  refine ⟨fun φ i => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℂ)
    obtain ⟨e, K, he, hs, hq⟩ := chart R
    let U : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let ψ : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hR⟩
    have h := weak_derivative_of_quarter_bound e K hq (U := U) hs.ge ψ i
    rw [he] at h
    exact h
  · have h : ∀ n : ℕ, ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) n → DifferentiableAt ℝ G z ∧
        (S16.differentialMatrix (fderiv ℝ G z)).det ≠ 0 := by
      intro n
      obtain ⟨e, K, he, hs, hq⟩ := chart n
      have hd := (metric_criterion e K hq).2.2.2.1
      rw [hs, ae_restrict_iff' measurableSet_ball, he] at hd
      filter_upwards [hd] with z hz hzn
      obtain ⟨h1, h2, -⟩ := hz hzn
      exact ⟨h1, abs_pos.1 h2⟩
    filter_upwards [ae_all_iff.2 h] with z hz
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact hz n (mem_ball_zero_iff.2 hn)

end CriticalFK.P1383
