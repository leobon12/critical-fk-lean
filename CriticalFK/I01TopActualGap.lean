import CriticalFK.I01TopActual9

/-! The contradiction c < C (task I02), p.170: P9_7_no_gap from the closed statements about the actual visits. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- c₀ A p N ≤ Λ C₂ η A p_N N for large N, p_N → p > 0 and 2Λ C₂ η < c₀ are impossible. -/
theorem visit_contradiction (c₀ C₂ η A : ℝ) (Λ p : ℝ≥0∞) (q : ℕ → ℝ≥0∞) (hc : 0 < c₀) (hC : 0 < C₂) (hη : 0 < η)
    (hA : 0 < A) (hΛ : Λ < ∞) (hp : 0 < p) (hp' : p < ∞) (hq : ∀ N, q N < ∞) (ht : Tendsto q atTop (𝓝 p))
    (hs : 2 * (Λ.toReal * C₂ * η) < c₀)
    (h : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (c₀ * A * N) * p ≤ Λ * (ENNReal.ofReal (C₂ * η * A * N) * q N)) : False := by
  have h1 : ∀ᶠ N : ℕ in atTop, c₀ * p.toReal ≤ Λ.toReal * C₂ * η * (q N).toReal := by
    filter_upwards [h, eventually_ge_atTop 1] with N hN h1
    have hN' : (0:ℝ) < N := by exact_mod_cast h1
    have h2 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top hΛ.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq N).ne)) hN
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 : 0 < A * N := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    nlinarith [h2]
  have h2 : Tendsto (fun N => Λ.toReal * C₂ * η * (q N).toReal) atTop (𝓝 (Λ.toReal * C₂ * η * p.toReal)) :=
    ((ENNReal.tendsto_toReal hp'.ne).comp ht).const_mul _
  have h3 := ge_of_tendsto h2 h1
  have h4 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp'.ne
  have h5 : 0 ≤ Λ.toReal * C₂ * η := by positivity
  nlinarith [mul_lt_mul_of_pos_right hs h4, mul_nonneg h5 h4.le]

/-- P9.7 without gap on standard Borel sample spaces, pp.167--170. The tolerance is chosen after c₀, Λ and C₂. -/
theorem P9_7_no_gap_standard_of (hv : Visits_actual) (hj : U9_5c_joint_actual) (hi : E9_10_actual)
    (hb : U9_5b_actual) (ho : E9_11_actual) : P9_7_no_gap_standard := by
  intro ξ D hD Ω _ _ x hu h0 h1
  by_contra hg
  have hg := not_le.1 hg
  obtain ⟨c₀, hc₀, hin⟩ := hi ξ D hD Ω x hu h0 h1 hg
  obtain ⟨Λ, hΛ0, hΛ, htr⟩ := hb ξ D hD Ω x hu h0 h1 hg
  obtain ⟨C₂, hC₂, hout⟩ := ho ξ D hD Ω x hu h0 h1 hg
  have hL : 0 < Λ.toReal := ENNReal.toReal_pos hΛ0.ne' hΛ.ne
  set η : ℝ := c₀ / (4 * (Λ.toReal * C₂)) with hηdef
  have hη : 0 < η := by positivity
  have hs : 2 * (Λ.toReal * C₂ * η) < c₀ := by
    have : Λ.toReal * C₂ * η = c₀ / 4 := by rw [hηdef]; field_simp
    rw [this]; linarith
  obtain ⟨hP, hsafe, -, -, -, -, -, -, hpos⟩ := hv ξ D hD Ω x hu h0 h1 hg η hη
  have hspec := hj ξ D hD Ω x hu h0 h1 hg η hη
  have hA : 0 < (visitFamily x.val ξ D η).A := hsafe.2.2.2.2.2.2.2.2.2.1
  have hrel : ∀ N, MeasurableSet ((visitFamily x.val ξ D η).relaxed N) := fun N => measurableCore_measurable _ _
  refine visit_contradiction c₀ C₂ η _ Λ _ (fun N => (visitFamily x.val ξ D η).outputLaw
    ((visitFamily x.val ξ D η).relaxed N)) hc₀ hC₂ hη hA hΛ hpos (measure_lt_top (ordinaryProposalLaw x.val) _)
    (fun N => measure_lt_top (ordinaryProposalLaw x.val) _) hspec.2.2.2.2.2 hs ?_
  have h2 := hin η hη (fun _ => univ) (fun _ => MeasurableSet.univ) (by simp) hA hpos
  filter_upwards [h2, hout η hη] with N hN hN'
  rw [Measure.restrict_univ] at hN
  refine hN.trans ((weight_transport _ Λ N (visitRetained x.val ξ η N) (visitRetained x.val ξ η N)
    (measurableCore_measurable _ _) (fun e => (measurableCore_measurable _ _).inter (hspec.1 N).2)
    (fun e => (measurableCore_measurable _ _).inter (measurableCore_measurable _ _))
    (fun e he => htr η hη N e he)).trans ?_)
  gcongr
  calc ∫⁻ ω, (visitFamily x.val ξ D η).outputWeight N ω ∂(visitFamily x.val ξ D η).outputLaw
      ≤ ∫⁻ ω, ((visitFamily x.val ξ D η).relaxed N).indicator
          (fun _ => ENNReal.ofReal (C₂ * η * (visitFamily x.val ξ D η).A * N)) ω
          ∂(visitFamily x.val ξ D η).outputLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [hN'] with ω hω
        by_cases hm : ω ∈ (visitFamily x.val ξ D η).relaxed N
        · rw [indicator_of_mem hm]; exact hω.2 hm
        · rw [indicator_of_notMem hm, hω.1 hm]
    _ = _ := lintegral_indicator_const (hrel N) _

/-- P9.7 without gap for every sample space: the closed form used by P9_7_of. -/
theorem P9_7_no_gap_of (h : P9_7_no_gap_standard) (ht : OrdinaryStandardTransfer) : P9_7_no_gap := by
  intro ξ D hD Ω _ x hu h0 h1
  obtain ⟨Ω', _, _, y, hy, hC, hc⟩ := ht ξ D hD Ω x hu
  rw [← hC, ← hc]
  exact h ξ D hD Ω' y hy (by rw [hC]; exact h0) (by rw [hC]; exact h1)

end CriticalFK.I01
