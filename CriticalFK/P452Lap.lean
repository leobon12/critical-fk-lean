import CriticalFK.S42Statements
import MoT.POIA

/-! P452, part 3: Laplace transforms on the quadrant determine measures; the masses `n₁`, `n₃` are finite and positive almost everywhere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.POIA
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses HasExponent)

/-- `e^{-αa-βb}`. -/
def ex (α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * p.1 + β * p.2)))

theorem measurable_ex (α β : ℝ) : Measurable (ex α β) := by unfold ex; fun_prop
theorem ex_pos (α β : ℝ) (p : ℝ × ℝ) : 0 < ex α β p := ENNReal.ofReal_pos.2 (Real.exp_pos _)
theorem ex_ne_top (α β : ℝ) (p : ℝ × ℝ) : ex α β p ≠ ⊤ := ENNReal.ofReal_ne_top
theorem ex_mul (α β α' β' : ℝ) (p : ℝ × ℝ) : ex α β p * ex α' β' p = ex (α + α') (β + β') p := by
  unfold ex; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
theorem ex_add (α β : ℝ) (p q : ℝ × ℝ) : ex α β (p + q) = ex α β p * ex α β q := by
  unfold ex; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The closed quadrant. -/
def cq : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem ex_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {p : ℝ × ℝ} (hp : p ∈ cq) : ex α β p ≤ 1 := by
  unfold ex; rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  have := mul_nonneg hα hp.1; have := mul_nonneg hβ hp.2; linarith

/-- **Laplace transforms at the integer points determine a finite measure on the closed quadrant.** -/
theorem lap_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ cq) (hν : ∀ᵐ p ∂ν, p ∈ cq)
    (h : ∀ k l : ℕ, ∫⁻ p, ex k l p ∂μ = ∫⁻ p, ex k l p ∂ν) : μ = ν := by
  let f : ℝ × ℝ → (Fin 2 → ℝ≥0∞) := fun p => ![ENNReal.ofReal p.1, ENNReal.ofReal p.2]
  let g : (Fin 2 → ℝ≥0∞) → ℝ × ℝ := fun x => ((x 0).toReal, (x 1).toReal)
  have mf : Measurable f := measurable_pi_iff.2 fun i => by
    fin_cases i
    · exact measurable_fst.ennreal_ofReal
    · exact measurable_snd.ennreal_ofReal
  have mg : Measurable g := (measurable_pi_apply 0).ennreal_toReal.prodMk (measurable_pi_apply 1).ennreal_toReal
  have hgf : ∀ p ∈ cq, g (f p) = p := fun p hp => Prod.ext (ENNReal.toReal_ofReal hp.1) (ENNReal.toReal_ofReal hp.2)
  have back : ∀ {m : Measure (ℝ × ℝ)}, (∀ᵐ p ∂m, p ∈ cq) → (m.map f).map g = m := fun {m} hm => by
    rw [Measure.map_map mg mf]
    exact (Measure.map_congr (hm.mono fun p hp => hgf p hp)).trans Measure.map_id
  have lf : ∀ {m : Measure (ℝ × ℝ)}, (∀ᵐ p ∂m, p ∈ cq) → ∀ k : Fin 2 → ℕ, ∫⁻ x, nexp (∑ i, k i * x i) ∂m.map f = ∫⁻ p, ex (k 0) (k 1) p ∂m := fun {m} hm k => by
    have mF : Measurable fun x : Fin 2 → ℝ≥0∞ => nexp (∑ i, k i * x i) := by fun_prop
    rw [lintegral_map mF mf]
    refine lintegral_congr_ae (hm.mono fun p hp => ?_)
    have h1 : ∑ i, (k i : ℝ≥0∞) * f p i = ENNReal.ofReal (k 0 * p.1 + k 1 * p.2) := by
      rw [Fin.sum_univ_two, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hp.1) (mul_nonneg (Nat.cast_nonneg _) hp.2),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rfl
    show nexp (∑ i, (k i : ℝ≥0∞) * f p i) = _
    rw [h1, nexp_ofReal (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1) (mul_nonneg (Nat.cast_nonneg _) hp.2))]; rfl
  have h1 : μ.map f = ν.map f := POIA.ext_pi fun k => by rw [lf hμ, lf hν, h]
  rw [← back hμ, h1, back hν]

/-! ## Integrals on the quadrant -/

theorem meas_quad : MeasurableSet S41.quadrant := measurableSet_Ioi.prod measurableSet_Ioi
theorem quad_prod : (volume : Measure (ℝ × ℝ)).restrict S41.quadrant = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [Measure.prod_restrict]; rfl
theorem quad_cq {p : ℝ × ℝ} (hp : p ∈ S41.quadrant) : p ∈ cq := ⟨le_of_lt hp.1, le_of_lt hp.2⟩

/-- `n(a,b) da db`. -/
def den (n : ℝ → ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) := (volume.restrict S41.quadrant).withDensity fun p => n p.1 p.2

theorem den_quad (n : ℝ → ℝ → ℝ≥0∞) : ∀ᵐ p ∂den n, p ∈ S41.quadrant :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem meas_quad)

theorem lint_den {n : ℝ → ℝ → ℝ≥0∞} (hn : Measurable fun p : ℝ × ℝ => n p.1 p.2) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂den n = ∫⁻ p in S41.quadrant, n p.1 p.2 * G p := lintegral_withDensity_eq_lintegral_mul _ hn hG

theorem lint_den' {n : ℝ → ℝ → ℝ≥0∞} (hn : Measurable fun p : ℝ × ℝ => n p.1 p.2) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂den n = ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, G (a, b) * n a b := by
  rw [lint_den hn hG, quad_prod]
  refine (lintegral_prod _ (hn.mul hG).aemeasurable).trans ?_
  simp only [Pi.mul_apply, mul_comm]

/-- `1 - e^{-αa-βb}`. -/
def ox (α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2)))
theorem measurable_ox (α β : ℝ) : Measurable (ox α β) := by unfold ox; fun_prop

section
variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

theorem expo (M : Masses n1 n3 c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) : ∃ Φ : ℝ, 0 < Φ ∧
    ∫⁻ p, ox α β p ∂den n3 = ENNReal.ofReal Φ ∧ ∫⁻ p, ex α β p ∂den n1 = ENNReal.ofReal Φ⁻¹ := by
  obtain ⟨Φ, h0, h1, h2⟩ := M.exponent α β hα hβ h
  exact ⟨Φ, h0, (lint_den' M.meas3 (measurable_ox α β)).trans h1, (lint_den' M.meas1 (measurable_ex α β)).trans h2⟩

theorem ox_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℝ × ℝ} (hp : p ∈ S41.quadrant) : 0 < ox α β p := by
  refine ENNReal.ofReal_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))
  have := mul_pos hα (show 0 < p.1 from hp.1); have := mul_pos hβ (show 0 < p.2 from hp.2); linarith

theorem n1_fin (M : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 < ⊤ := by
  obtain ⟨Φ, -, -, h⟩ := expo M zero_le_one zero_le_one (by norm_num)
  rw [lint_den M.meas1 (measurable_ex 1 1)] at h
  refine (ae_lt_top (M.meas1.mul (measurable_ex 1 1)) (h ▸ ENNReal.ofReal_ne_top)).mono fun p hp => ?_
  by_contra h'
  rw [not_lt_top_iff] at h'
  rw [Pi.mul_apply, h', ENNReal.top_mul (ex_pos 1 1 p).ne'] at hp
  exact lt_irrefl _ hp

theorem n3_fin (M : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict S41.quadrant, n3 p.1 p.2 < ⊤ := by
  obtain ⟨Φ, -, h, -⟩ := expo M zero_le_one zero_le_one (by norm_num)
  rw [lint_den M.meas3 (measurable_ox 1 1)] at h
  filter_upwards [ae_lt_top (M.meas3.mul (measurable_ox 1 1)) (h ▸ ENNReal.ofReal_ne_top), ae_restrict_mem meas_quad] with p hp hq
  by_contra h'
  rw [not_lt_top_iff] at h'
  rw [Pi.mul_apply, h', ENNReal.top_mul (ox_pos one_pos one_pos hq).ne'] at hp
  exact lt_irrefl _ hp

theorem den1_sf (M : Masses n1 n3 c) : SigmaFinite (den n1) := SigmaFinite.withDensity_of_ne_top ((n1_fin M).mono fun _ h => h.ne)
theorem den3_sf (M : Masses n1 n3 c) : SigmaFinite (den n3) := SigmaFinite.withDensity_of_ne_top ((n3_fin M).mono fun _ h => h.ne)

/-! ## `n₃ > 0` -/

theorem n3_pos (M : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict S41.quadrant, n3 p.1 p.2 ≠ 0 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ → ℝ≥0∞ := fun t => ∫⁻ m, n1 m t ∂μ
  have mH : Measurable H := M.meas1.lintegral_prod_left'
  have h1 : ∀ᵐ p ∂μ.prod μ, n3 p.1 p.2 = 0 ↔ H p.2 = 0 := by
    have h2 := M.second
    rw [quad_prod] at h2
    filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))))] with p hp hp1
    have hp1' : 0 < p.1 := hp1
    have m1 : Measurable fun m : ℝ => n1 m p.2 := M.meas1.comp (measurable_id.prodMk measurable_const)
    have m2 : Measurable fun m : ℝ => ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) := ((measurable_id.const_add _).pow_const _).ennreal_ofReal
    rw [hp, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.2 M.pos).ne']
    refine (lintegral_eq_zero_iff (m2.mul m1)).trans (Iff.trans ?_ (lintegral_eq_zero_iff m1).symm)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with m hm hm0
      have : 0 < p.1 + m := add_pos hp1' hm0
      exact (mul_eq_zero.1 hm).resolve_left (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos this _)).ne'
    · filter_upwards [h] with m hm
      exact mul_eq_zero_of_right _ hm
  have sw : Measure.QuasiMeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap.quasiMeasurePreserving
  have h2 : ∀ᵐ p ∂μ.prod μ, H p.1 = 0 ↔ H p.2 = 0 := by
    have h3 := M.symm
    rw [quad_prod] at h3
    filter_upwards [h1, sw.ae h1, h3] with p a1 a2 a3
    rw [← a1, ← a3]; exact a2.symm
  have h3 := Measure.ae_ae_of_ae_prod h2
  rw [quad_prod]
  by_cases hz : ∀ᵐ t ∂μ, H t ≠ 0
  · filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae hz] with p a1 a2 a3
    exact a2 (a1.1 a3)
  · exfalso
    have h4 : ∃ᵐ t ∂μ, H t = 0 := fun h => hz h
    obtain ⟨x, hx, hx'⟩ := (h4.and_eventually h3).exists
    have h5 : ∀ᵐ p ∂μ.prod μ, n3 p.1 p.2 = 0 := by
      filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae hx'] with p a1 a2
      exact a1.2 (a2.1 hx)
    obtain ⟨Φ, h0, h, -⟩ := expo M zero_le_one zero_le_one (by norm_num)
    rw [lint_den M.meas3 (measurable_ox 1 1), quad_prod, lintegral_congr_ae (h5.mono fun p hp => by rw [hp, zero_mul]), lintegral_zero] at h
    exact (ENNReal.ofReal_pos.2 h0).ne h

end
end CriticalFK.P452
