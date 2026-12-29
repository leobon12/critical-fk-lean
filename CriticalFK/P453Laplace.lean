import CriticalFK.P453Mellin
import MoT.POIAA

/-! P453: `n₁` is symmetric and homogeneous of degree `-3/2` (uniqueness of Laplace transforms on the quadrant). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P453

theorem quad_eq : volume.restrict S41.quadrant = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [Measure.prod_restrict]; rfl

theorem quad_pos : ∀ᵐ p ∂volume.restrict S41.quadrant, 0 < p.1 ∧ 0 < p.2 :=
  ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem lint_quad {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in S41.quadrant, F p = ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, F (a, b) := by
  rw [quad_eq, lintegral_prod _ hF.aemeasurable]

theorem lint_quad_swap {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in S41.quadrant, F p.swap = ∫⁻ p in S41.quadrant, F p := by
  rw [quad_eq]; exact (Measure.measurePreserving_swap).lintegral_comp hF

theorem lint_quad_scale {t : ℝ} (ht : 0 < t) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in S41.quadrant, F p = ENNReal.ofReal (t ^ (2 : ℝ)) * ∫⁻ p in S41.quadrant, F (t * p.1, t * p.2) := by
  rw [lint_quad hF, lint_quad (F := fun p => F (t * p.1, t * p.2)) (by fun_prop), lint_Ioi_scale ht]
  simp_rw [lint_Ioi_scale ht (fun b => F (t * _, b))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, Real.rpow_two, sq]

def expo (α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * p.1 + β * p.2)))

theorem expo_meas (α β : ℝ) : Measurable (expo α β) := by unfold expo; fun_prop

/-- **Uniqueness of the Laplace transform on the quadrant.** -/
theorem quad_ext {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfin : ∫⁻ p in S41.quadrant, expo 1 1 p * f p ≠ ⊤)
    (h : ∀ α β : ℝ, 1 ≤ α → 1 ≤ β → ∫⁻ p in S41.quadrant, expo α β p * f p = ∫⁻ p in S41.quadrant, expo α β p * g p) :
    f =ᵐ[volume.restrict S41.quadrant] g := by
  set Q := volume.restrict S41.quadrant with hQ
  let φ : ℝ × ℝ → Fin 2 → ℝ≥0∞ := fun p => ![ENNReal.ofReal p.1, ENNReal.ofReal p.2]
  have hφ : Measurable φ := measurable_pi_iff.2 fun i => by fin_cases i <;> simp [φ] <;> fun_prop
  let ψ : (Fin 2 → ℝ≥0∞) → ℝ × ℝ := fun v => ((v 0).toReal, (v 1).toReal)
  have hψ : Measurable ψ := by fun_prop
  have hw := expo_meas 1 1
  have hmf : Measurable (expo 1 1 * f) := hw.mul hf
  have hmg : Measurable (expo 1 1 * g) := hw.mul hg
  have hfin' : ∫⁻ p, (expo 1 1 * g) p ∂Q ≠ ⊤ := by
    have := h 1 1 le_rfl le_rfl; rw [this] at hfin; exact hfin
  have i1 : IsFiniteMeasure (Q.withDensity (expo 1 1 * f)) := isFiniteMeasure_withDensity hfin
  have i2 : IsFiniteMeasure (Q.withDensity (expo 1 1 * g)) := isFiniteMeasure_withDensity hfin'
  have key : ∀ {u : ℝ × ℝ → ℝ≥0∞}, Measurable u → ∀ k : Fin 2 → ℕ,
      ∫⁻ x, MoT.POIA.nexp (∑ i, k i * x i) ∂(Q.withDensity (expo 1 1 * u)).map φ =
        ∫⁻ p, expo (k 0 + 1) (k 1 + 1) p * u p ∂Q := by
    intro u hu k
    have hm : Measurable fun x : Fin 2 → ℝ≥0∞ => MoT.POIA.nexp (∑ i, k i * x i) := by fun_prop
    rw [lintegral_map hm hφ, lintegral_withDensity_eq_lintegral_mul _ (hw.mul hu)
      (g := fun p => MoT.POIA.nexp (∑ i, k i * φ p i)) (hm.comp hφ)]
    refine lintegral_congr_ae ?_
    filter_upwards [quad_pos] with p hp
    have e : ∑ i, (k i : ℝ≥0∞) * φ p i = ENNReal.ofReal (k 0 * p.1 + k 1 * p.2) := by
      rw [Fin.sum_univ_two, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hp.1.le) (mul_nonneg (Nat.cast_nonneg _) hp.2.le),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
      rfl
    simp only [Pi.mul_apply]
    rw [e, MoT.POIA.nexp_ofReal (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1.le) (mul_nonneg (Nat.cast_nonneg _) hp.2.le)),
      mul_right_comm]
    congr 1
    simp only [expo]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h1 : (Q.withDensity (expo 1 1 * f)).map φ = (Q.withDensity (expo 1 1 * g)).map φ := by
    have := Measure.isFiniteMeasure_map (Q.withDensity (expo 1 1 * f)) φ
    have := Measure.isFiniteMeasure_map (Q.withDensity (expo 1 1 * g)) φ
    refine MoT.POIA.ext_pi fun k => ?_
    rw [key hf, key hg]
    exact h _ _ (by simp) (by simp)
  have back : ∀ u : ℝ × ℝ → ℝ≥0∞, ((Q.withDensity u).map φ).map ψ = Q.withDensity u := by
    intro u
    rw [Measure.map_map hψ hφ]
    conv_rhs => rw [← Measure.map_id (μ := Q.withDensity u)]
    refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
    filter_upwards [quad_pos] with p hp
    simp [φ, ψ, ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal hp.2.le]
  have h2 : Q.withDensity (expo 1 1 * f) = Q.withDensity (expo 1 1 * g) := by rw [← back, h1, back]
  have h3 := (withDensity_eq_iff hmf.aemeasurable hmg.aemeasurable hfin).1 h2
  filter_upwards [h3] with p hp
  exact (ENNReal.mul_right_inj (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 hp

section
variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

/-- The exponent and the Laplace transform of `n₁`. -/
def EE (n3 : ℝ → ℝ → ℝ≥0∞) (α β : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in S41.quadrant, ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) * n3 p.1 p.2
def LL (n1 : ℝ → ℝ → ℝ≥0∞) (α β : ℝ) : ℝ≥0∞ := ∫⁻ p in S41.quadrant, expo α β p * n1 p.1 p.2

theorem EE_LL (hM : S42.Masses n1 n3 c) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : 0 < α + β) :
    EE n3 α β ≠ 0 ∧ EE n3 α β ≠ ⊤ ∧ LL n1 α β = (EE n3 α β)⁻¹ := by
  obtain ⟨Φ, h0, h3, h1⟩ := hM.exponent α β ha hb hab
  have m1 := hM.meas1
  have m3 := hM.meas3
  have e3 : EE n3 α β = ENNReal.ofReal Φ := by
    rw [EE, lint_quad (F := fun p => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) * n3 p.1 p.2)
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2)))).mul m3)]
    exact h3
  have e1 : LL n1 α β = ENNReal.ofReal Φ⁻¹ := by
    rw [LL, lint_quad (F := fun p => expo α β p * n1 p.1 p.2) ((expo_meas α β).mul m1)]
    exact h1
  rw [e3, e1, ENNReal.ofReal_inv_of_pos h0]
  exact ⟨by simpa using h0, ENNReal.ofReal_ne_top, rfl⟩

theorem EE_symm (hM : S42.Masses n1 n3 c) (α β : ℝ) : EE n3 α β = EE n3 β α := by
  have m3 := hM.meas3
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) * n3 p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2)))).mul m3
  rw [EE, ← lint_quad_swap hm, EE]
  refine lintegral_congr_ae ?_
  filter_upwards [hM.symm] with p hp
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hp, add_comm]

theorem EE_scale (hM : S42.Masses n1 n3 c) {t : ℝ} (ht : 0 < t) (α β : ℝ) :
    EE n3 (t * α) (t * β) = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * EE n3 α β := by
  have m3 := hM.meas3
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) * n3 p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2)))).mul m3
  have h : EE n3 α β = ENNReal.ofReal (t ^ (2 : ℝ)) * (ENNReal.ofReal (t ^ (-5 / 2 : ℝ)) * EE n3 (t * α) (t * β)) := by
    rw [EE, lint_quad_scale ht hm, EE, ← lintegral_const_mul' (ENNReal.ofReal (t ^ (-5 / 2 : ℝ))) _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hM.scale t ht] with p hp
    rw [hp, mul_left_comm, show α * (t * p.1) + β * (t * p.2) = t * α * p.1 + t * β * p.2 by ring]
  rw [h, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add ht, ← Real.rpow_add ht]
  norm_num

theorem LL_finite (hM : S42.Masses n1 n3 c) : LL n1 1 1 ≠ ⊤ := by
  obtain ⟨h0, _, h⟩ := EE_LL hM zero_le_one zero_le_one (by norm_num)
  rw [h]; exact ENNReal.inv_ne_top.2 h0

theorem n1_symm (hM : S42.Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.2 p.1 = n1 p.1 p.2 := by
  have m1 := hM.meas1
  have h : ∀ α β, ∫⁻ p in S41.quadrant, expo α β p * n1 p.2 p.1 = LL n1 β α := fun α β => by
    rw [LL, ← lint_quad_swap (F := fun p => expo β α p * n1 p.1 p.2) ((expo_meas β α).mul m1)]
    refine lintegral_congr fun p => ?_
    simp only [expo, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  refine quad_ext (f := fun p => n1 p.2 p.1) (g := fun p => n1 p.1 p.2) (m1.comp measurable_swap) m1
    (by rw [h]; exact LL_finite hM) fun α β ha hb => ?_
  rw [h, (EE_LL hM (by linarith) (by linarith) (by linarith)).2.2, EE_symm hM,
    ← (EE_LL hM (by linarith) (by linarith) (by linarith)).2.2, LL]

theorem n1_scale (hM : S42.Masses n1 n3 c) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n1 (t * p.1) (t * p.2) = ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) * n1 p.1 p.2 := by
  have m1 := hM.meas1
  have h2 : ∀ α β, LL n1 α β = ENNReal.ofReal (t ^ (2 : ℝ)) * ∫⁻ p in S41.quadrant, expo (t * α) (t * β) p * n1 (t * p.1) (t * p.2) :=
    fun α β => by
    rw [LL, lint_quad_scale ht (F := fun p => expo α β p * n1 p.1 p.2) ((expo_meas α β).mul m1)]
    congr 1
    refine lintegral_congr fun p => ?_
    simp only [expo]
    rw [show α * (t * p.1) + β * (t * p.2) = t * α * p.1 + t * β * p.2 by ring]
  have h : ∀ α β, 0 < α → 0 < β → ∫⁻ p in S41.quadrant, expo α β p * n1 (t * p.1) (t * p.2) =
      ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) * LL n1 α β := by
    intro α β ha hb
    have e1 := h2 (α / t) (β / t)
    rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne'] at e1
    have e2 := EE_scale hM ht (α / t) (β / t)
    rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne'] at e2
    have p1 := div_pos ha ht
    have p2 := div_pos hb ht
    have e3 := (EE_LL hM p1.le p2.le (by linarith)).2.2
    have e4 := (EE_LL hM ha.le hb.le (by linarith)).2.2
    have e5 : LL n1 (α / t) (β / t) = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * LL n1 α β := by
      rw [e4, e2, e3, ENNReal.mul_inv (Or.inr (EE_LL hM p1.le p2.le (by linarith)).2.1) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simpa using Real.rpow_pos_of_pos ht _) ENNReal.ofReal_ne_top, one_mul]
    rw [e5] at e1
    have e6 := congrArg (fun x => ENNReal.ofReal (t ^ (-2 : ℝ)) * x) e1
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add ht, ← Real.rpow_add ht] at e6
    norm_num at e6
    rw [← e6]; norm_num
  refine quad_ext (f := fun p => n1 (t * p.1) (t * p.2)) (g := fun p => ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) * n1 p.1 p.2)
    (m1.comp (f := fun p : ℝ × ℝ => (t * p.1, t * p.2)) (by fun_prop)) (m1.const_mul _)
    (by rw [h 1 1 one_pos one_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (LL_finite hM)) fun α β ha hb => ?_
  rw [h α β (by linarith) (by linarith), LL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun p => mul_left_comm _ _ _

end

end CriticalFK.P453
