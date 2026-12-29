import CriticalFK.P452Pos
import CriticalFK.P452Law

/-! P452: the weights in (C2); the kernels live on the good chains. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses IsChainKernel IsBeadKernel freeChain lens)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : L → Measure (Chain L)}

theorem test_set {T : Type} [MeasurableSpace T] {A : Set T} (hA : MeasurableSet A) (m : Measure T) : ∫⁻ y, A.indicator (1 : T → ℝ≥0∞) y ∂m = m A := lintegral_indicator_one hA

theorem ae_of_tests {f g : L → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ G : L → ℝ≥0∞, Measurable G → ∫⁻ p in S41.quadrant, G p * f p = ∫⁻ p in S41.quadrant, G p * g p) : ∀ᵐ p ∂volume.restrict S41.quadrant, f p = g p := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg fun s hs _ => ?_
  have h1 := h (s.indicator 1) (measurable_one.indicator hs)
  have e : ∀ f : L → ℝ≥0∞, (fun p => s.indicator (1 : L → ℝ≥0∞) p * f p) = s.indicator f := fun f => by
    funext p; by_cases hp : p ∈ s <;> simp [hp]
  rw [e, e, lintegral_indicator hs, lintegral_indicator hs] at h1
  exact h1

theorem meas_test (hQ : Measurable Q) {F : Chain L → ℝ≥0∞} (hF : Measurable F) : Measurable fun p => ∫⁻ y, F y ∂Q p :=
  (Measure.measurable_lintegral hF).comp hQ

theorem mk_test {F : Chain L → ℝ≥0∞} (hF : Measurable F) : Measurable fun r : S42.LChain => F (Chain.mk r) := hF.comp Chain.measurable_mk

/-! ## The weights in (C2) -/

/-- `∫ (l+m)^{-2} n₁(m,t) Q_{m,t}(F) dm`. -/
def R (n1 : ℝ → ℝ → ℝ≥0∞) (Q : L → Measure (Chain L)) (F : Chain L → ℝ≥0∞) (p : L) : ℝ≥0∞ :=
  ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * (n1 m p.2 * ∫⁻ y, F y ∂Q (m, p.2))

theorem meas_term (h1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hQ : Measurable Q) {F : Chain L → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : L × ℝ => ENNReal.ofReal ((q.1.1 + q.2) ^ (-2 : ℝ)) * (n1 q.2 q.1.2 * ∫⁻ y, F y ∂Q (q.2, q.1.2)) := by
  have m1 : Measurable fun q : L × ℝ => (q.2, q.1.2) := measurable_snd.prodMk measurable_fst.snd
  exact (((measurable_fst.fst.add measurable_snd).pow_const _).ennreal_ofReal).mul ((h1.comp m1).mul ((meas_test hQ hF).comp m1))

theorem meas_R (h1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hQ : Measurable Q) {F : Chain L → ℝ≥0∞} (hF : Measurable F) : Measurable (R n1 Q F) :=
  (meas_term h1 hQ hF).lintegral_prod_right'

theorem meas_GR (h1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hQ : Measurable Q) {G : L → ℝ≥0∞} {F : Chain L → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) :
    Measurable fun p : ℝ × ℝ => G p * R n1 Q F p := hG.mul (meas_R h1 hQ hF)

theorem bead_rhs (h1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hQ : IsChainKernel n1 n3 Q) {G : L → ℝ≥0∞} {F : Chain L → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) :
    ∫⁻ l in Ioi 0, ∫⁻ r, ENNReal.ofReal ((l + (lens r).1) ^ (-2 : ℝ)) * (G (l, (lens r).2) * F (Chain.mk r)) ∂freeChain n3 =
      ∫⁻ p in S41.quadrant, G p * R n1 Q F p := by
  have mT := meas_term h1 hQ.meas hF
  rw [quad_prod, lintegral_prod _ (meas_GR h1 hQ.meas hG hF).aemeasurable]
  refine lintegral_congr fun l => ?_
  have mG' : Measurable fun q : L => ENNReal.ofReal ((l + q.1) ^ (-2 : ℝ)) * G (l, q.2) :=
    (((measurable_fst.const_add l).pow_const _).ennreal_ofReal).mul (hG.comp (measurable_const.prodMk measurable_snd))
  have h := hQ.eq _ F mG' hF
  simp only [mul_assoc] at h
  have m2 : Measurable fun q : L => n1 q.1 q.2 * (ENNReal.ofReal ((l + q.1) ^ (-2 : ℝ)) * (G (l, q.2) * ∫⁻ y, F y ∂Q q)) := by
    have := h1.mul (mG'.mul (meas_test hQ.meas hF))
    simpa only [Pi.mul_def, mul_assoc] using this
  rw [h, quad_prod, lintegral_prod_symm _ m2.aemeasurable]
  refine lintegral_congr fun t => ?_
  have m3 : Measurable fun m : ℝ => ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * (n1 m t * ∫⁻ y, F y ∂Q (m, t)) :=
    mT.comp (measurable_const.prodMk measurable_id : Measurable fun m : ℝ => ((l, t), m))
  show _ = G (l, t) * ∫⁻ m in Ioi 0, ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * (n1 m t * ∫⁻ y, F y ∂Q (m, t))
  rw [← lintegral_const_mul _ m3]
  exact lintegral_congr fun m => by ring

theorem R_one (hQ : ∀ p, IsProbabilityMeasure (Q p)) (p : L) :
    R n1 Q (fun _ => 1) p = ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2 := by
  unfold R; simp

/-! ## The kernels live on the good chains -/

theorem bad_test : Measurable (goodCᶜ.indicator (1 : Chain L → ℝ≥0∞)) := measurable_one.indicator measurableSet_goodC.compl

theorem chain_good (M : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) : ∀ᵐ p ∂volume.restrict S41.quadrant, Q p goodCᶜ = 0 := by
  have h := hQ.eq (fun _ => 1) _ measurable_const bad_test
  simp only [one_mul, lintegral_indicator_one measurableSet_goodC.compl] at h
  have h0 : ∫⁻ r, goodCᶜ.indicator (1 : Chain L → ℝ≥0∞) (Chain.mk r) ∂freeChain n3 = 0 := by
    rw [lintegral_eq_zero_iff (mk_test bad_test)]
    filter_upwards [free_good M] with r hr
    have hg : Chain.mk r ∈ goodC := goodC_mk.2 hr
    exact indicator_of_notMem (notMem_compl_iff.2 hg) _
  have m1 : Measurable fun p : L => n1 p.1 p.2 * Q p goodCᶜ := M.meas1.mul ((Measure.measurable_coe measurableSet_goodC.compl).comp hQ.meas)
  rw [h0, eq_comm, lintegral_eq_zero_iff m1] at h
  filter_upwards [h, n1_pos M] with p h1 h2
  exact (mul_eq_zero.1 h1).resolve_left h2

/-- An almost sure property of `(m,t)` holds for almost all `(l,t)` and then almost all `m`. -/
theorem ae_row {P : L → Prop} (h : ∀ᵐ p ∂volume.restrict S41.quadrant, P p) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ m ∂(volume : Measure ℝ).restrict (Ioi 0), P (m, p.2) := by
  rw [quad_prod] at h ⊢
  have h1 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  exact Measure.quasiMeasurePreserving_snd.ae h1

theorem bead_ae (M : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) (hB : IsBeadKernel n3 B) : ∃ b : ℝ≥0∞, 0 < b ∧ b < ⊤ ∧
    ∀ F : Chain L → ℝ≥0∞, Measurable F → ∀ᵐ p ∂volume.restrict S41.quadrant, n3 p.1 p.2 * ∫⁻ y, F y ∂B p = b * R n1 Q F p := by
  obtain ⟨b, h0, h1, h2⟩ := hB.eq
  refine ⟨b, h0, h1, fun F hF => ae_of_tests (M.meas3.mul (meas_test hB.meas hF)) ((meas_R M.meas1 hQ.meas hF).const_mul b) fun G hG => ?_⟩
  have h3 := h2 G F hG hF
  rw [bead_rhs M.meas1 hQ hG hF, ← lintegral_const_mul _ (meas_GR M.meas1 hQ.meas hG hF)] at h3
  refine (lintegral_congr fun p => ?_).trans (h3.trans (lintegral_congr fun p => ?_)) <;> ring

theorem ratio {n b c R R₁ : ℝ≥0∞} (h : n * b = c * R) (h1 : n = c * R₁) (n0 : n ≠ 0) (nt : n ≠ ⊤) (c0 : c ≠ 0) (ct : c ≠ ⊤) : b = R / R₁ := by
  have h2 : b = c * R / n := by rw [← h, mul_comm n b, ENNReal.mul_div_cancel_right n0 nt]
  rw [h2, h1, ENNReal.mul_div_mul_left _ _ c0 ct]

theorem bead_good (M : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) (hB : IsBeadKernel n3 B) : ∀ᵐ p ∂volume.restrict S41.quadrant, B p goodCᶜ = 0 := by
  obtain ⟨b, -, -, h⟩ := bead_ae M hQ hB
  filter_upwards [h _ bad_test, ae_row (chain_good M hQ), n3_pos M] with p h1 h2 h3
  have h4 : R n1 Q (goodCᶜ.indicator 1) p = 0 := by
    unfold R
    refine (lintegral_congr_ae (h2.mono fun m hm => ?_)).trans lintegral_zero
    simp only [lintegral_indicator_one measurableSet_goodC.compl, hm, mul_zero]
  rw [h4, mul_zero, lintegral_indicator_one measurableSet_goodC.compl] at h1
  exact (mul_eq_zero.1 h1).resolve_left h3

end CriticalFK.P452
