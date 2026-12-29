import CriticalFK.P452Weight

/-! P452: **`Q10_kernels`**: uniqueness of the kernels of a chain and of a bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses IsChainKernel IsBeadKernel freeChain lens)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : L → Measure (Chain L)}

/-! ## Uniqueness -/

theorem Q10_kernels_of (h : CriticalFK.S42.Q10_masses) : CriticalFK.S42.Q10_kernels := by
  intro n1 n3 n1' n3' c c' Q Q' B B' M M' hQ hQ' hB hB'
  obtain ⟨k, hk, -, hm⟩ := h n1 n3 n1' n3' c c' M M'
  have k0 : ENNReal.ofReal k⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hk)).ne'
  have kt : ENNReal.ofReal k⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : ∀ᵐ p ∂volume.restrict S41.quadrant, Q' p = Q p := by
    refine ae_ext hQ.prob hQ'.prob (chain_good M hQ) (chain_good M' hQ') fun A hA => ?_
    have mA : Measurable (A.indicator (1 : Chain L → ℝ≥0∞)) := measurable_one.indicator hA
    have h1 : ∀ᵐ p ∂volume.restrict S41.quadrant, n1' p.1 p.2 * ∫⁻ y, A.indicator (1 : Chain L → ℝ≥0∞) y ∂Q' p =
        ENNReal.ofReal k⁻¹ * (n1 p.1 p.2 * ∫⁻ y, A.indicator (1 : Chain L → ℝ≥0∞) y ∂Q p) := by
      refine ae_of_tests (M'.meas1.mul (meas_test hQ'.meas mA)) ((M.meas1.mul (meas_test hQ.meas mA)).const_mul _) fun G hG => ?_
      have m1 : Measurable fun r : S42.LChain => G (lens r) * A.indicator (1 : Chain L → ℝ≥0∞) (Chain.mk r) := (hG.comp measurable_lens).mul (mk_test mA)
      have h2 := free_scale M hk (hm.mono fun p hp => hp.1) m1 fun r s hrs => by rw [lens_same (mk_eq.1 hrs), hrs]
      have m2 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2 * (G p * ∫⁻ y, A.indicator (1 : Chain L → ℝ≥0∞) y ∂Q p) := M.meas1.mul (hG.mul (meas_test hQ.meas mA))
      rw [hQ.eq G _ hG mA, hQ'.eq G _ hG mA, ← lintegral_const_mul _ m2] at h2
      refine (lintegral_congr fun p => ?_).trans (h2.trans (lintegral_congr fun p => ?_)) <;> ring
    filter_upwards [h1, hm, n1_pos M, n1_fin M] with p a1 a2 a3 a4
    rw [a2.2, mul_assoc, test_set hA, test_set hA] at a1
    exact (ENNReal.mul_right_inj a3 a4.ne).1 ((ENNReal.mul_right_inj k0 kt).1 a1)
  have e2 : ∀ᵐ p ∂volume.restrict S41.quadrant, B' p = B p := by
    refine ae_ext hB.prob hB'.prob (bead_good M hQ hB) (bead_good M' hQ' hB') fun A hA => ?_
    have mA : Measurable (A.indicator (1 : Chain L → ℝ≥0∞)) := measurable_one.indicator hA
    obtain ⟨b, b0, bt, hb⟩ := bead_ae M hQ hB
    obtain ⟨b', b0', bt', hb'⟩ := bead_ae M' hQ' hB'
    have hR : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ F : Chain L → ℝ≥0∞, Measurable F → R n1' Q' F p = ENNReal.ofReal k⁻¹ * R n1 Q F p := by
      filter_upwards [ae_row (hm.and e1)] with p hp F hF
      unfold R
      have m1 : Measurable fun m : ℝ => ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * (n1 m p.2 * ∫⁻ y, F y ∂Q (m, p.2)) :=
        (meas_term M.meas1 hQ.meas hF).comp (measurable_const.prodMk measurable_id : Measurable fun m : ℝ => (p, m))
      rw [← lintegral_const_mul _ m1]
      refine lintegral_congr_ae (hp.mono fun m hm => ?_)
      simp only [hm.1.2, hm.2]; ring
    filter_upwards [hb _ mA, hb _ measurable_const, hb' _ mA, hb' (fun _ => 1) measurable_const, hR, n3_pos M, n3_fin M, n3_pos M', n3_fin M']
      with p a1 a2 a3 a4 a5 g1 g2 g3 g4
    have t1 : ∀ m : Measure (Chain L), IsProbabilityMeasure m → ∫⁻ _, (1 : ℝ≥0∞) ∂m = 1 := fun m _ => by simp
    rw [t1 _ (hB'.prob p), mul_one, a5 _ measurable_const, ← mul_assoc] at a4
    rw [a5 _ mA, ← mul_assoc, test_set hA] at a3
    rw [test_set hA] at a1
    have a2' : n3 p.1 p.2 = b * R n1 Q (fun _ => 1) p := by rw [← a2, t1 _ (hB.prob p), mul_one]
    rw [ratio a1 a2' g1 g2.ne b0.ne' bt.ne, ratio a3 a4 g3 g4.ne (mul_ne_zero b0'.ne' k0) (ENNReal.mul_ne_top bt'.ne kt)]
  filter_upwards [e1, e2] with p h1 h2 using ⟨h1, h2⟩

end CriticalFK.P452
