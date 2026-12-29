import CriticalFK.P357Level
import CriticalFK.P209Read
import CriticalFK.P211Shift

/-! Two facts on the first layer of a constant field in a bounded window: both labels occur, and the layer
moves with a shift of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint CriticalFK.S10
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P201

theorem gff_chars {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Chars (gffLaw U fun _ => c) (fun _ => c) U := fun φ => by
  rw [P202.gff_char_const (adm hU) c φ, integral_const_mul]; rfl

/-- Not all labels are one number other than the mean. -/
theorem not_all (h1 : U6_1a) {U : Window} (hU : Bornology.IsBounded (points U)) (hD : IsDirichletDomain U)
    (hT : P209.Tame U) (c : ℝ) {v : ℝ} (hv : v ≠ c) :
    ∀ᵐ h ∂gffLaw U fun _ => c, ¬ ∀ i, CellIndex U (P202.tv U c h) i → (P202.tv U c h).label i = v := by
  have h0 := g2_pos
  have hg := gap_pos
  have hP := gff_prob hU c
  have hR : IsRev U (gffLaw U fun _ => c) {c - g2, c + g2} (P202.tv U c) :=
    tv_rev hU (h1.2.1 U hD c g2 g2 h0 h0 (by unfold g2; linarith)).1
  have hS : ({c - g2, c + g2} : Set ℝ).Finite := (Set.finite_singleton _).insert _
  set μ := gffLaw U fun _ => c with hμ
  set N : Set (Fld U) := {h | ∀ i, CellIndex U (P202.tv U c h) i → (P202.tv U c h).label i = v} with hN
  suffices hz : μ N = 0 from measure_eq_zero_iff_ae_notMem.1 hz
  have hd : 0 < (v - c) ^ 2 / 4 := by have := sq_pos_of_ne_zero (sub_ne_zero.2 hv); linarith
  have key : ∀ m : ℕ, ENNReal.ofReal ((v - c) ^ 2 / 4) * μ N ≤ 4 * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m
    obtain ⟨hs, hM, hq⟩ := P209.pick_ok hT m
    set ψ := P209.tt (P209.pick m U) with hψ
    let φ : Test U := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hs⟩
    have hq' : gv (U : Set ℂ) φ ≤ (1 / 2 : ℝ) ^ m := hq
    have e1 : ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, c * φ z) ^ 2) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      rw [chars_sq hU le_rfl (gff_chars hU c) φ]; exact ENNReal.ofReal_le_ofReal hq'
    have e2 : ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, layerMean U (P202.tv U c h) z * φ z) ^ 2) ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      rw [rev_sq hU hS hR φ]
      refine (lintegral_mono fun h => ENNReal.ofReal_le_ofReal
        ((gv_mono hU (off_le _ _) le_rfl φ).trans hq')).trans ?_
      simp
    have m1 : Measurable fun h : Fld U => ENNReal.ofReal ((h φ - ∫ z, c * φ z) ^ 2) :=
      (((LQGMetric.measurable_distOn_apply φ).sub_const _).pow_const 2).ennreal_ofReal
    have m2 : Measurable fun h : Fld U => ENNReal.ofReal ((h φ - ∫ z, layerMean U (P202.tv U c h) z * φ z) ^ 2) := by
      have a := (meas_int (f := fun q : Layer × ℂ => layerMean U q.1 q.2)
        (meas_lm measurable_const measurable_fst measurable_snd) φ).comp hR.meas
      exact (((LQGMetric.measurable_distOn_apply φ).sub a).pow_const 2).ennreal_ofReal
    let f : Fld U → ℝ≥0∞ := fun h => 2 * ENNReal.ofReal ((h φ - ∫ z, c * φ z) ^ 2) +
      2 * ENNReal.ofReal ((h φ - ∫ z, layerMean U (P202.tv U c h) z * φ z) ^ 2)
    have hf : Measurable f := (m1.const_mul 2).add (m2.const_mul 2)
    have h3 : μ N ≤ μ {h | ENNReal.ofReal ((v - c) ^ 2 / 4) ≤ f h} := by
      refine measure_mono_ae ?_
      filter_upwards [hR.reg] with h hr hh
      have hh' : ∀ i, CellIndex U (P202.tv U c h) i → (P202.tv U c h).label i = v := hh
      have k1 : ∫ z, layerMean U (P202.tv U c h) z * φ z = v * mass ψ := by
        have : v * mass ψ = ∫ z, v * φ z := (integral_const_mul _ _).symm
        rw [this]
        have hn : ∀ᵐ z ∂volume, z ∉ (P202.tv U c h).trace ∩ points U := measure_eq_zero_iff_ae_notMem.1 hr.2.2.1
        refine integral_congr_ae ?_
        filter_upwards [hn] with z hz
        by_cases hw : z ∈ points U
        · have hz1 : z ∈ off U (P202.tv U c h) := mem_off.2 ⟨hw, fun h => hz ⟨h, hw⟩⟩
          show _ * φ z = v * φ z
          rw [layerMean_eq, ite_eq_left hz1, hh' _ (ix_spec hz1).1]
        · have : φ z = 0 := by
            by_contra h
            exact hw (hs (subset_tsupport _ h))
          show _ * φ z = v * φ z
          rw [this, mul_zero, mul_zero]
      have k2 : ∫ z, c * φ z = c * mass ψ := integral_const_mul _ _
      show ENNReal.ofReal _ ≤ 2 * ENNReal.ofReal _ + 2 * ENNReal.ofReal _
      rw [k1, k2, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k3 : (v - c) ^ 2 * (1 / 4) ≤ (v - c) ^ 2 * mass ψ ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith [sq_nonneg ((h φ - c * mass ψ) + (h φ - v * mass ψ))]
    calc _ ≤ ENNReal.ofReal ((v - c) ^ 2 / 4) * μ {h | ENNReal.ofReal ((v - c) ^ 2 / 4) ≤ f h} := by gcongr
      _ ≤ ∫⁻ h, f h ∂μ := mul_meas_ge_le_lintegral₀ hf.aemeasurable _
      _ = 2 * ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, c * φ z) ^ 2) ∂μ +
          2 * ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, layerMean U (P202.tv U c h) z * φ z) ^ 2) ∂μ := by
          show ∫⁻ h, (_ + _) ∂μ = _
          rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
      _ ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) + 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by gcongr
      _ = _ := by rw [← add_mul]; norm_num
  have hl : Tendsto (fun m : ℕ => 4 * ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 (4 * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by norm_num))
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rwa [ENNReal.ofReal_zero] at this
  rw [mul_zero] at hl
  have h4 := le_antisymm (ge_of_tendsto' hl key) bot_le
  exact (mul_eq_zero.1 h4).resolve_left (ENNReal.ofReal_pos.2 hd).ne'

/-- **Both labels occur.** -/
theorem both_labels (h1 : U6_1a) {U : Window} (hU : Bornology.IsBounded (points U)) (hD : IsDirichletDomain U)
    (hT : P209.Tame U) (c : ℝ) : ∀ᵐ h ∂gffLaw U fun _ => c,
      (∃ i, CellIndex U (P202.tv U c h) i ∧ (P202.tv U c h).label i = c - g2) ∧
        ∃ i, CellIndex U (P202.tv U c h) i ∧ (P202.tv U c h).label i = c + g2 := by
  have h0 := g2_pos
  have hg := gap_pos
  have hR : IsRev U (gffLaw U fun _ => c) {c - g2, c + g2} (P202.tv U c) :=
    tv_rev hU (h1.2.1 U hD c g2 g2 h0 h0 (by unfold g2; linarith)).1
  filter_upwards [hR.lab, not_all h1 hU hD hT c (v := c - g2) (by linarith),
    not_all h1 hU hD hT c (v := c + g2) (by linarith)] with h hl a b
  push Not at a b
  obtain ⟨i, hi, hi'⟩ := a
  obtain ⟨j, hj, hj'⟩ := b
  exact ⟨⟨j, hj, (hl j hj).resolve_right hj'⟩, i, hi, (hl i hi).resolve_left hi'⟩

/-- **The layer of the shifted field.** -/
theorem layer_shift (h1 : U6_1a) {W : Window} (hW : IsDirichletDomain W) (c s : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => c), (P202.tv W (c + s) (shift T s)).trace = (P202.tv W c T).trace ∧
      ∀ n, CellIndex W (P202.tv W c T) n → (P202.tv W (c + s) (shift T s)).label n = (P202.tv W c T).label n + s := by
  have h0 := g2_pos
  have hg := gap_pos
  have ha := P202.admissible_of_dirichlet hW
  have hF := (h1.2.1 W hW c g2 g2 h0 h0 (by unfold g2; linarith)).1
  have hu := (h1.2.1 W hW (c + s) g2 g2 h0 h0 (by unfold g2; linarith)).2 _ (P211.up_map ha s hF).2
  have hG : Measurable fun T : Fld W => P211.upL s (twoValued W c g2 g2 (shift T (-s))) :=
    (P211.measurable_upL _).comp (hF.1.comp (P211.meas_shift _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu
  rw [← P211.gff_up ha] at h
  filter_upwards [ae_of_ae_map (P211.meas_shift _).aemeasurable h] with T hT
  simp only [id, P211.shift_back] at hT
  exact ⟨hT.1.symm, fun n hn => (hT.2 n hn).symm⟩

end CriticalFK.P357
