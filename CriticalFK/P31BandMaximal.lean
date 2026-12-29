import CriticalFK.P31BandGrid

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

/-- A positive Poisson band, centered by its mean, is uniformly controlled on
a compact time interval. This estimate also applies at the critical index. -/
lemma band_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {μ : Measure ℝ} [SigmaFinite μ] {B : Set ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P) (hm : Measurable N)
    (hB : MeasurableSet B) (hB0 : μ B ≠ ⊤)
    (hB1 : ∫⁻ x in B, ENNReal.ofReal x ∂μ ≠ ⊤)
    (hB2 : ∫⁻ x in B, ENNReal.ofReal x ^ 2 ∂μ ≠ ⊤)
    (T : ℝ≥0) (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    P {ω | (∀ t, bandMass (N ω) B t ≠ ⊤) ∧ N ω ({0} ×ˢ B) = 0 ∧
      ∃ t ≤ T, 2 * a ≤ |centeredBand μ B (N ω) t|} ≤
      ENNReal.ofReal (2 * T * bandVariance μ B / a ^ 2) := by
  have hb : 0 ≤ bandMean μ B := ENNReal.toReal_nonneg
  have hv : 0 ≤ bandVariance μ B := ENNReal.toReal_nonneg
  obtain ⟨K, hK⟩ := exists_nat_ge ((T : ℝ) * bandMean μ B / a + 1)
  have hK1 : (1 : ℝ) ≤ K :=
    le_trans (le_add_of_nonneg_left (div_nonneg (mul_nonneg T.2 hb) ha.le)) hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hKn : (K : ℝ≥0) ≠ 0 := by exact_mod_cast hK0.ne'
  let h : ℝ≥0 := T / K
  have hh0 : 0 < h := div_pos hT (pos_iff_ne_zero.mpr hKn)
  have hKh : (K : ℝ≥0) * h = T := mul_div_cancel₀ _ hKn
  have hbh : (h : ℝ) * bandMean μ B ≤ a := by
    have he : (T : ℝ) * bandMean μ B / a ≤ K :=
      (le_add_of_nonneg_right one_pos.le).trans hK
    rw [div_le_iff₀ ha] at he
    change (T : ℝ) / (K : ℝ) * bandMean μ B ≤ a
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    linarith
  refine le_trans (measure_mono ?_)
    ((band_grid hN hm hB hB0 hB1 hB2 h (K + 1) ha).trans
      (ENNReal.ofReal_le_ofReal ?_))
  swap
  · have he : (h : ℝ) * K = T := by
      have he := congrArg NNReal.toReal hKh
      simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_comm] using he
    have hhT : (h : ℝ) ≤ T := he ▸ le_mul_of_one_le_right h.2 hK1
    have hlen : ((K + 1 : ℕ) : ℝ) * h ≤ 2 * T := by
      push_cast
      nlinarith
    apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    calc
      ((K + 1 : ℕ) : ℝ) * (h * bandVariance μ B) =
          (((K + 1 : ℕ) : ℝ) * h) * bandVariance μ B := by ring
      _ ≤ (2 * T) * bandVariance μ B := mul_le_mul_of_nonneg_right hlen hv
  rintro ω ⟨hfin, hzero, t, ht, hbig⟩
  by_contra hcon
  simp only [mem_setOf_eq, not_exists, not_and, not_le] at hcon
  let D : ℝ≥0 → ℝ := centeredBand μ B (N ω)
  have hgrid : ∀ k : ℕ, D (k * h) = ∑ j ∈ Finset.range k,
      ((∫⁻ z in Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) ×ˢ B,
        ENNReal.ofReal z.2 ∂N ω).toReal - h * bandMean μ B) := by
    intro k
    induction k with
    | zero =>
      have hz : bandMass (N ω) B 0 = 0 := by
        apply setLIntegral_measure_zero
        convert hzero using 2
        ext z
        simp
      simp [D, centeredBand, hz]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle : (k : ℝ≥0) * h ≤ (k + 1 : ℕ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.le_succ) zero_le
      have hsplit : bandMass (N ω) B ((k + 1 : ℕ) * h) = bandMass (N ω) B (k * h) +
          ∫⁻ z in Ioc ((k : ℝ≥0) * h) ((k + 1 : ℕ) * h) ×ˢ B,
            ENNReal.ofReal z.2 ∂N ω := by
        unfold bandMass
        rw [← Iic_union_Ioc_eq_Iic hle, union_prod, lintegral_union (measurableSet_Ioc.prod hB)]
        exact Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
      have hfin2 := hfin ((k + 1 : ℕ) * h)
      rw [hsplit, ENNReal.add_ne_top] at hfin2
      dsimp [D, centeredBand]
      rw [hsplit, ENNReal.toReal_add hfin2.1 hfin2.2]
      push_cast
      ring
  have hmono : ∀ s s', s ≤ s' → (bandMass (N ω) B s).toReal ≤
      (bandMass (N ω) B s').toReal := fun s s' hs =>
    ENNReal.toReal_mono (hfin s') (lintegral_mono'
      (Measure.restrict_mono (prod_mono (Iic_subset_Iic.mpr hs) subset_rfl) le_rfl) le_rfl)
  let k : ℕ := ⌊t / h⌋₊
  have hk1 : (k : ℝ≥0) * h ≤ t := by
    have he := Nat.floor_le (zero_le : 0 ≤ t / h)
    rwa [le_div_iff₀ hh0] at he
  have hk2 : t ≤ (k + 1 : ℕ) * h := by
    have he := (Nat.lt_floor_add_one (t / h)).le
    rw [div_le_iff₀ hh0] at he
    exact_mod_cast he
  have hkK : k ≤ K := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hh0, hKh]
    exact ht
  have h1 := hcon k (hkK.trans K.le_succ)
  have h2 := hcon (k + 1) (Nat.succ_le_succ hkK)
  rw [← hgrid, abs_lt] at h1 h2
  have hk1' : (k : ℝ) * h ≤ t := by exact_mod_cast hk1
  have hk2' : (t : ℝ) ≤ ((k : ℝ) + 1) * h := by exact_mod_cast hk2
  have hup : D t ≤ D ((k + 1 : ℕ) * h) + h * bandMean μ B := by
    have he := hmono _ _ hk2
    dsimp [D, centeredBand]
    push_cast at he ⊢
    nlinarith [mul_le_mul_of_nonneg_right hk1' hb]
  have hlo : D (k * h) - h * bandMean μ B ≤ D t := by
    have he := hmono _ _ hk1
    dsimp [D, centeredBand]
    push_cast at he ⊢
    nlinarith [mul_le_mul_of_nonneg_right hk2' hb]
  have he : |D t| < 2 * a := by
    rw [abs_lt]
    constructor <;> linarith [h1.1, h2.2]
  exact he.not_ge hbig

end CriticalFK.P31
