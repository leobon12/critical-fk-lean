import CriticalFK.P524Plan

/-! P524.Gap4 from I01.L9_8: one narrower traversal test and two-sided ratio
bounds give the three strict tests at every integer offset. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1424

theorem weight_add (ξ : ℝ) (r s : ℤ) :
    S18.weight ξ (r + s) = S18.weight ξ r * S18.weight ξ s := by
  simp only [S18.weight]
  rw [← Real.rpow_add two_pos]
  congr 1; push_cast; ring

/-- Two offset ratios in `[c, K]` control the quotient of the two units. -/
theorem quotient_bounds {x y T u v c K : ℝ} (hT : 0 < T) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hx : c ≤ x / (T * (u * v))) (hx' : x / (T * (u * v)) ≤ K)
    (hy : c ≤ y / (T * u)) (hy' : y / (T * u) ≤ K) :
    c / K * v ≤ x / y ∧ x / y ≤ K / c * v := by
  have hK : 0 < K := hc.trans_le (hx.trans hx')
  have hTu : 0 < T * u := by positivity
  have hTuv : 0 < T * (u * v) := by positivity
  rw [le_div_iff₀ hTuv] at hx
  rw [div_le_iff₀ hTuv] at hx'
  rw [le_div_iff₀ hTu] at hy
  rw [div_le_iff₀ hTu] at hy'
  have hy0 : 0 < y := (by positivity : 0 < c * (T * u)).trans_le hy
  constructor
  · rw [le_div_iff₀ hy0]
    calc c / K * v * y ≤ c / K * v * (K * (T * u)) := by gcongr
      _ = c * (T * (u * v)) := by field_simp
      _ ≤ x := hx
  · rw [div_le_iff₀ hy0]
    calc x ≤ K * (T * (u * v)) := hx'
      _ = K / c * v * (c * (T * u)) := by field_simp
      _ ≤ K / c * v * y := by gcongr

/-- Uniform two-sided bounds of all offset ratios on normalized extractions. -/
theorem ratio_bounds (h : I01.L9_8) (e : I01.QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ c K : ℝ, 0 < c ∧ c < K ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
        (z.val.passage ξ.val 0).DivergingUnits →
        (z.val.comparison ξ D).C 0 < ∞ →
        (z.val.passage ξ.val 0).denominator =
          (fun k => I01.quantileSequence e (z.val.index k)) →
        ∀ r : ℤ, ∀ᶠ k in atTop,
          c ≤ I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) /
            (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val r) ∧
          I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) /
            (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val r) ≤ K := by
  obtain ⟨p, P, hp, hpP, h12⟩ := h.1 e he ξ D hD
  obtain ⟨q, Q, _, hq, hqQ, -, h6⟩ := h.2 e he ξ D hD
  have hQ : 0 < Q := hq.trans hqQ
  have hP : 0 < P := hp.trans hpP
  have hc : 0 < p / Q / 2 := by positivity
  have hcK : p / Q / 2 < P / q + 1 := by
    have h1 : p / Q ≤ P / q := div_le_div₀ hP.le hpP.le hq hqQ.le
    linarith
  refine ⟨p / Q / 2, P / q + 1, hc, hcK, ?_⟩
  intro Ω _ z hdiv hfin hnorm r
  obtain ⟨hlo, hhi, -⟩ := h6 Ω z hdiv hfin hnorm
  have hpos : 0 < (z.val.comparison ξ D).C 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).trans_le hlo
  have hlo' : 1 / Q ≤ ((z.val.comparison ξ D).C 0).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hlo
  have hhi' : ((z.val.comparison ξ D).C 0).toReal ≤ 1 / q :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hhi
  have hev := (h12 Ω z hdiv hpos hfin r).2.2.2
  have h1 : p / Q ≤ p * ((z.val.comparison ξ D).C 0).toReal := by
    rw [div_eq_mul_one_div]; gcongr
  have h2 : P * ((z.val.comparison ξ D).C 0).toReal ≤ P / q := by
    rw [div_eq_mul_one_div P q]; gcongr
  filter_upwards [hev _ hc, hev 1 one_pos] with k hk hk'
  have heq : (I01.ordinaryQuantiles Ω e ξ D).ratio z r k =
      I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) /
        (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val r) := by
    have hd := congrFun hnorm k
    change I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) /
      ((z.val.passage ξ.val 0).denominator k * S18.weight ξ.val r) = _
    rw [hd]
  rw [heq] at hk hk'
  exact ⟨by linarith [hk.1], by linarith [hk'.2]⟩

/-- One traversal test with fixed width and slack, at half the lower level. -/
theorem traversal_test (h : I01.L9_8) (e : I01.QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
        (z.val.passage ξ.val 0).DivergingUnits →
        (z.val.comparison ξ D).C 0 < ∞ →
        (z.val.passage ξ.val 0).denominator =
          (fun k => I01.quantileSequence e (z.val.index k)) →
        ∀ r : ℤ, ∀ᶠ k in atTop,
          ENNReal.ofReal (1 - e.lower + e.lower / 2) ≤
            I01.traversalLaw (((z.val.index k : ℤ) - r).toNat)
              (Ici (ENNReal.ofReal ((1 + e.lower / 2) * d *
                I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat)))) := by
  obtain ⟨hu, hu1, hl, hl1⟩ := he
  let e' : I01.QuantileLevels := ⟨e.upper, e.lower / 2⟩
  obtain ⟨_, _, d, -, -, hd, h6⟩ := h.2 e'
    ⟨hu, hu1, half_pos hl, by change e.lower / 2 < 1; linarith⟩ ξ D hD
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro Ω _ z hdiv hfin hnorm r
  obtain ⟨-, -, hr⟩ := h6 Ω z hdiv hfin hnorm
  obtain ⟨s, hs, -, hev⟩ := hr r
  filter_upwards [hev] with k hk
  have ha : 0 < I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) := S18.A_pos ..
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hk.trans (measure_mono
    (Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal ?_))))
  · change _ ≤ 1 - e.lower / 2 + s
    linarith
  · change _ ≤ (1 + s) * d * I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat)
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    nlinarith [mul_pos hs hd]

/-- The strict exponent gap absorbs a fixed factor over a long block. -/
theorem exists_block {ξ σ B : ℝ} (hσ : σ < ξ) (hB : 0 < B) :
    ∃ m : ℕ, 0 < m ∧ B * S18.weight ξ m < (2 : ℝ) ^ (-σ * m) := by
  have ht := (P381.weight_tendsto (sub_pos.2 hσ)).eventually
    (gt_mem_nhds (inv_pos.2 hB))
  obtain ⟨m, hm, hm0⟩ := (ht.and (eventually_gt_atTop 0)).exists
  refine ⟨m, hm0, ?_⟩
  have hsplit : S18.weight ξ m = S18.weight (ξ - σ) m * (2 : ℝ) ^ (-σ * m) := by
    simp only [S18.weight, Int.cast_natCast]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  have h2 : 0 < (2 : ℝ) ^ (-σ * m) := Real.rpow_pos_of_pos two_pos _
  have h1 : B * S18.weight (ξ - σ) m < 1 := by
    have := mul_lt_mul_of_pos_left hm hB
    rwa [mul_inv_cancel₀ hB.ne'] at this
  rw [hsplit, ← mul_assoc]
  exact mul_lt_of_lt_one_left h2 h1

theorem Gap4_of (h : I01.L9_8) : P524.Gap4 := by
  intro e he ξ D hD
  obtain ⟨c, K, hc, hcK, hratio⟩ := ratio_bounds h e he ξ D hD
  obtain ⟨d, hd, htrav⟩ := traversal_test h e he ξ D hD
  have hK : 0 < K := hc.trans hcK
  have hw : 0 < S18.weight ξ.val 1 := P381.weight_pos _ _
  have hw1 : S18.weight ξ.val 1 < 1 := by
    have hξ : 0 < ξ.val := ξ.property
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by push_cast; linarith)
  -- the bound for the quotient of neighbouring units, with room
  let M : ℝ := K / c / S18.weight ξ.val 1 + 1
  have hM0 : 0 < K / c / S18.weight ξ.val 1 := by positivity
  have hM : 1 < M := by simp only [M]; linarith
  have hl : 0 < e.lower := he.2.2.1
  refine ⟨M, d, e.lower / 2, hM, hd, half_pos hl, half_lt_self hl, ?_⟩
  intro σ _ hσξ
  obtain ⟨m, hm, hblock⟩ := exists_block hσξ (div_pos hK hc)
  refine ⟨m, hm, ?_⟩
  intro Ω _ z hdiv hfin hnorm r
  have hidx : Tendsto z.val.index atTop atTop := z.property.1.1.tendsto_atTop
  filter_upwards [hratio Ω z hdiv hfin hnorm r, hratio Ω z hdiv hfin hnorm (r + 1),
    hratio Ω z hdiv hfin hnorm (r + m), htrav Ω z hdiv hfin hnorm r,
    hidx.eventually_ge_atTop (r.toNat + m + 1)] with k h0 h1 hm' ht hk
  have e1 : ((z.val.index k : ℤ) - (r + 1)).toNat =
      ((z.val.index k : ℤ) - r).toNat - 1 := by omega
  have em : ((z.val.index k : ℤ) - (r + m)).toNat =
      ((z.val.index k : ℤ) - r).toNat - m := by omega
  have hmj : m ≤ ((z.val.index k : ℤ) - r).toNat := by omega
  have h1j : 1 ≤ ((z.val.index k : ℤ) - r).toNat := by omega
  rw [weight_add, e1] at h1
  rw [weight_add, em] at hm'
  generalize ((z.val.index k : ℤ) - r).toNat = n at *
  have ha (i : ℕ) : 0 < I01.quantileSequence e i := S18.A_pos ..
  have hwr : 0 < S18.weight ξ.val r := P381.weight_pos _ _
  obtain ⟨hA, hB⟩ := quotient_bounds (ha _) hwr hw hc h1.1 h1.2 h0.1 h0.2
  obtain ⟨-, hC⟩ := quotient_bounds (ha _) hwr (P381.weight_pos ξ.val m) hc
    hm'.1 hm'.2 h0.1 h0.2
  have hq : 0 < I01.quantileSequence e (n - 1) / I01.quantileSequence e n :=
    div_pos (ha _) (ha _)
  have hinv : I01.quantileSequence e n / I01.quantileSequence e (n - 1) =
      (I01.quantileSequence e (n - 1) / I01.quantileSequence e n)⁻¹ := (inv_div _ _).symm
  refine ⟨hmj, h1j, ?_, ?_, hC.trans_lt hblock, ht⟩
  · rw [hinv]
    refine inv_strictAnti₀ hq (hB.trans_lt ?_)
    have hKc : 0 < K / c := div_pos hK hc
    have : K / c ≤ K / c / S18.weight ξ.val 1 := le_div_self hKc.le hw hw1.le
    have h3 : K / c * S18.weight ξ.val 1 ≤ K / c := mul_le_of_le_one_right hKc.le hw1.le
    simp only [M]; linarith
  · rw [hinv]
    have h3 : 0 < c / K * S18.weight ξ.val 1 := by positivity
    refine (inv_anti₀ h3 hA).trans_lt ?_
    have h4 : (c / K * S18.weight ξ.val 1)⁻¹ = K / c / S18.weight ξ.val 1 := by
      rw [mul_inv, inv_div, ← div_eq_mul_inv]
    rw [h4]; simp only [M]; linarith

#print axioms Gap4_of

end CriticalFK.P1424
