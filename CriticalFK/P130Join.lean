import CriticalFK.P130Cross
import CriticalFK.P123Occupation

/-! P130: the two boundary sides are joined at arbitrarily small cost in the field of the disk, beyond every
slab and in both directions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P120

theorem drift_nonneg {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : 0 ≤ drift γ := by
  rcases h2.eq_or_lt with rfl | h
  · norm_num [drift, Q, QuantumZipper.Qc]
  · exact (P90.drift_pos ⟨h0, h⟩).le

/-- The occupation sum is finite, hence the factors tend to zero. -/
theorem factor_zero {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : ∀ᵐ ω ∂stripNoiseLaw,
    Tendsto (fun k : ℤ => radialFactor (drift γ) xi0 xi0 1 ω.1 k) cofinite (𝓝 0) := by
  have hx := gamma0_spec.2.2.1
  obtain ⟨B, -, h⟩ := P123.radial_occupation xi0 hx xi0 hx 1 one_pos (drift γ) (drift_nonneg h0 h2) 1 one_pos
  obtain ⟨hm, hb⟩ := h (drift γ) ⟨drift_nonneg h0 h2, le_rfl⟩
  simp only [CriticalFK.S06.moment, ENNReal.rpow_one] at hb
  have h3 : ∀ᵐ w ∂twoSided, ∑' k : ℤ, radialFactor (drift γ) xi0 xi0 1 w k < ⊤ :=
    ae_lt_top' hm (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have h4 : ∀ᵐ ω ∂stripNoiseLaw, ∑' k : ℤ, radialFactor (drift γ) xi0 xi0 1 ω.1 k < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae h3
  exact h4.mono fun ω h => ENNReal.tendsto_cofinite_zero_of_tsum_ne_top h.ne

/-- The weight is bounded on the translates of the box. -/
theorem weight_bound (γ : ℝ) : ∃ W : ℝ, ∀ z ∈ box, ∀ k : ℤ, upperWeight γ (z + (k : ℂ)) ≤ ENNReal.ofReal W := by
  have hc : ContinuousOn (fun x : ℝ => (2 : ℝ) ^ (xi0 * (Q0 - 2)) * x ^ (-chargeWeight γ)) (Icc (1 / 2) 1) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (by
      have : (1 / 2 : ℝ) ≤ x := hx.1
      show x ≠ 0
      linarith))
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨W, fun z hz k => ENNReal.ofReal_le_ofReal ?_⟩
  have h := (Complex.mem_reProdIm.1 hz).2
  have hr : stripRadius (z + (k : ℂ)) ∈ Icc (1 / 2 : ℝ) 1 := by
    have e : (z + (k : ℂ)).im = z.im := by simp
    unfold stripRadius
    rw [e]
    exact ⟨le_min (by norm_num) (le_min h.1 (by linarith [h.2])), min_le_left _ _⟩
  exact (le_abs_self _).trans (hW _ hr)

/-- The added function near a slab. -/
theorem rad_bound (γ : ℝ) (s : StripNoise → ℝ) {ω : StripNoise} (hc : Continuous (hat 2 (drift γ) ω.1)) {z : ℂ}
    (hz : z ∈ box) (k : ℤ) : ENNReal.ofReal (Real.exp (xi0 * rad γ s ω (z + (k : ℂ)))) ≤
      ENNReal.ofReal (Real.exp (xi0 * cst γ s ω)) * radialFactor (drift γ) xi0 xi0 1 ω.1 k := by
  have hx := gamma0_spec.2.2.1
  have h := (Complex.mem_reProdIm.1 hz).1
  have e : (z + (k : ℂ)).re = z.re + k := by simp
  unfold radialFactor
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hg : Continuous fun t => |S04.radialDeficit (drift γ) ω.1 t - S04.radialDeficit (drift γ) ω.1 k| :=
    (hc.neg.sub continuous_const).abs
  have ho : |S04.radialDeficit (drift γ) ω.1 (z.re + k) - S04.radialDeficit (drift γ) ω.1 k| ≤
      radialOscillation (drift γ) 1 ω.1 k :=
    le_csSup (isCompact_Icc.image hg).bddAbove ⟨z.re + k, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩
  have h1 := (abs_le.1 ho).1
  have h2 : hat 2 (drift γ) ω.1 (z.re + k) = -S04.radialDeficit (drift γ) ω.1 (z.re + k) := by
    simp [S04.radialDeficit]
  simp only [rad, e, h2]
  nlinarith

/-- **The two sides are close, infinitely often.** -/
theorem small_join (hP : D4_6_proxy_repaired) (hV : U4_6_versions_repaired) (hL : U4_6_pullback_repaired) {γ : ℝ}
    (h0 : 0 < γ) (h2 : γ ≤ 2) {s : StripNoise → ℝ} (hs : Measurable s) (κ : ℕ → ℤ) (hκ : Function.Injective κ) :
    ∀ᵐ ω ∂stripNoiseLaw, ∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ n in atTop,
      weightedDistance (points quantumStrip) (LD (S04.diskField γ (s ω) ω)) (upperWeight γ)
        (mid (κ n) false) (mid (κ n) true) < ε := by
  obtain ⟨W, hW⟩ := weight_bound γ
  have hv := hV stripNoiseLaw quantumStrip lat (fun ω => S04.diskField γ (s ω) ω) (rad γ s) measurable_lat
    (measurable_disk γ hs) loc_lat (loc_disk γ hs)
    (by filter_upwards [rad_cont γ s, disk_eq γ s] with ω h1 h2 using ⟨h1.continuousOn, h2⟩)
  have htr : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, InteriorMetric (points quantumStrip) (LD (tr (κ n) (lat ω))) :=
    ae_all_iff.2 fun n => interior_ae hP (measurable_trlat (κ n)) (loc_tr (κ n))
  filter_upwards [hv, htr, frequent hP κ, shift_len hP hL κ, factor_zero h0 h2, hat_cont (drift γ),
    interior_ae hP measurable_lat loc_lat, interior_ae hP (measurable_disk γ hs) (loc_disk γ hs)]
    with ω h1 h3 h4 h5 h6 h7 h8 h9 ε hε
  obtain ⟨M, hM⟩ := h4
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (xi0 * cst γ s ω)) with hc
  set B : ℝ≥0∞ := 2 * ((M + 1 : ℕ) : ℝ≥0∞) with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
  have hlim : Tendsto (fun n => ENNReal.ofReal W * (c * radialFactor (drift γ) xi0 xi0 1 ω.1 (κ n) * B)) atTop (𝓝 0) := by
    have h := h6.comp (Nat.cofinite_eq_atTop ▸ hκ.tendsto_cofinite)
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal W * c * B) h
      (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hBt))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]; ring
  refine (hM.and_eventually (hlim.eventually (gt_mem_nhds hε))).mono fun n hn => lt_of_le_of_lt ?_ hn.2
  obtain ⟨p, p0, p1, hp⟩ := fine_conn (h3 n) hn.1
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, slide (κ n) p t ∈ points quantumStrip := fun t ht =>
    (conf_tr (κ n)).maps (box_strip (p.2 t ht))
  let q : InteriorPath (points quantumStrip) := ⟨slide (κ n) p, hin⟩
  have hmid : ∀ u, mid 0 u + ((κ n : ℤ) : ℂ) = mid (κ n) u := fun u => by
    apply Complex.ext <;> simp [mid]
  have q0 : q.1 0 = mid (κ n) false := by rw [← hmid, ← p0]; rfl
  have q1 : q.1 1 = mid (κ n) true := by rw [← hmid, ← p1]; rfl
  rw [← q0, ← q1]
  refine (wdist_le _ _ q).trans ?_
  refine (wl_le_mul (semiMetric_of_interior h9) q.2 fun t ht => hW _ (p.2 t ht) (κ n)).trans ?_
  gcongr
  rw [h1 q]
  refine (wl_le_mul (semiMetric_of_interior h8) q.2 fun t ht => rad_bound γ s h7 (p.2 t ht) (κ n)).trans ?_
  gcongr
  exact (h5 n ⟨p.1, fun t ht => box_strip (p.2 t ht)⟩).trans hp

end CriticalFK.P130
