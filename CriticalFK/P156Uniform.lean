import CriticalFK.P156Scale
import CriticalFK.P156Drift
import CriticalFK.P156Readout

/-! Averages over a uniform split: the strict contraction and the scaling. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {p : ℝ}

/-- Scaling of the uniform split. -/
theorem uniform_scale (h : L5_1) (hp : 0 < p) (b : Bool) {s : ℝ} (hs : 0 < s) :
    ∫⁻ v, offspringPower b p v ∂uniformSplitLaw s =
      (∫⁻ v, offspringPower b p v ∂uniformSplitLaw 1) * ENNReal.ofReal (s ^ p) := by
  rw [uniform_lint h s (measurable_offspring b p), uniform_lint h 1 (measurable_offspring b p),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  lift s to ℝ≥0 using hs.le
  have hz := split_mem one_pos hu
  have e : ((s : ℝ) * u, (s : ℝ) * (1 - u)) = dz s (1 * u, 1 * (1 - u)) := by simp [dz]
  have hz' := split_mem hs hu
  rw [e] at hz' ⊢
  have h1 := h.2 _ hz
  have h2 := h.2 _ hz'
  rw [offspring_scale h.1 hz hs h1.1 h1.2.1 h2.1 h2.2.1 hp b, mul_comm]

lemma integrated_pos {v : CornerPath} (hv : CornerRegular v) (p : ℝ) : 0 < integratedPower p v := by
  obtain ⟨h0, -, -, hq, -⟩ := hv
  rw [integrated_eq]
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < v.1 := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h0
    exact ⟨r, ENNReal.coe_pos.1 h1, h2⟩
  have hm : Measurable fun s : ℝ => if (s.toNNReal : ℝ≥0∞) < v.1 then
      ENNReal.ofReal (((v.2.val s.toNNReal).1 + (v.2.val s.toNNReal).2) ^ (p - 1)) else 0 := by
    have me : Measurable fun s : ℝ => v.2.val s.toNNReal :=
      measurable_cadlag_evaluation.comp (measurable_const.prodMk measurable_real_toNNReal)
    exact Measurable.ite (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
      ((me.fst.add me.snd).pow_const _).ennreal_ofReal measurable_const
  refine (setLIntegral_pos_iff hm).2 (lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) r) fun s hs => ⟨?_, hs.1⟩))
  · rw [Real.volume_Ioo]; simpa using hr0
  · have hs' : (s.toNNReal : ℝ≥0∞) < v.1 := lt_trans (ENNReal.coe_lt_coe.2 (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2)) hr
    have := hq _ hs'
    simp only [Function.mem_support, hs', ite_true]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (add_pos this.1 this.2) _)).ne'

/-- All clauses of the bound which concern one corner path and one uniform split. -/
theorem moment_bounds (h : L5_1) (h1 : 1 < p) (h2 : p < 2) (hd : 0 < contractionDrift p) :
    0 < betaCost p ∧ negativeMean p < 1 ∧ positiveMean p < ⊤ ∧
    (∀ z ∈ F04.positiveQuadrant,
      (∫⁻ v, integratedPower p v ∂cornerLaw z) < ⊤ ∧
      (∫⁻ v, offspringPower false p v ∂cornerLaw z) +
        ENNReal.ofReal (contractionDrift p) * (∫⁻ v, integratedPower p v ∂cornerLaw z) ≤
          ENNReal.ofReal (Real.rpow (z.1 + z.2) p) ∧
      (∫⁻ v, offspringPower true p v ∂cornerLaw z) =
        ENNReal.ofReal (betaCost p) * (∫⁻ v, integratedPower p v ∂cornerLaw z)) ∧
    (∀ s : ℝ, 0 < s →
      (∫⁻ v, offspringPower false p v ∂uniformSplitLaw s) =
        negativeMean p * ENNReal.ofReal (Real.rpow s p) ∧
      (∫⁻ v, offspringPower true p v ∂uniformSplitLaw s) =
        positiveMean p * ENNReal.ofReal (Real.rpow s p)) := by
  have hp : 0 < p := by linarith
  have hcd := contractionDrift_eq h1 h2.le
  rw [hcd] at hd ⊢
  set d := ENNReal.ofReal (cd (p - 2)) with hdd
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.2 hd).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have H : ∀ z ∈ positiveQuadrant,
      (∫⁻ v, integratedPower p v ∂cornerLaw z) < ⊤ ∧
      (∫⁻ v, offspringPower false p v ∂cornerLaw z) + d * (∫⁻ v, integratedPower p v ∂cornerLaw z) ≤
          ENNReal.ofReal ((z.1 + z.2) ^ p) ∧
      (∫⁻ v, offspringPower true p v ∂cornerLaw z) =
        ENNReal.ofReal (betaCost p) * (∫⁻ v, integratedPower p v ∂cornerLaw z) := by
    intro z hz
    have hQ := h.2 z hz
    have hb := negative_bound h.1 hz hQ.1 hQ.2.1 h1 h2 hd.le
    refine ⟨?_, hb, positive_cost h.1 hz hQ.1 hQ.2.1 h1 h2⟩
    have hf : d * (∫⁻ v, integratedPower p v ∂cornerLaw z) < ⊤ :=
      (le_add_self.trans hb).trans_lt ENNReal.ofReal_lt_top
    by_contra hc
    rw [not_lt_top_iff.1 hc, ENNReal.mul_top hd0] at hf
    exact lt_irrefl _ hf
  -- the averaged inequality
  have hK := (P165.measurable_cornerLaw h).comp (measurable_split 1)
  have mI : Measurable fun u : ℝ => ∫⁻ v, integratedPower p v ∂cornerLaw (1 * u, 1 * (1 - u)) :=
    (Measure.measurable_lintegral (measurable_integrated p)).comp hK
  have mN : Measurable fun u : ℝ => ∫⁻ v, offspringPower false p v ∂cornerLaw (1 * u, 1 * (1 - u)) :=
    (Measure.measurable_lintegral (measurable_offspring false p)).comp hK
  set I := ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v, integratedPower p v ∂cornerLaw (1 * u, 1 * (1 - u))
  have havg : negativeMean p + d * I ≤ 1 := by
    unfold negativeMean
    rw [uniform_lint h 1 (measurable_offspring false p), ← lintegral_const_mul' _ _ hdt,
      ← lintegral_add_left mN]
    calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
          have := (H _ (split_mem one_pos hu)).2.1
          have e : (1 : ℝ) * u + 1 * (1 - u) = 1 := by ring
          simpa only [e, Real.one_rpow, ENNReal.ofReal_one] using this
      _ = 1 := by simp
  have hIpos : 0 < I := by
    refine (setLIntegral_pos_iff mI).2 (lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1)
      fun u hu => ⟨?_, hu⟩))
    · simp
    · have hQ := h.2 _ (split_mem one_pos hu)
      have := hQ.1.1
      simp only [Function.mem_support]
      rw [← pos_iff_ne_zero, lintegral_pos_iff_support (measurable_integrated p),
        pos_iff_ne_zero]
      intro h0
      have : ∀ᵐ v ∂cornerLaw (1 * u, 1 * (1 - u)), False := by
        filter_upwards [hQ.2.1, measure_eq_zero_iff_ae_notMem.1 h0] with v hv hn
        exact hn (integrated_pos hv p).ne'
      exact this.exists.elim fun _ h => h
  have hIt : I < ⊤ := by
    have hf : d * I < ⊤ := (le_add_self.trans havg).trans_lt ENNReal.one_lt_top
    by_contra hc
    rw [not_lt_top_iff.1 hc, ENNReal.mul_top hd0] at hf
    exact lt_irrefl _ hf
  refine ⟨beta_pos h1 h2, ?_, ?_, H, fun s hs => ⟨uniform_scale h hp false hs, uniform_scale h hp true hs⟩⟩
  · have hnt : negativeMean p ≠ ⊤ := ((le_self_add.trans havg).trans_lt ENNReal.one_lt_top).ne
    exact (ENNReal.lt_add_right hnt (mul_ne_zero hd0 hIpos.ne')).trans_le havg
  · unfold positiveMean
    rw [uniform_lint h 1 (measurable_offspring true p)]
    calc _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (betaCost p) *
          ∫⁻ v, integratedPower p v ∂cornerLaw (1 * u, 1 * (1 - u)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun u hu => (H _ (split_mem one_pos hu)).2.2
      _ = ENNReal.ofReal (betaCost p) * I := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIt

end CriticalFK.P156
