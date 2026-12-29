import CriticalFK.P460Weight
import CriticalFK.P25Star

/-! P460: the characters of the pair of a level line and its field, in the notation of the tree of P25. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5J (PointMean)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P460
open CriticalFK.P25

/-- Given the line, the characters of the field are those of the cells of the line (`P25.star`, its proof). -/
theorem line_key {l r : ℝ} (hl' : -2 < l) (hr' : -2 < r) (Φ : HTest)
    [hP : IsFiniteMeasure (paired 4 (Word.adjacent l r))] :
    (fun c => ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired 4 (Word.adjacent l r)).condKernel c)
      =ᵐ[ln l r] fun c => gc (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c)) (mn l r c) Φ := by
  have hL := N7_1.legal_adj hl' hr'
  have hw := N5_2.ready_of_legal hL
  have hP' : IsProbabilityMeasure (paired 4 (Word.adjacent l r)) := N4_5K.isProb_paired ord4 hw
  obtain ⟨M, hMm, hM⟩ := N5_3Fin.single_char ord4 hL
  have hfst : (paired 4 (Word.adjacent l r)).fst = ln l r := N4_5ZT.paired_fst ord4.1 hw.1
  have hdis := (paired 4 (Word.adjacent l r)).disintegrate (paired 4 (Word.adjacent l r)).condKernel
  rw [hfst] at hdis
  have := ln_prob hl' hr'
  have hsob : ∀ᵐ c ∂ln l r, ∀ᵐ u ∂(paired 4 (Word.adjacent l r)).condKernel c, NegSob (1 / 8) u := by
    have h := N4_7Reg.conj2 4 ord4 _ hw
    rw [← hdis] at h
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with c hc
    filter_upwards [hc] with u hu using hu _ (by norm_num)
  have hval : ∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → ∀ z ∈ H,
      M c (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z := by
    filter_upwards [hM] with c hc p hp z hz using mean_two hp (hc.2.1 p hp) hz
  filter_upwards [hM, hsob, hval, ln_good hl' hr', N4_7Meas.conj1 4 ord4 _ hw, (mn_spec hl' hr').2.1,
    kd_reg hl' hr', ln_vol hl' hr'] with c h1 h2 h3 h4 h5 h6 h7 h8
  have cover : ∀ z ∈ H \ c.finiteTrace, ∃ p : Pocket, p.ofChord c ∧ ∃ y ∈ H, localCoord p.chart y = z := by
    intro z hz
    obtain ⟨p, hp, he⟩ := good_pocket h4 (A := connectedComponentIn (H \ c.finiteTrace) z) ⟨z, hz, rfl⟩
    have hzp : z ∈ points p.dom := he ▸ mem_connectedComponentIn hz
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn ⟨z, hzp, rfl⟩
    exact ⟨p, hp, y, hy, congrArg value e⟩
  set C := max (max |pL l .left| |pL l .right|) (max |pR r .left| |pR r .right|)
  have e : ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired 4 (Word.adjacent l r)).condKernel c =
      gCF (offTr c) (M c) Φ := by
    refine thru (K := c.finiteTrace) (C := C) rfl (by norm_num) (by norm_num) (h5.trans_lt ?_)
      (hMm.comp measurable_prodMk_right) (fun z hz => ?_) h2 h1.2.2.2 Φ
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · obtain ⟨p, hp, y, hy, rfl⟩ := cover z hz
      change |M c (localCoord p.chart y)| ≤ C
      rw [h3 p hp y hy, abs_le]
      have hb : |pL l p.side| ≤ C ∧ |pR r p.side| ≤ C := by
        rcases p.side with _ | _
        · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
        · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
      exact two_mem hy (abs_le.1 hb.1) (abs_le.1 hb.2)
  show _ = gc _ _ _
  rw [e, h7]
  have e2 : ∫ z, M c z * Φ z = ∫ z in H \ c.finiteTrace, mn l r c z * Φ z := by
    rw [← integral_indicator (show IsOpen (H \ c.finiteTrace) from (offTr c).isOpen).measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h8] with z hz
    by_cases hzD : z ∈ H \ c.finiteTrace
    · rw [indicator_of_mem hzD]
      obtain ⟨p, hp, y, hy, rfl⟩ := cover z hzD
      rw [h3 p hp y hy, h6 p hp y hy]
    · rw [indicator_of_notMem hzD]
      have hzH : z ∉ H := fun h => hzD ⟨h, fun h' => hz ⟨h, h'⟩⟩
      rw [image_eq_zero_of_notMem_tsupport fun h => hzH (Φ.tsupport_subset h), mul_zero]
  unfold gCF gc
  rw [e2]; rfl

/-- The weighted characters of the pair. -/
theorem line_pair_char {l r : ℝ} (hl' : -2 < l) (hr' : -2 < r) (Φ : HTest) {g : Curve → ℂ}
    (hg : Measurable g) (hg1 : ∀ c, ‖g c‖ ≤ 1) :
    ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂paired 4 (Word.adjacent l r) =
      ∫ c, g c * gc (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c)) (mn l r c) Φ ∂ln l r := by
  have hw := N5_2.ready_of_legal (N7_1.legal_adj hl' hr')
  have hP : IsProbabilityMeasure (paired 4 (Word.adjacent l r)) := N4_5K.isProb_paired ord4 hw
  have hfst : (paired 4 (Word.adjacent l r)).fst = ln l r := N4_5ZT.paired_fst ord4.1 hw.1
  have hdis := (paired 4 (Word.adjacent l r)).disintegrate (paired 4 (Word.adjacent l r)).condKernel
  rw [hfst] at hdis
  have := ln_prob hl' hr'
  have hme : Measurable fun x : Curve × HField => g x.1 * Complex.exp (Complex.I * (x.2 Φ : ℂ)) :=
    (hg.comp measurable_fst).mul (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply Φ).comp measurable_snd))))
  have hint : Integrable (fun x : Curve × HField => g x.1 * Complex.exp (Complex.I * (x.2 Φ : ℂ)))
      (paired 4 (Word.adjacent l r)) :=
    Integrable.of_bound hme.aestronglyMeasurable (1 * 1) (ae_of_all _ fun x => by
      rw [norm_mul]
      refine mul_le_mul (hg1 _) ?_ (norm_nonneg _) zero_le_one
      rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← hdis] at hint
  conv_lhs => rw [← hdis]
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae ?_
  filter_upwards [line_key hl' hr' Φ] with c hc
  show ∫ u : HField, g c * Complex.exp (Complex.I * (u Φ : ℂ)) ∂_ = _
  rw [integral_const_mul]
  exact congrArg _ hc

end CriticalFK.P460
