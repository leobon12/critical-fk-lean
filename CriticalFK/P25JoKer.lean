import CriticalFK.P25Std

/-! P25, Jordan cells: the characters of the field given the line, with the mean of the splitting. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5J (PointMean)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P25

/-- **The characters of the field given the line.** -/
theorem ker_char {l r : ℝ} (hl' : -2 < l) (hr' : -2 < r) [IsFiniteMeasure (paired 4 (Word.adjacent l r))]
    (Φ : HTest) :
    ∀ᵐ c ∂ln l r, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired 4 (Word.adjacent l r)).condKernel c =
      gCF (offTr c) (mn l r c) Φ := by
  have hL := N7_1.legal_adj hl' hr'
  have hw := N5_2.ready_of_legal hL
  have hP : IsProbabilityMeasure (paired 4 (Word.adjacent l r)) := N4_5K.isProb_paired ord4 hw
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
  filter_upwards [hM, hsob, ln_good hl' hr', N4_7Meas.conj1 4 ord4 _ hw, (mn_spec hl' hr').2.1,
    ln_vol hl' hr'] with c h1 h2 h4 h5 h6 h0
  have h3 : ∀ p : Pocket, p.ofChord c → ∀ z ∈ H,
      M c (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z := fun p hp z hz =>
    mean_two hp (h1.2.1 p hp) hz
  set C := max (max |pL l .left| |pL l .right|) (max |pR r .left| |pR r .right|)
  have hpt : ∀ z ∈ H \ c.finiteTrace, ∃ p : Pocket, p.ofChord c ∧ ∃ y ∈ H, localCoord p.chart y = z := fun z hz => by
    obtain ⟨p, hp, he⟩ := good_pocket h4 (A := connectedComponentIn (H \ c.finiteTrace) z) ⟨z, hz, rfl⟩
    have hzp : z ∈ points p.dom := he ▸ mem_connectedComponentIn hz
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn ⟨z, hzp, rfl⟩
    exact ⟨p, hp, y, hy, congrArg value e⟩
  have h7 : ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired 4 (Word.adjacent l r)).condKernel c =
      gCF (offTr c) (M c) Φ := by
    refine thru (K := c.finiteTrace) (C := C) rfl (by norm_num) (by norm_num) (h5.trans_lt ?_)
      (hMm.comp measurable_prodMk_right) (fun z hz => ?_) h2 h1.2.2.2 Φ
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · obtain ⟨p, hp, y, hy, rfl⟩ := hpt z hz
      change |M c (localCoord p.chart y)| ≤ C
      rw [h3 p hp y hy, abs_le]
      have hb : |pL l p.side| ≤ C ∧ |pR r p.side| ≤ C := by
        rcases p.side with _ | _
        · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
        · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
      exact two_mem hy (abs_le.1 hb.1) (abs_le.1 hb.2)
  rw [h7]
  unfold gCF
  have h8 : ∫ z, M c z * Φ z = ∫ z, mn l r c z * Φ z := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
    by_cases hzH : z ∈ H
    · obtain ⟨p, hp, y, hy, rfl⟩ := hpt z ⟨hzH, fun h => hz ⟨hzH, h⟩⟩
      rw [h3 p hp y hy, h6 p hp y hy]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hzH (Φ.tsupport_subset h), mul_zero, mul_zero]
  rw [h8]

end CriticalFK.P25
