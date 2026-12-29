import CriticalFK.P25Thru
import CriticalFK.P25List
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N37_3Opening

/-! P25, existence: the identity for one level line, `E[character given the line] = character`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5J (PointMean)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P25

/-- The half-plane as an open set. -/
abbrev HO : Opens ℂ := ⟨H, QuantumZipper.isOpen_H⟩

theorem adj_marks (l r : ℝ) : (0 : ℝ) ∈ (Word.adjacent l r).marks := mem_insert _ _

theorem mean_adj (l r : ℝ) : EqOn ((Word.adjacent l r).mean 4) (two (hl l) (hr r)) H := by
  have hu := N4_1.mean_spec' 4 (Word.adjacent l r)
  have hv : InteractingSLE.IsBoundedHarmonicExtension ((Word.adjacent l r).heights 4)
      (Word.adjacent l r).marks (two (hl l) (hr r)) := by
    obtain ⟨h1, h2, h3⟩ := two_ext (hl l) (hr r)
    refine ⟨h1, h2, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := fun h => hx (h ▸ adj_marks l r)
    rw [heights_adj hx0]
    exact h3 x (by simpa using hx0)
  have hf : (Word.adjacent l r).marks.Finite :=
    ((finite_range _).union (finite_range _)).insert 0
  exact InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hf hv hu

/-- The characters of the field with the boundary values of the word. -/
theorem field_char (l r : ℝ) (Φ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(Word.adjacent l r).field 4 =
      gCF HO (two (hl l) (hr r)) Φ := by
  set w := Word.adjacent l r
  have hg := N25_2.gff_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' 4 w)
  have : IsProbabilityMeasure (gffLaw hWin (w.mean 4)) := hg.1
  unfold Word.field
  have hc := InteractingSLE.Exist.StagedLaw.integral_cexp_of_isZBGFFProcess hg.2.2 Φ
  simp only [id_eq] at hc
  have e : ∫ z, w.mean 4 z * Φ z = ∫ z, two (hl l) (hr r) z * Φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show w.mean 4 z * Φ z = two (hl l) (hr r) z * Φ z
    by_cases hz : z ∈ H
    · rw [mean_adj l r hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (Φ.tsupport_subset h), mul_zero, mul_zero]
  rw [hc, e]
  unfold gCF
  congr 1

/-- **One chord.** Given the level line the field has the characters with the piecewise mean; so the
mean of these characters is the character with the boundary values of the word. -/
theorem star {l r : ℝ} (hl' : -2 < l) (hr' : -2 < r) :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => M x.2 x.1) ∧
      (∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → ∀ z ∈ H,
        M c (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z) ∧
      ∀ Φ : HTest, Integrable (fun c => gCF (offTr c) (M c) Φ) (ln l r) ∧
        ∫ c, gCF (offTr c) (M c) Φ ∂ln l r = gCF HO (two (hl l) (hr r)) Φ := by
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
  have hval : ∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → ∀ z ∈ H,
      M c (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z := by
    filter_upwards [hM] with c hc p hp z hz using mean_two hp (hc.2.1 p hp) hz
  refine ⟨M, hMm, hval, fun Φ => ?_⟩
  have hme : Measurable fun x : Curve × HField => Complex.exp (Complex.I * (x.2 Φ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      ((LQGMetric.measurable_distOn_apply Φ).comp measurable_snd)))
  have hint : Integrable (fun x : Curve × HField => Complex.exp (Complex.I * (x.2 Φ : ℂ)))
      (paired 4 (Word.adjacent l r)) :=
    Integrable.of_bound hme.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le)
  have key : (fun c => ∫ u, Complex.exp (Complex.I * (u Φ : ℂ))
      ∂(paired 4 (Word.adjacent l r)).condKernel c) =ᵐ[ln l r] fun c => gCF (offTr c) (M c) Φ := by
    filter_upwards [hM, hsob, hval, ln_good hl' hr', N4_7Meas.conj1 4 ord4 _ hw] with c h1 h2 h3 h4 h5
    set C := max (max |pL l .left| |pL l .right|) (max |pR r .left| |pR r .right|)
    refine thru (K := c.finiteTrace) (C := C) rfl (by norm_num) (by norm_num) (h5.trans_lt ?_)
      (hMm.comp measurable_prodMk_right) (fun z hz => ?_) h2 h1.2.2.2 Φ
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · obtain ⟨p, hp, he⟩ := good_pocket h4 (A := connectedComponentIn (H \ c.finiteTrace) z)
        ⟨z, hz, rfl⟩
      have hzp : z ∈ points p.dom := he ▸ mem_connectedComponentIn hz
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ H, localCoord p.chart y = z := by
        obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn ⟨z, hzp, rfl⟩
        exact ⟨y, hy, congrArg value e⟩
      change |M c (localCoord p.chart y)| ≤ C
      rw [h3 p hp y hy, abs_le]
      have hb : |pL l p.side| ≤ C ∧ |pR r p.side| ≤ C := by
        rcases p.side with _ | _
        · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
        · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
      exact two_mem hy (abs_le.1 hb.1) (abs_le.1 hb.2)
  have hint' := hint
  rw [← hdis] at hint'
  have hi2 : Integrable (fun c => ∫ u, Complex.exp (Complex.I * (u Φ : ℂ))
      ∂(paired 4 (Word.adjacent l r)).condKernel c) (ln l r) := by
    refine Integrable.of_bound (hme.stronglyMeasurable.integral_kernel_prod_right'
      (κ := (paired 4 (Word.adjacent l r)).condKernel)).aestronglyMeasurable 1 (ae_of_all _ fun c => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun u => ?_)).trans (by simp)
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  refine ⟨hi2.congr key, ?_⟩
  rw [← integral_congr_ae key, ← Measure.integral_compProd hint', hdis, ← field_char l r Φ,
    ← N37_3.paired_snd ord4.1 hw.1, integral_map measurable_snd.aemeasurable]
  exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))).aestronglyMeasurable

end CriticalFK.P25
