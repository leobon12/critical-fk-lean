import CriticalFK.P1247Label
import CriticalFK.P201Stage

/-! P1247: `LabelFlip` in every Dirichlet domain. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10

variable {U : Window} {c : ℝ}

/-- The mean of the layer against a test, and the conditional character. -/
def lmean (U : Window) (φ : Test U) (A : Layer) : ℝ := ∫ z, layerMean U A z * φ z
def cchar (U : Window) (φ : Test U) (A : Layer) : ℂ :=
  charGaussian (lmean U φ A) (greenCov (points U \ A.trace) φ φ)
def cmass (U : Window) (φ : Test U) (i : ℕ) (A : Layer) : ℝ := ∫ z in points (cell U A i), φ z

theorem measurable_lm (U : Window) : Measurable fun q : Layer × ℂ => layerMean U q.1 q.2 := by
  exact P201.meas_lm measurable_const measurable_fst measurable_snd

theorem test_cont (φ : Test U) : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous

theorem measurable_cchar (φ : Test U) : Measurable (cchar U φ) := by
  have h2 : StronglyMeasurable fun q : Layer × ℂ => layerMean U q.1 q.2 * φ q.2 :=
    ((measurable_lm U).mul ((test_cont φ).measurable.comp measurable_snd)).stronglyMeasurable
  have h4 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  have h1 : Measurable fun A : Layer => (U, A) := measurable_const.prodMk measurable_id
  have h5 := P209.cont_char.measurable.comp
    ((h2.integral_prod_right' (ν := volume)).measurable.prodMk (h4.comp (P202.measurable_offL.comp h1)))
  convert h5 using 1
  funext A
  change _ = charGaussian _ (greenCov (points (P202.offL U A)) φ φ)
  rw [P202.points_offL]; rfl

theorem measurable_cmass (φ : Test U) (i : ℕ) : Measurable (cmass U φ i) := by
  have h1 : MeasurableSet {q : Layer × ℂ | q.2 ∈ points (cell U q.1 i)} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
      Measurable fun q : Layer × ℂ => (((U, q.1), q.2) : (Window × Layer) × ℂ))
      (P202.measurableSet_mem_cell i)
  have h2 : StronglyMeasurable
      ({q : Layer × ℂ | q.2 ∈ points (cell U q.1 i)}.indicator fun q => φ q.2) :=
    (((test_cont φ).measurable.comp measurable_snd).indicator h1).stronglyMeasurable
  convert (h2.integral_prod_right' (ν := volume)).measurable using 1
  funext A
  have hm : MeasurableSet (points (cell U A i)) := (cell U A i).isOpen.measurableSet
  rw [cmass, ← integral_indicator hm]
  rfl

/-- The erased readout lowers the label `c + 2λ` at `i` by `4λ` and changes nothing else. -/
theorem layerMean_read {A : Layer} {B : Set Layer} {i : ℕ} {s : Bool}
    (hl : ∀ n, CellIndex U A n → A.label n = ht c false ∨ A.label n = ht c true)
    (hA : A ∈ At U c B i s) (z : ℂ) :
    layerMean U (mk c (read U c i A)) z = layerMean U A z -
      (points (cell U A i)).indicator (fun _ => if s then 4 * heightGap else 0) z := by
  have htr : (mk c (read U c i A)).trace = A.trace := mk_trace c A _
  have hcell : ∀ n, cell U (mk c (read U c i A)) n = cell U A n := P38.cell_of_trace_eq U htr
  by_cases h : ∃ n, z ∈ points (cell U A n)
  · obtain ⟨n, hn⟩ := h
    rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem (n := n) (by rw [hcell]; exact hn)]
    change ht c (Function.update (sg U c A) i false n) = _
    by_cases hni : n = i
    · subst hni
      rw [Function.update_self, indicator_of_mem hn, hA.2.2]
      cases s
      · simp
      · simp only [ht, Bool.false_eq_true, ite_true, ite_false]; ring
    · have hz : z ∉ points (cell U A i) := fun h' => hni (P202.cell_unique hn h')
      rw [Function.update_of_ne hni, indicator_of_notMem hz, sub_zero]
      have hi := P202.index_of_mem hn
      rcases hl n hi with h1 | h1
      · have : sg U c A n = false := by simp [sg, h1, (ht_ne c).symm]
        rw [this, h1]
      · have : sg U c A n = true := by simp [sg, h1, hi]
        rw [this, h1]
  · push Not at h
    rw [P202.layerMean_of_notMem h, P202.layerMean_of_notMem (fun n => by rw [hcell]; exact h n),
      indicator_of_notMem (h i), sub_zero]

theorem integrable_lm (φ : Test U) {A : Layer}
    (hl : ∀ n, CellIndex U A n → A.label n = ht c false ∨ A.label n = ht c true) :
    Integrable fun z => layerMean U A z * φ z := by
  have hφ : Integrable (φ : ℂ → ℝ) :=
    (test_cont φ).integrable_of_hasCompactSupport φ.hasCompactSupport
  refine hφ.bdd_mul (c := |ht c false| + |ht c true|)
    ((measurable_lm U).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : ∃ n, z ∈ points (cell U A n)
  · obtain ⟨n, hn⟩ := h
    rw [P202.layerMean_of_mem hn]
    rcases hl n (P202.index_of_mem hn) with h1 | h1 <;> rw [h1]
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  · push Not at h
    rw [P202.layerMean_of_notMem h, abs_zero]; positivity

theorem lmean_read (φ : Test U) {A : Layer} {B : Set Layer} {i : ℕ} {s : Bool}
    (hl : ∀ n, CellIndex U A n → A.label n = ht c false ∨ A.label n = ht c true)
    (hA : A ∈ At U c B i s) :
    lmean U φ (mk c (read U c i A)) =
      lmean U φ A - (if s then 4 * heightGap else 0) * cmass U φ i A := by
  have hφ : Integrable (φ : ℂ → ℝ) :=
    (test_cont φ).integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : MeasurableSet (points (cell U A i)) := (cell U A i).isOpen.measurableSet
  have e : ∀ z, layerMean U (mk c (read U c i A)) z * φ z = layerMean U A z * φ z -
      (points (cell U A i)).indicator (fun z => (if s then 4 * heightGap else 0) * φ z) z := by
    intro z
    rw [layerMean_read hl hA z]
    by_cases hz : z ∈ points (cell U A i)
    · rw [indicator_of_mem hz, indicator_of_mem hz]; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; ring
  unfold lmean
  simp_rw [e]
  rw [integral_sub (integrable_lm φ hl) ((hφ.const_mul _).indicator hm), integral_indicator hm,
    integral_const_mul]
  rfl

theorem char_mul (m v s : ℝ) : charGaussian m v * cis (-s) = charGaussian (m - s) v := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- The character against a bounded function of the layer. -/
theorem char_layer (hF : S43.U6_1a) (hU : IsDirichletDomain U) (φ : Test U) {Ψ : Layer → ℂ}
    (hΨ : Measurable Ψ) (hΨ1 : ∀ A, ‖Ψ A‖ ≤ 1) :
    ∫ h, cis (h φ) * Ψ (lay U c h) ∂gffLaw U (fun _ => c) =
      ∫ A, cchar U φ A * Ψ A ∂S43.signedLayerLaw U c := by
  have hpos := heightGap_pos
  obtain ⟨hm', hc⟩ := (hF.2.1 U hU c (2 * heightGap) (2 * heightGap) (by positivity) (by positivity)
    (by linarith)).1
  have hm : Measurable (lay U c) := hm'
  have hp : Measurable fun h : Fld U => (h, lay U c h) := measurable_id.prodMk hm
  have h1 := P209.coupling_id (P202.admissible_of_dirichlet hU) hc φ hΨ hΨ1
  have g1 : Measurable fun x : Fld U × Layer => cis (x.1 φ) * Ψ x.2 :=
    (Lib.N27_1Fin.cis_cont.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst)).mul
      (hΨ.comp measurable_snd)
  have g2 : Measurable fun x : Fld U × Layer => cchar U φ x.2 * Ψ x.2 :=
    ((measurable_cchar φ).comp measurable_snd).mul (hΨ.comp measurable_snd)
  have e1 := integral_map (μ := gffLaw U (fun _ => c)) hp.aemeasurable g1.aestronglyMeasurable
  have e2 := integral_map (μ := gffLaw U (fun _ => c)) hp.aemeasurable g2.aestronglyMeasurable
  have e3 := integral_map (μ := gffLaw U (fun _ => c)) (φ := lay U c) hm.aemeasurable
    ((measurable_cchar φ).mul hΨ).aestronglyMeasurable
  exact (e1.symm.trans h1).trans (e2.trans e3.symm)

/-- **Reversal of one label.** -/
theorem labelFlip_of (hF : S43.U6_1a) (hS : S43.U6_1a_signs) (hU : IsDirichletDomain U)
    (c : ℝ) : LabelFlip U c := by
  intro i B hB hBt φ
  have hpos := heightGap_pos
  obtain ⟨hm', hc⟩ := (hF.2.1 U hU c (2 * heightGap) (2 * heightGap) (by positivity) (by positivity)
    (by linarith)).1
  have hm : Measurable (lay U c) := hm'
  have hpr : IsProbabilityMeasure (gffLaw U (fun _ => c)) := by
    have := hc.1
    rw [← hc.2.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  have hfin : IsProbabilityMeasure (S43.signedLayerLaw U c) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hpr
  have h0 : ht c false = c - 2 * heightGap := by simp [ht]; ring
  have h2 : ht c true = c + 2 * heightGap := by simp [ht]
  have hl : ∀ᵐ A ∂S43.signedLayerLaw U c, ∀ n, CellIndex U A n →
      A.label n = ht c false ∨ A.label n = ht c true := by
    have h3 : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (lay U c h) n →
        (lay U c h).label n = ht c false ∨ (lay U c h).label n = ht c true := by
      filter_upwards [ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hc.2.2.1] with h hh n hn
      rw [h0, h2]; exact hh.2.2.2 n hn
    refine (ae_map_iff hm.aemeasurable ?_).2 h3
    simp only [ofPred_forall]
    refine .iInter fun n => ?_
    have e : {A : Layer | CellIndex U A n → A.label n = ht c false ∨ A.label n = ht c true} =
        {A | CellIndex U A n}ᶜ ∪ ({A | A.label n = ht c false} ∪ {A | A.label n = ht c true}) := by
      ext A
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact (measurable_index U n).compl.union ((measurable_label_eq n _).union
      (measurable_label_eq n _))
  -- both sides are integrals of one function of the erased readout
  let H : Hit × (ℕ → Bool) → ℂ := fun q => cchar U φ (mk c q)
  have mH : Measurable H := (measurable_cchar φ).comp (measurable_mk c)
  have hside : ∀ s : Bool,
      (∫ h in lay U c ⁻¹' At U c B i s,
        cis (h φ - (if s then 4 * heightGap else 0) * cmass U φ i (lay U c h))
          ∂gffLaw U (fun _ => c)) =
      ∫ q, H q ∂((S43.signedLayerLaw U c).restrict (At U c B i s)).map (read U c i) := by
    intro s
    have mA := measurable_at (U := U) (c := c) hB i s
    let ψ : Layer → ℂ := fun A => cis (-((if s then 4 * heightGap else 0) * cmass U φ i A))
    have mψ : Measurable ψ := Lib.N27_1Fin.cis_cont.measurable.comp
      ((measurable_const.mul (measurable_cmass φ i)).neg)
    have h3 := char_layer (c := c) hF hU φ (mψ.indicator mA) (fun A => by
      by_cases hA : A ∈ At U c B i s
      · rw [indicator_of_mem hA, Lib.N27_1Fin.norm_cis_one]
      · rw [indicator_of_notMem hA, norm_zero]; exact zero_le_one)
    rw [integral_map (measurable_read i).aemeasurable mH.aestronglyMeasurable,
      ← integral_indicator (hm mA), ← integral_indicator mA]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun h => ?_))
      (h3.trans (integral_congr_ae ?_))
    · by_cases hh : lay U c h ∈ At U c B i s
      · rw [indicator_of_mem (show h ∈ lay U c ⁻¹' At U c B i s from hh), indicator_of_mem hh]
        change _ = cis _ * cis _
        unfold cis
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      · rw [indicator_of_notMem (show h ∉ lay U c ⁻¹' At U c B i s from hh),
          indicator_of_notMem hh, mul_zero]
    · filter_upwards [hl] with A hA
      by_cases hh : A ∈ At U c B i s
      · rw [indicator_of_mem hh, indicator_of_mem hh]
        change charGaussian _ _ * cis _ = charGaussian _ _
        rw [char_mul, lmean_read φ hA hh]
        congr 2
        rw [show (mk c (read U c i A)).trace = A.trace from mk_trace c A _]
      · rw [indicator_of_notMem hh, indicator_of_notMem hh, mul_zero]
  have hlaw := read_law (hS U hU c) hl ⟨hB, hBt⟩ i
  have h4 := (hside true).trans ((congrArg (fun m => ∫ q, H q ∂m) hlaw).trans (hside false).symm)
  simp only [ite_true, Bool.false_eq_true, ite_false, zero_mul, sub_zero] at h4
  rw [← h2, ← h0]
  exact h4

end CriticalFK.P1247
