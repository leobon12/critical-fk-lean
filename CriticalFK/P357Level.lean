import CriticalFK.P201Core
import CriticalFK.P357Green
import CriticalFK.P357Sub

/-! The nested two-valued layers in a Jordan window and the mean square distance of the field to their means. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint CriticalFK.S10
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P201

abbrev g2 : ℝ := 2 * heightGap

theorem g2_pos : 0 < g2 := by have := gap_pos; unfold g2; linarith

/-- The nested layers. -/
def lv (U : Window) (c : ℝ) : ℕ → Fld U → Layer
  | 0 => twoValued U c g2 g2
  | n + 1 => fillA U univ (HH g2 g2) (lv U c n)

/-- The labels of the nested layers. -/
def Sl (c : ℝ) : ℕ → Set ℝ
  | 0 => {c - g2, c + g2}
  | n + 1 => newS (Sl c n) univ g2 g2

theorem sl_fin (c : ℝ) (n : ℕ) : (Sl c n).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton _).insert _
  | succ n ih =>
      refine ((ih.image fun t => t - g2).union (ih.image fun t => t + g2)).subset ?_
      rintro s (⟨-, h⟩ | ⟨t, ht, -, h | h⟩)
      · exact absurd (mem_univ _) h
      · exact Or.inl ⟨t, ht, h.symm⟩
      · exact Or.inr ⟨t, ht, h.symm⟩

theorem rev_lv (h1 : TV) {U : Window} (hU : IsJordanWindow U) (c : ℝ) (n : ℕ) :
    IsRev U (gffLaw U fun _ => c) (Sl c n) (lv U c n) := by
  have hg := gap_pos
  have hg2 := g2_pos
  induction n with
  | zero =>
      exact tv_rev hU.2 (h1.2 U (jordan_dir hU) c g2 g2 hg2 hg2 (by unfold g2; linarith)).1
  | succ n ih =>
      exact fill_fin h1 hU hg2 hg2 (by unfold g2; linarith) (sl_fin c n) MeasurableSet.univ ih

theorem gv_smul {U W : Window} (hU : Bornology.IsBounded (points U)) (hW : W ≤ U) (φ : Test U) (t : ℝ) :
    gv (W : Set ℂ) (t • φ) = t ^ 2 * gv (W : Set ℂ) φ :=
  IGBlueprint.Lib.N30_2AmbientCov.ambient_cov_smul_self (adm hU) hW t φ

/-- The law of a test under a field with Gaussian characters. -/
theorem chars_gauss {U : Window} {κ : Measure (Fld U)} [IsProbabilityMeasure κ] {m : ℂ → ℝ} {W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    (h : Chars κ m W) (φ : Test U) :
    κ.map (fun T => T φ) = gaussianReal (∫ z, m z * φ z) (gv (W : Set ℂ) φ).toNNReal := by
  have h0 := gv_nonneg hU hW φ
  have hm : Measurable fun T : Fld U => T φ := LQGMetric.measurable_distOn_apply φ
  have : IsProbabilityMeasure (κ.map fun T => T φ) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h2 := h (t • φ)
  have e1 : ∀ T : Fld U, cis (T (t • φ)) = Complex.exp (t * (T φ : ℝ) * Complex.I) := fun T => by
    rw [map_smul]; unfold cis; push_cast [smul_eq_mul]; ring_nf
  simp only [e1] at h2
  have e2 : ∫ z, m z * (t • φ) z = t * ∫ z, m z * φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show m z * (t * φ z) = t * (m z * φ z); ring
  rw [h2, e2, gv_smul hU hW, charGaussian, Real.coe_toNNReal _ h0]
  congr 1; push_cast; ring

/-- The mean square distance in a fibre. -/
theorem chars_sq {U : Window} {κ : Measure (Fld U)} [IsProbabilityMeasure κ] {m : ℂ → ℝ} {W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    (h : Chars κ m W) (φ : Test U) :
    ∫⁻ T, ENNReal.ofReal ((T φ - ∫ z, m z * φ z) ^ 2) ∂κ = ENNReal.ofReal (gv (W : Set ℂ) φ) := by
  have h0 := gv_nonneg hU hW φ
  have hl := chars_gauss hU hW h φ
  have hm : Measurable fun T : Fld U => T φ := LQGMetric.measurable_distOn_apply φ
  generalize (∫ z, m z * φ z) = a at *
  set v := (gv (W : Set ℂ) φ).toNNReal with hv
  have h1 : ∫⁻ T, ENNReal.ofReal ((T φ - a) ^ 2) ∂κ = ∫⁻ x, ENNReal.ofReal ((x - a) ^ 2) ∂gaussianReal a v := by
    rw [← hl, lintegral_map (by fun_prop) hm]
  have h2 : MemLp (fun x : ℝ => x - a) 2 (gaussianReal a v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const a)
  have h3 : Var[id; gaussianReal a v] = v := variance_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id] at h3
  have h4 : ∫ x, (id x : ℝ) ∂gaussianReal a v = a := integral_id_gaussianReal
  rw [h4] at h3
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun x => sq_nonneg _)]
  show ENNReal.ofReal (∫ x, (id x - a) ^ 2 ∂gaussianReal a v) = _
  rw [h3, hv, Real.coe_toNNReal _ h0]

/-- **The mean square distance to the means of a revealed layer.** -/
theorem rev_sq {U : Window} (hU : Bornology.IsBounded (points U)) {P : Measure (Fld U)}
    [IsProbabilityMeasure P] {S : Set ℝ} (hS : S.Finite) {A : Fld U → Layer} (hA : IsRev U P S A)
    (φ : Test U) :
    ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, layerMean U (A h) z * φ z) ^ 2) ∂P =
      ∫⁻ h, ENNReal.ofReal (gv (off U (A h) : Set ℂ) φ) ∂P := by
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hB : (0 : ℝ) ≤ |B0| := abs_nonneg _
  have hSB : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  have hp := presc_layer hU hB
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU measurable_id hA.meas hp (hA.idt hB hSB)
  let m : Layer → ℂ → ℝ := fun a z => clip |B0| (layerMean U a z)
  have hmm : Measurable fun q : Layer × Fld U => ENNReal.ofReal ((q.2 φ - ∫ z, m q.1 z * φ z) ^ 2) :=
    ((((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).sub
      ((hp.mm φ).comp measurable_fst)).pow_const 2).ennreal_ofReal
  have e1 : ∀ᵐ h ∂P, ∫ z, layerMean U (A h) z * φ z = ∫ z, m (A h) z * φ z := by
    filter_upwards [hA.lab] with h hl
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = clip |B0| (layerMean U (A h) z) * φ z
    rw [clip_eq (mean_abs hB (fun n hn => hSB _ (hl n hn)) z)]
  calc _ = ∫⁻ h, ENNReal.ofReal ((h φ - ∫ z, m (A h) z * φ z) ^ 2) ∂P :=
        lintegral_congr_ae (e1.mono fun h hh => by simp only [hh])
    _ = ∫⁻ q, ENNReal.ofReal ((q.2 φ - ∫ z, m q.1 z * φ z) ^ 2) ∂P.map fun h => (A h, id h) := by
        rw [lintegral_map hmm (hA.meas.prodMk measurable_id)]; rfl
    _ = ∫⁻ a, ∫⁻ T, ENNReal.ofReal ((T φ - ∫ z, m a z * φ z) ^ 2) ∂K a ∂P.map A := by
        rw [hj, Measure.lintegral_compProd hmm]
    _ = ∫⁻ a, ENNReal.ofReal (gv (off U a : Set ℂ) φ) ∂P.map A := by
        refine lintegral_congr_ae ?_
        filter_upwards [hch] with a ha
        exact chars_sq hU (off_le _ _) ha φ
    _ = _ := by rw [lintegral_map ((hp.mg φ).ennreal_ofReal) hA.meas]

/-- The cells of the nested layers shrink. -/
def Shr (U : Window) (c : ℝ) (h : Fld U) : Prop := ∀ r > 0, ∃ N, ∀ n ≥ N, ∀ k,
  idx (off U (lv U c n h)) k → ∃ a, (cel (off U (lv U c n h)) k : Set ℂ) ⊆ Metric.ball a r

theorem shr_gv {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {h : Fld U} (hh : Shr U c h)
    (φ : Test U) : Tendsto (fun n => gv (off U (lv U c n h) : Set ℂ) φ) atTop (𝓝 0) := by
  have hI : 0 ≤ ∫ z, φ z ^ 2 := integral_nonneg fun z => sq_nonneg _
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h1 : Tendsto (fun r : ℝ => (pc * r ^ 2) * ∫ z, φ z ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => (pc * r ^ 2) * ∫ z, φ z ^ 2 := by fun_prop
    have := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr1, hr2⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := hh r hr2
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gv_nonneg hU (off_le _ _) φ)]
  exact (gv_cells hU (off_le _ _) φ hr2 (hN n hn)).trans_lt hr1

end CriticalFK.P357
