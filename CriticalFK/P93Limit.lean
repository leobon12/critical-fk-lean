import CriticalFK.P93Prob
import CriticalFK.S04Statements2
import MoT.S03A9AD
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Passage from the boundary masses below two to the critical one, by a
bump function between two intervals and Fatou's lemma. The only input is the
first clause of `S04.U4_2_local_chaos`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Window} {I : Set ℝ} {H : Ω → Fld U}

/-- A bump equal to one on `[a+δ, b-δ]`, positive exactly on `(a,b)`. -/
def bump (a b δ : ℝ) (h0 : 0 < δ) (h : a + 2 * δ < b) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 2 - δ, (b - a) / 2, by linarith, by linarith⟩

section bump
variable {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)

theorem bump_tsupport : tsupport (bump a b δ h0 h) = Icc a b := by
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  congr 1 <;> simp only [bump] <;> ring

theorem bump_support : Function.support (bump a b δ h0 h) = Ioo a b := by
  rw [ContDiffBump.support_eq, Real.ball_eq_Ioo]
  congr 1 <;> simp only [bump] <;> ring

theorem bump_one {x : ℝ} (hx : x ∈ Icc (a + δ) (b - δ)) : bump a b δ h0 h x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Real.closedBall_eq_Icc]
  simp only [bump]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The tested integral of a measure. -/
def tst (ν : Measure ℝ) : ℝ := ∫ x, bump a b δ h0 h x ∂ν

theorem tst_eq (ν : Measure ℝ) :
    tst h0 h ν = (∫⁻ x, ENNReal.ofReal (bump a b δ h0 h x) ∂ν).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (bump a b δ h0 h).nonneg)
    (bump a b δ h0 h).continuous.aestronglyMeasurable

theorem lint_le (ν : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (bump a b δ h0 h x) ∂ν ≤ ν (Ioo a b) := by
  rw [← lintegral_indicator_one (measurableSet_Ioo (a := a) (b := b))]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_one.2 (bump a b δ h0 h).le_one
  · have : bump a b δ h0 h x = 0 := by
      rw [← Function.notMem_support, bump_support]; exact hx
    simp [this]

theorem le_lint (ν : Measure ℝ) :
    ν (Icc (a + δ) (b - δ)) ≤ ∫⁻ x, ENNReal.ofReal (bump a b δ h0 h x) ∂ν := by
  rw [← lintegral_indicator_one (measurableSet_Icc (a := a + δ) (b := b - δ))]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Icc (a + δ) (b - δ)
  · rw [indicator_of_mem hx, bump_one h0 h hx]; simp
  · rw [indicator_of_notMem hx]; exact zero_le

theorem tst_le (ν : Measure ℝ) : ENNReal.ofReal (tst h0 h ν) ≤ ν (Ioo a b) := by
  rw [tst_eq]; exact ENNReal.ofReal_toReal_le.trans (lint_le h0 h ν)

theorem le_tst {ν : Measure ℝ} (hν : ν (Icc a b) < ⊤) :
    ν (Icc (a + δ) (b - δ)) ≤ ENNReal.ofReal (tst h0 h ν) := by
  rw [tst_eq, ENNReal.ofReal_toReal
    ((lint_le h0 h ν).trans_lt ((measure_mono Ioo_subset_Icc_self).trans_lt hν)).ne]
  exact le_lint h0 h ν

theorem measurable_tst : Measurable fun ν : Measure ℝ => tst h0 h ν := by
  simp only [tst_eq]
  exact (Measure.measurable_lintegral
    (bump a b δ h0 h).continuous.measurable.ennreal_ofReal).ennreal_toReal

end bump

theorem measurable_below (γ : ℝ) (hI : FlatEdge U I) :
    Measurable (S04.boundaryBelow γ I : Fld U → Measure ℝ) := by
  have h := ((S03A2M.choice_borel γ).2 U I hI).1
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact ((Measure.measurable_coe hs).comp h).const_mul _

theorem gap_ne {γ : ℝ} (hγ : γ < 2) : (ENNReal.ofReal (S04.gap γ))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by unfold S04.gap; linarith)).ne'

omit [IsProbabilityMeasure P] in
/-- Below two the masses of compact parts of the edge are finite. -/
theorem below_finite (hI : FlatEdge U I) (hm : AEMeasurable H P) (hH : LocGFFEdge U I (P.map H))
    {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∀ᵐ ω ∂P, S04.boundaryBelow γ I (H ω) K < ⊤ := by
  filter_upwards [ae_of_ae_map hm (S03A9A.edge_good hγ hI hH)] with ω hω
  exact ENNReal.mul_lt_top (gap_ne hγ.2).lt_top (hω.lim.2.1 K hK hKI)

theorem critical_spec (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) :
    S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I) (S04.boundaryCritical U I) :=
  (hC.1 U I hI).1

theorem critical_finite (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∀ᵐ ω ∂P, S04.boundaryCritical U I (H ω) K < ⊤ := by
  filter_upwards [ae_of_ae_map hm ((critical_spec hC hI).2 _ inferInstance hH).1] with ω hω
  exact hω.2 K hK hKI

/-- The tested masses converge in probability on the given space. -/
theorem tst_tendsto (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)
    (hab : Icc a b ⊆ I) :
    TendstoInMeasure P (fun γ ω => tst h0 h (S04.boundaryBelow γ I (H ω))) (𝓝[<] (2 : ℝ))
      (fun ω => tst h0 h (S04.boundaryCritical U I (H ω))) := by
  refine tendstoInMeasure_of fun ε hε => ?_
  have h1 := ((critical_spec hC hI).2 _ inferInstance hH).2 (bump a b δ h0 h)
    (bump a b δ h0 h).continuous (bump a b δ h0 h).hasCompactSupport
    (by rw [bump_tsupport]; exact hab) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun _ => zero_le) fun γ => ?_
  exact Measure.le_map_apply hm {k : Fld U | ε < |tst h0 h (S04.boundaryBelow γ I k) -
    tst h0 h (S04.boundaryCritical U I k)|}

/-- **Positive moments pass to the critical mass.** -/
theorem critical_pos (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)
    (hab : Icc a b ⊆ I) {γ₀ s : ℝ} (hγ₀ : γ₀ < 2) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hb : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, S04.boundaryBelow γ I (H ω) (Icc a b) ^ s ∂P ≤ C) :
    ∫⁻ ω, S04.boundaryCritical U I (H ω) (Icc (a + δ) (b - δ)) ^ s ∂P ≤ C := by
  have h1 := moment_limit (c := fun _ _ => 1) (c₀ := fun _ => 1) (s := s) hγ₀
    (fun γ _ => ((measurable_tst h0 h).comp_aemeasurable
      ((measurable_below γ hI).comp_aemeasurable hm)).const_mul 1)
    (tst_tendsto hC hI hm hH h0 h hab) (fun _ => tendsto_const_nhds) (C := C) fun γ hγ => by
      refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hs).trans (hb γ hγ)
      rw [one_mul]
      exact (tst_le h0 h _).trans (measure_mono Ioo_subset_Icc_self)
  refine (lintegral_mono_ae ?_).trans h1
  filter_upwards [critical_finite hC hI hm hH isCompact_Icc hab] with ω hω
  rw [one_mul]
  exact ENNReal.rpow_le_rpow (le_tst h0 h hω) hs

/-- **Negative moments pass to the critical mass**, with a positive factor
which converges for each field. -/
theorem critical_neg (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)
    (hab : Icc a b ⊆ I) {γ₀ q : ℝ} (hγ₀ : γ₀ ∈ Ico 0 2) (hq : 0 < q) {c : ℝ → Ω → ℝ} {c₀ : Ω → ℝ}
    (hcm : ∀ γ, AEMeasurable (c γ) P) (hc0 : ∀ γ ω, 0 < c γ ω) (hc0' : ∀ ω, 0 < c₀ ω)
    (hc : ∀ ω, Tendsto (fun γ => c γ ω) (𝓝[<] (2 : ℝ)) (𝓝 (c₀ ω))) {C : ℝ≥0∞}
    (hb : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, (ENNReal.ofReal (c γ ω) *
      S04.boundaryBelow γ I (H ω) (Icc (a + δ) (b - δ))) ^ (-q) ∂P ≤ C) :
    ∫⁻ ω, (ENNReal.ofReal (c₀ ω) * S04.boundaryCritical U I (H ω) (Ioo a b)) ^ (-q) ∂P ≤ C := by
  have h1 := moment_limit (c := c) (c₀ := c₀) (s := -q) hγ₀.2
    (fun γ _ => (hcm γ).mul ((measurable_tst h0 h).comp_aemeasurable
      ((measurable_below γ hI).comp_aemeasurable hm)))
    (tst_tendsto hC hI hm hH h0 h hab) hc (C := C) fun γ hγ => by
      refine (lintegral_mono_ae ?_).trans (hb γ hγ)
      filter_upwards [below_finite hI hm hH ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩ isCompact_Icc hab] with ω hω
      refine S03A9A.neg_antitone hq ?_
      rw [ENNReal.ofReal_mul (hc0 γ ω).le]
      gcongr
      exact le_tst h0 h hω
  refine (lintegral_mono fun ω => S03A9A.neg_antitone hq ?_).trans h1
  rw [ENNReal.ofReal_mul (hc0' ω).le]
  gcongr
  exact tst_le h0 h _

/-- Near two the mass of an interval is not small. -/
theorem below_lower (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {a b : ℝ} (hlt : a < b) (hab : Icc a b ⊆ I) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ γ₀ δ : ℝ, γ₀ < 2 ∧ 0 < δ ∧ ∀ γ ∈ Ioo γ₀ 2,
      P {ω | S04.boundaryBelow γ I (H ω) (Ioo a b) < ENNReal.ofReal δ} ≤ ε := by
  have h0 : 0 < (b - a) / 4 := by linarith
  have h : a + 2 * ((b - a) / 4) < b := by linarith
  have hpos : ∀ᵐ ω ∂P, 0 < tst h0 h (S04.boundaryCritical U I (H ω)) := by
    filter_upwards [ae_of_ae_map hm ((hC.1 U I hI).2 _ inferInstance hH),
      critical_finite hC hI hm hH isCompact_Icc hab] with ω h1 h2
    have h3 := h1.2 (Ioo (a + (b - a) / 4) (b - (b - a) / 4)) isOpen_Ioo
      (nonempty_Ioo.2 (by linarith)) (fun x hx => hab ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ENNReal.ofReal_pos.1 ((h3.trans_le (measure_mono Ioo_subset_Icc_self)).trans_le
      (le_tst h0 h h2))
  obtain ⟨γ₀, δ, hγ₀, hδ, ht⟩ := lower_tail ((measurable_tst h0 h).comp_aemeasurable
    ((critical_spec hC hI).1.comp_aemeasurable hm)) hpos (tst_tendsto hC hI hm hH h0 h hab) hε
  refine ⟨γ₀, δ, hγ₀, hδ, fun γ hγ => (measure_mono fun ω hω => ?_).trans (ht γ hγ)⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff hδ).1 ((tst_le h0 h _).trans_lt hω))

/-- Near two the mass of a compact interval is not large. -/
theorem below_upper (hC : S04.U4_2_local_chaos) (hI : FlatEdge U I) (hm : AEMeasurable H P)
    (hH : LocGFFEdge U I (P.map H)) {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)
    (hab : Icc a b ⊆ I) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ T : ℝ, γ₀ ∈ Ico 0 2 ∧ 1 ≤ T ∧ ∀ γ ∈ Ioo γ₀ 2,
      P {ω | ENNReal.ofReal T < S04.boundaryBelow γ I (H ω) (Icc (a + δ) (b - δ))} ≤ ε := by
  obtain ⟨γ₀, T, hγ₀, hT, ht⟩ := upper_tail ((measurable_tst h0 h).comp_aemeasurable
    ((critical_spec hC hI).1.comp_aemeasurable hm)) (tst_tendsto hC hI hm hH h0 h hab) hε
  refine ⟨max γ₀ 0, T, ⟨le_max_right _ _, max_lt hγ₀ two_pos⟩, hT, fun γ hγ => ?_⟩
  refine (measure_mono_ae ?_).trans (ht γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩)
  filter_upwards [below_finite hI hm hH ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩
    isCompact_Icc hab] with ω hω h2
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 (lt_of_lt_of_le h2 (le_tst h0 h hω))).1

end CriticalFK.P93
