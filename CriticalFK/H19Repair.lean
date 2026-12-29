import CriticalFK.P579Limit
import CriticalFK.I01StatementsActual10Geometry

/-! H19, first repair of the plan of Lemma 10.16: second clause of `P579.GapLaw`. A loop round one dual
vertex has blue perimeter 1 and red perimeter 0 and positive weight in `ordinaryLaw P` for every `P`; then
`joinedAt true` is `none`, so for a red rim the probability is positive for every `r`. It is only small.
`OrdinarySeparator_plan` is the proof of `P579Limit` with four small events instead of three. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.H19
open I01 P579

/-- `P579.GapLaw` with "small" instead of "null" in the second clause; nothing else is changed. -/
def GapLaw : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid →
    (∀ (r P : ℝ) (S : Set PalmSample), pairedLaw red e δ r P (Prod.fst ⁻¹' S) ≤
      ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) S) ∧
    (∀ κ : ℝ≥0, 0 < κ → ∀ᶠ r : ℝ in atTop, pairedLaw red e δ r (unitPerimeter r)
      {w | ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h} ≤ κ) ∧
    ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ᶠ r : ℝ in atTop, ∀ S : Set TargetedSample,
      targetedLaw e δ r (unitPerimeter r) S ≤
        C * pairedLaw red e δ r (unitPerimeter r) (Prod.snd ⁻¹' S) + η

theorem GapLaw.of_old (h : P579.GapLaw) : H19.GapLaw := fun red d e δ he hδ =>
  let ⟨h1, h2, h3⟩ := h red d e δ he hδ
  ⟨h1, fun _ _ => h2.mono fun _ h => h.le.trans zero_le, h3⟩

theorem OrdinarySeparator_plan (h1 : H19.GapLaw) (h2 : GapPorts) (h3 : GapDrawing) (h4 : GapMain)
    (h5 : GapHelper) (h6 : GapCorridor) (h7 : GapCut) (hg : I01.E9_13_actual) :
    P579.OrdinarySeparator_actual := by
  intro red d e δ he hδ m r K hr hK
  obtain ⟨ξ, D₀, hξ⟩ := S02.criticalMetricExists_proved
  have hscale : Tendsto (S18.scale A) atTop atTop := (hg ξ D₀ hξ).2
  have hP := tendsto_unitPerimeter.comp hr
  rw [ENNReal.tendsto_nhds_zero]
  intro η' hη'
  obtain ⟨η, hη, hηη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη'
  have hη : 0 < η := by exact_mod_cast hη
  obtain ⟨hfst, hchart, hlaw⟩ := h1 red d e δ he hδ
  obtain ⟨C, hC⟩ := hlaw (η/2) (by positivity)
  let κ : ℝ≥0 := η / (2 * (C+1) * 4)
  have hκ : 0 < κ := by positivity
  obtain ⟨ε, hε, hA⟩ := apart_tight h3 h4 h5 red he hδ hκ
  obtain ⟨δ₀, hδ₀, U, hUv, hU⟩ := h6 ε hε
  let κ' : ℝ≥0 := κ / (U.card + 1)
  have hκ' : 0 < κ' := by positivity
  choose! b hb0 hb using fun u hu => h2.1 u (hUv u hu) κ' hκ'
  let ε₀ : ℝ := δ₀ / (m+2)
  have hε₀ : 0 < ε₀ := by positivity
  have hmesh := h2.2 ε₀ hε₀ κ hκ
  let B : ℝ := ∑ u ∈ U, b u
  have hB : 0 ≤ B := Finset.sum_nonneg hb0
  have hport : ∀ᶠ j : ℕ in atTop, ∀ u ∈ U,
      ordinaryLaw ((2:ℝ)^j) {z | ¬ Port z u (b u * A j)} ≤ κ' :=
    (Finset.eventually_all U).2 hb
  have hj := tendsto_dyadicIndex.comp hP
  filter_upwards [hr.eventually hC, hr.eventually hA, hr.eventually (hchart κ hκ), hj.eventually hmesh,
    hj.eventually hport, hK.eventually_ge_atTop (U.card * B + 1),
    (hscale.comp hP).eventually_ge_atTop 1] with n n1 n2 n3 n4 n5 n6 n7
  simp only [Function.comp_apply] at n4 n5 n7
  set P := unitPerimeter (r n) with hPdef
  set S : Set TargetedSample := {y | y ∈ targetedBuffered e (r n) P ∧
    RegularRecord e (r n) P (passageRecord e (r n) P (targetedView e (r n) y)) ∧
    ¬ P579.ProtectedSeparator red e (r n) P y m (K n * S18.scale A P)} with hS
  let μ := pairedLaw red e δ (r n) P
  have hsub : (Prod.snd ⁻¹' S : Set (PalmSample × TargetedSample)) ⊆
      ({w | Tested e (r n) P w.2 ∧ ¬ ∀ J h, Coloured.joinedAt red w.2.main.2 = some J →
          ChartFor red w.1 w.2 J h → Apart red e (r n) P w.2 J h ε} ∪
        {w | ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h}) ∪
      (Prod.fst ⁻¹' {z | ¬ Mesh z ε₀} ∪
        ⋃ u ∈ U, Prod.fst ⁻¹' {z | ¬ Port z u (b u * A (S18.dyadicIndex P))}) := by
    rintro w ⟨w1, w2, w3⟩
    by_contra hc
    rw [mem_union, not_or, mem_union, not_or, mem_union, not_or] at hc
    obtain ⟨⟨c1, c0⟩, c2, c3⟩ := hc
    obtain ⟨J, h, hJ, hz⟩ := not_not.1 c0
    have c2 : Mesh w.1 ε₀ := not_not.1 c2
    have c3 : ∀ u ∈ U, Port w.1 u (b u * A (S18.dyadicIndex P)) := fun u hu => by
      by_contra ha
      exact c3 (mem_iUnion₂.2 ⟨u, hu, ha⟩)
    have hAp : Apart red e (r n) P w.2 J h ε := by
      by_contra ha
      exact c1 ⟨⟨w1, w2⟩, fun hq => ha (hq J h hJ hz)⟩
    have hs : (0:ℝ) < S18.scale A P := lt_of_lt_of_le one_pos n7
    have hpr := protected_of (m := m) (b := B * S18.scale A P) h7 hJ hz hAp hU c2
      (by
        have : ((m+1 : ℕ) : ℝ) < m + 2 := by push_cast; linarith
        calc ((m+1 : ℕ) : ℝ) * ε₀ < (m+2) * ε₀ := by gcongr
          _ = δ₀ := by simp only [ε₀]; field_simp)
      (by positivity)
      (fun u hu => by
        obtain ⟨c, w', p1, p2, p3, p4, p5⟩ := c3 u hu
        refine ⟨c, w', p1, p2, p3, p4.trans ?_, p5⟩
        have : b u ≤ B := Finset.single_le_sum hb0 hu
        exact mul_le_mul_of_nonneg_right this hs.le)
    refine w3 ?_
    obtain ⟨J', q1, j, q2, q3, q4⟩ := hpr
    refine ⟨J', q1, j, q2, q3.trans (max_le ?_ ?_), q4⟩
    · have : (1:ℝ) ≤ K n := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]) n6
      nlinarith
    · calc (U.card : ℝ) * (B * S18.scale A P) = (U.card * B) * S18.scale A P := by ring
        _ ≤ K n * S18.scale A P := by gcongr; linarith
  have hport' : μ (⋃ u ∈ U, Prod.fst ⁻¹' {z | ¬ Port z u (b u * A (S18.dyadicIndex P))}) ≤ κ := by
    refine (measure_biUnion_finset_le U _).trans ?_
    calc ∑ u ∈ U, μ (Prod.fst ⁻¹' {z | ¬ Port z u (b u * A (S18.dyadicIndex P))})
        ≤ ∑ _u ∈ U, (κ' : ℝ≥0∞) := Finset.sum_le_sum fun u hu => (hfst _ _ _).trans (n5 u hu)
      _ = ((U.card * κ' : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
      _ ≤ κ := by
          have : (U.card : ℝ≥0) * κ' ≤ κ := by
            simp only [κ']
            rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
            gcongr
            simp
          exact_mod_cast this
  have hbad : μ (Prod.snd ⁻¹' S) ≤ ((4 * κ : ℝ≥0) : ℝ≥0∞) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ (κ + κ : ℝ≥0∞) + (κ + κ) := by
            refine add_le_add ((measure_union_le _ _).trans (add_le_add n2 n3))
              ((measure_union_le _ _).trans (add_le_add ((hfst _ _ _).trans n4) hport'))
      _ = _ := by push_cast; ring
  refine ((n1 S).trans ?_).trans hηη.le
  calc (C : ℝ≥0∞) * μ (Prod.snd ⁻¹' S) + (η/2 : ℝ≥0) ≤ C * ((4 * κ : ℝ≥0) : ℝ≥0∞) + (η/2 : ℝ≥0) := by
        gcongr
    _ ≤ η := by
        have h0 : C * (4 * κ) + η/2 ≤ η := by
          have : C * (4 * κ) ≤ η/2 := by
            simp only [κ]
            rw [← NNReal.coe_le_coe]
            push_cast
            have hc := C.coe_nonneg
            have hh := η.coe_nonneg
            rw [show (C:ℝ) * (4 * (η / (2 * (C+1) * 4))) = (C/(C+1)) * (η/2) by field_simp]
            have : (C:ℝ)/(C+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
          calc _ ≤ η/2 + η/2 := by gcongr
            _ = η := add_halves η
        exact_mod_cast h0

/-- The first step in its official wording, from the plan with the repaired `GapLaw`. -/
theorem OrdinarySeparator_actual_repaired (h1 : CriticalFK.H19.GapLaw) (h2 : CriticalFK.P579.GapPorts)
    (h3 : CriticalFK.P579.GapDrawing) (h4 : CriticalFK.P579.GapMain) (h5 : CriticalFK.P579.GapHelper)
    (h6 : CriticalFK.P579.GapCorridor) (h7 : CriticalFK.P579.GapCut) (hg : CriticalFK.I01.E9_13_actual) :
    CriticalFK.I01.OrdinarySeparator_actual :=
  OrdinarySeparator_plan h1 h2 h3 h4 h5 h6 h7 hg

end CriticalFK.H19
