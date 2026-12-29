import CriticalFK.P579Ordinary
import CriticalFK.S02ExistingProofs
import CriticalFK.I01StatementsMetric

/-! P579: the two halves give `Apart`; then the limit statement of Lemma 10.16, first part. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P579
open I01

section Halves
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {h : JSphere J → ST1.Sphere}

theorem near_split : S20.nearSet (passagePieces red e r P y J) =
    closure (nearMain red e r P y J) ∪ closure (nearHelper red e r P y J) := by
  rw [← closure_union]
  unfold S20.nearSet nearMain nearHelper
  congr 1
  ext x; simp only [mem_union]; tauto

theorem far_split : S20.farSet (passagePieces red e r P y J) =
    closure (farMain red e r P y J) ∪ closure (farHelper red e r P y J) := by
  rw [← closure_union]
  unfold S20.farSet farMain farHelper
  congr 1
  ext x; simp only [mem_union]; tauto

theorem helper_empty (he : e.hasHelper = false) :
    nearHelper red e r P y J = ∅ ∧ farHelper red e r P y J = ∅ := by
  constructor <;> simp [nearHelper, farHelper, passagePieces, he]

theorem usedArc_mono {S S' : Set ℕ} (hS : S ⊆ S') : usedArc red e r y J S ⊆ usedArc red e r y J S' := by
  intro z hz
  unfold usedArc EmbeddedDisk.arc at hz ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨hi, hz⟩ := mem_iUnion.1 hi
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨hi.1, hS hi.2⟩, hz⟩⟩

theorem usedArc_subset_far (he : e.hasHelper = true) :
    usedArc red e r y J {i | (e.regime.D : ℝ) * P ≤ i} ⊆ farMain red e r P y J := by
  intro x hx
  unfold farMain
  refine .inl (.inr ?_)
  have h : usedArc red e r y J {i | (e.regime.D : ℝ) * P ≤ i} ⊆
      usedArc red e r y J {i | min ((e.regime.D : ℝ) * P) (((e.regime.D : ℝ) - (e.regime.v : ℝ)) * P) ≤ i} :=
    usedArc_mono fun i (hi : (e.regime.D : ℝ) * P ≤ i) => show _ ≤ (i : ℝ) from (min_le_left _ _).trans hi
  have hx := h hx
  simp only [passagePieces, he, ite_true]
  exact .inl hx

theorem exterior_subset (he : e.kind ≠ .initialWall) :
    closure (Coloured.interiorAt red J).cellᶜ ⊆ farMain red e r P y J := by
  intro x hx
  unfold farMain
  refine .inr ?_
  simp only [passagePieces, he, ite_false]
  exact hx

/-- Without a helper the main half is everything. -/
theorem apart_plain (he : e.hasHelper = false) {ε₁ ε' ε₂ : ℝ}
    (hM : MainGood red e r P y J h ε₁ ε' ε₂) : Apart red e r P y J h ε₁ := by
  obtain ⟨hw, N, F, hN, hnN, hNc, hF, hfF, hFc, hun, hNF, -⟩ := hM
  obtain ⟨h1, h2⟩ := helper_empty (red := red) (r := r) (P := P) (y := y) (J := J) he
  have hn := near_split (red := red) (e := e) (r := r) (P := P) (y := y) (J := J)
  have hf := far_split (red := red) (e := e) (r := r) (P := P) (y := y) (J := J)
  rw [h1, closure_empty, union_empty] at hn
  rw [h2, closure_empty, union_empty] at hf
  refine ⟨?_, N, F, hN, hn ▸ hnN, hNc, hF, hf ▸ hfF, hFc, hun, hNF⟩
  rw [hf]
  by_cases hk : e.kind = .initialWall
  · exact .inl (hw hk)
  · exact .inr ((exterior_subset hk).trans subset_closure)

/-- With a helper: the constants of one half are the tolerances of the other. -/
theorem apart_helped (he : e.hasHelper = true) {ε₁ ε₂ κ₁ κ₂ : ℝ}
    (hM : MainGood red e r P y J h ε₁ κ₁ ε₂) (hH : HelperGood red e r P y J h κ₁ ε₁ κ₂) :
    Apart red e r P y J h (min (min ε₁ ε₂) (min κ₁ κ₂)) := by
  obtain ⟨hw, N, F, hN, hnN, hNc, hF, hfF, hFc, hun, hNF, hx⟩ := hM
  obtain ⟨hN4, hF6, hFK, hcl⟩ := hx he
  obtain ⟨hKc, h4, N', F', hN', hnN', hN4', hNK, hF', hfF', hFK', hFa, hF6', hNF', hNa', hcl'⟩ := hH
  have hk : e.kind ≠ .initialWall := by
    intro hk; simp [PassageCase.hasHelper, hk] at he
  refine ⟨.inr ?_, N ∪ N', F ∪ F', ?_, ?_, union_subset hNc (hNK.trans hKc), ?_, ?_,
    union_subset hFc (hFK'.trans hKc), hun.mono subset_union_left subset_union_left, ?_⟩
  · rw [far_split]
    exact ((exterior_subset hk).trans subset_closure).trans subset_union_left
  · obtain ⟨s, hs⟩ := h4
    exact IsConnected.union ⟨s, hN4 hs, hN4' hs⟩ hN hN'
  · rw [near_split]; exact union_subset_union hnN hnN'
  · obtain ⟨s, hs, hsa⟩ := hFa
    refine IsConnected.union ⟨s, hfF ⟨subset_closure (usedArc_subset_far he hsa), ?_⟩, hs⟩ hF hF'
    exact hKc (hFK' hs)
  · rw [far_split]
    rintro x ⟨hx | hx, hc⟩
    · exact .inl (hfF ⟨hx, hc⟩)
    · exact .inr (hfF' hx)
  · rintro x (hx | hx) x' (hx' | hx')
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hNF x hx x' hx')
    · by_contra hlt
      have hlt := (not_le.1 hlt).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨s, hs, hd⟩ := hcl x hx x' (hFK' hx') hlt
      have := hF6' s hs x' hx'
      rw [dist_comm] at this
      linarith
    · by_cases hK : x' ∈ (usedDisk red e r y J).cell
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hNa' x hx x' (hFK ⟨hx', hK⟩))
      · by_contra hlt
        have hlt := (not_le.1 hlt).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨s, hs, hd⟩ := hcl' x hx x' (hFc hx') hK hlt
        have := hF6 s hs x' hx'
        rw [dist_comm] at this
        linarith
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hNF' x hx x' hx')

end Halves

/-- `Apart` with one constant, up to small probability. -/
theorem apart_tight (hD : GapDrawing) (hM : GapMain) (hH : GapHelper) (red : Bool) {d : ℕ} {e : PassageCase}
    {δ : TargetedDesign} (he : e.Valid d) (hδ : δ.Valid) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r : ℝ in atTop, let P := unitPerimeter r
      pairedLaw red e δ r P {w | Tested e r P w.2 ∧ ¬ ∀ J h, Coloured.joinedAt red w.2.main.2 = some J →
        ChartFor red w.1 w.2 J h → Apart red e r P w.2 J h ε} ≤ η := by
  have hη2 : 0 < η/2 := by positivity
  obtain ⟨ε₁, hε₁, hm⟩ := hM hD red d e δ he hδ (η/2) hη2
  by_cases hh : e.hasHelper = true
  · obtain ⟨κ₁, hκ₁, hk⟩ := hH hD red d e δ he hh hδ (η/2) hη2
    obtain ⟨ε₂, hε₂, hm⟩ := hm κ₁ hκ₁
    obtain ⟨κ₂, hκ₂, hk⟩ := hk ε₁ hε₁
    refine ⟨min (min ε₁ ε₂) (min κ₁ κ₂), by positivity, ?_⟩
    filter_upwards [hm, hk] with r h1 h2
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add h1 h2).trans (le_of_eq (by rw [← ENNReal.coe_add, add_halves]))))
    rintro w ⟨ht, hw⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    refine hw fun J h hJ hz => ?_
    have a1 : MainGood red e r (unitPerimeter r) w.2 J h ε₁ κ₁ ε₂ := by
      by_contra ha; exact hc.1 ⟨ht, fun hq => ha (hq J h hJ hz)⟩
    have a2 : HelperGood red e r (unitPerimeter r) w.2 J h κ₁ ε₁ κ₂ := by
      by_contra ha; exact hc.2 ⟨ht, fun hq => ha (hq J h hJ hz)⟩
    exact apart_helped hh a1 a2
  · obtain ⟨ε₂, hε₂, hm⟩ := hm 1 one_pos
    refine ⟨ε₁, hε₁, ?_⟩
    filter_upwards [hm] with r h1
    refine (measure_mono ?_).trans (h1.trans (by
      exact_mod_cast (NNReal.half_le_self η)))
    rintro w ⟨ht, hw⟩
    refine ⟨ht, fun hq => hw fun J h hJ hz => apart_plain (by simpa using hh) (hq J h hJ hz)⟩

theorem tendsto_unitPerimeter : Tendsto unitPerimeter atTop atTop := by
  unfold unitPerimeter
  have h1 : Tendsto (fun r : ℝ => (2 / Real.pi^2) * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  exact h1.atTop_mul_atTop₀ Real.tendsto_log_atTop

theorem tendsto_dyadicIndex : Tendsto S18.dyadicIndex atTop atTop := by
  unfold S18.dyadicIndex
  have h1 : Tendsto (fun P : ℝ => Real.log P / Real.log 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_floor_atTop.comp h1).eventually_ge_atTop (b : ℤ)] with P hP
  simp only [Function.comp_apply] at hP
  omega

theorem OrdinarySeparator_plan (h1 : GapLaw) (h2 : GapPorts) (h3 : GapDrawing) (h4 : GapMain)
    (h5 : GapHelper) (h6 : GapCorridor) (h7 : GapCut) (hg : I01.E9_13_actual) :
    OrdinarySeparator_actual := by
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
  let κ : ℝ≥0 := η / (2 * (C+1) * 3)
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
  filter_upwards [hr.eventually hC, hr.eventually hA, hr.eventually hchart, hj.eventually hmesh,
    hj.eventually hport, hK.eventually_ge_atTop (U.card * B + 1),
    (hscale.comp hP).eventually_ge_atTop 1] with n n1 n2 n3 n4 n5 n6 n7
  simp only [Function.comp_apply] at n4 n5 n7
  set P := unitPerimeter (r n) with hPdef
  set S : Set TargetedSample := {y | y ∈ targetedBuffered e (r n) P ∧
    RegularRecord e (r n) P (passageRecord e (r n) P (targetedView e (r n) y)) ∧
    ¬ ProtectedSeparator red e (r n) P y m (K n * S18.scale A P)} with hS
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
  have hbad : μ (Prod.snd ⁻¹' S) ≤ ((3 * κ : ℝ≥0) : ℝ≥0∞) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ (κ + 0 : ℝ≥0∞) + (κ + κ) := by
            refine add_le_add ((measure_union_le _ _).trans (add_le_add n2 n3.le))
              ((measure_union_le _ _).trans (add_le_add ((hfst _ _ _).trans n4) hport'))
      _ = _ := by push_cast; ring
  refine ((n1 S).trans ?_).trans hηη.le
  calc (C : ℝ≥0∞) * μ (Prod.snd ⁻¹' S) + (η/2 : ℝ≥0) ≤ C * ((3 * κ : ℝ≥0) : ℝ≥0∞) + (η/2 : ℝ≥0) := by
        gcongr
    _ ≤ η := by
        have h0 : C * (3 * κ) + η/2 ≤ η := by
          have : C * (3 * κ) ≤ η/2 := by
            simp only [κ]
            rw [← NNReal.coe_le_coe]
            push_cast
            have hc := C.coe_nonneg
            have hh := η.coe_nonneg
            rw [show (C:ℝ) * (3 * (η / (2 * (C+1) * 3))) = (C/(C+1)) * (η/2) by field_simp]
            have : (C:ℝ)/(C+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
          calc _ ≤ η/2 + η/2 := by gcongr
            _ = η := add_halves η
        exact_mod_cast h0

end CriticalFK.P579
