import CriticalFK.P98AreaPack
import CriticalFK.P98LenPack
import CriticalFK.P98Maps
import CriticalFK.P98Field

/-! P98: **U4.2-untilted-limit**, from the critical boundary measure and the Whitney estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape slab stripBoundary compactify)

theorem area_int (γ : ℝ) (ω : StripNoise) (f : ℂ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(S04.stripArea γ (stripShape γ ω)).map compactify = ∫ z, f (compactify z) ∂areaM γ ω :=
  integral_map measurable_compactify.aemeasurable hf.aestronglyMeasurable

theorem len_int (γ : ℝ) (ω : StripNoise) (f : ℂ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(S04.stripLengthInitial γ (stripShape γ ω)).map compactify = ∫ x, f (compactify (stripBoundary x)) ∂lenI γ ω := by
  rw [len_map, Measure.map_map measurable_compactify P90.measurable_stripBoundary]
  exact integral_map (measurable_compactify.comp P90.measurable_stripBoundary).aemeasurable hf.aestronglyMeasurable

theorem one_int {E : Type} [MeasurableSpace E] (μ : Measure E) : ∫ _, (1 : ℝ) ∂μ = (μ univ).toReal := by
  rw [integral_const, smul_eq_mul, mul_one]; rfl

theorem subsingleton_null {E : Type} [MeasurableSpace E] {μ : Measure E} (h : ∀ x, μ {x} = 0) {S : Set E} (hS : S.Subsingleton) :
    μ S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact measure_empty
  · exact h x

theorem critical_null (hC : S04.U4_2_local_chaos) : ∀ᵐ ω ∂stripNoiseLaw,
    let A := (S04.stripArea 2 (stripShape 2 ω)).map compactify
    let B := (S04.stripLengthInitial 2 (stripShape 2 ω)).map compactify
    A S04.boundaryCircle = 0 ∧ A {-1, 1} = 0 ∧ B {-1, 1} = 0 ∧ (∀ z, A {z} = 0 ∧ B {z} = 0) := by
  filter_upwards [shape_critical, edge_critical hC] with ω h1 h2
  have hoffA : areaM 2 ω (points quantumStrip)ᶜ = 0 := area_off 2 _ le_rfl
  have hoffB : lenI 2 ω ({0}ᶜ)ᶜ = 0 := by rw [lenI_two]; exact h2.1.1
  have hA1 : ∀ z, areaM 2 ω {z} = 0 := by
    intro z
    show S04.stripArea 2 (stripShape 2 ω) {z} = 0
    rw [S04.stripArea, ite_eq_left rfl]; exact h1.1.2.1.2.1 z
  have hB1 : ∀ x, lenI 2 ω {x} = 0 := by intro x; rw [lenI_two]; exact h2.2.1 x
  have hcm : MeasurableSet S04.boundaryCircle := measurableSet_eq_fun measurable_norm measurable_const
  have hA0 : (S04.stripArea 2 (stripShape 2 ω)).map compactify S04.boundaryCircle = 0 := by
    rw [Measure.map_apply measurable_compactify hcm, inter_eq hoffA]
    convert measure_empty (μ := areaM 2 ω)
    exact eq_empty_of_forall_notMem fun z hz => compactify_circle hz.2 hz.1
  have hB : ∀ S : Set ℂ, MeasurableSet S → (S04.stripLengthInitial 2 (stripShape 2 ω)).map compactify S =
      lenI 2 ω ((fun x => compactify (stripBoundary x)) ⁻¹' S ∩ {0}ᶜ) := fun S hS => by
    rw [len_map, Measure.map_map measurable_compactify P90.measurable_stripBoundary,
      Measure.map_apply (measurable_compactify.comp P90.measurable_stripBoundary) hS, inter_eq hoffB]
    rfl
  refine ⟨hA0, measure_mono_null ?_ hA0, ?_, fun z => ⟨?_, ?_⟩⟩
  · rintro z (rfl | hz)
    · show ‖(-1 : ℂ)‖ = 1
      simp
    · rw [mem_singleton_iff.1 hz]
      show ‖(1 : ℂ)‖ = 1
      simp
  · rw [hB _ (measurableSet_insert.2 (measurableSet_singleton _))]
    convert measure_empty (μ := lenI 2 ω)
    exact eq_empty_of_forall_notMem fun x hx => boundary_ends hx.2 hx.1
  · rw [Measure.map_apply measurable_compactify (measurableSet_singleton z), inter_eq hoffA]
    exact subsingleton_null hA1 fun x hx y hy => compactify_inj hx.2 hy.2 (hx.1.trans hy.1.symm)
  · rw [hB _ (measurableSet_singleton z)]
    exact subsingleton_null hB1 fun x hx y hy => boundary_inj hx.2 hy.2 (hx.1.trans hy.1.symm)

theorem values_two (hC : S04.U4_2_local_chaos) (hW : S04.U4_2_whitney) : ∀ᵐ ω ∂stripNoiseLaw,
    0 < S04.shapeArea 2 ω ∧ S04.shapeArea 2 ω < ⊤ ∧ 0 < S04.shapePerimeter 2 ω ∧ S04.shapePerimeter 2 ω < ⊤ := by
  obtain ⟨q, γ₀, hq, hγ₀, ⟨C, hCt, h1⟩, -⟩ := area_pack hW
  obtain ⟨q', γ₁, hq', hγ₁, ⟨C', hCt', h1'⟩, -⟩ := len_pack hC
  have fin : ∀ {X : StripNoise → ℝ≥0∞} {s : ℝ} {D : ℝ≥0∞}, Measurable X → 0 < s → D < ⊤ → ∫⁻ ω, X ω ^ s ∂stripNoiseLaw ≤ D →
      ∀ᵐ ω ∂stripNoiseLaw, X ω < ⊤ := fun hX hs hD h => by
    filter_upwards [ae_lt_top (hX.pow_const _) (h.trans_lt hD).ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos hs).1 hω
  have f1 := fin (measurable_areaM 2 MeasurableSet.univ) hq hCt (h1 2 ⟨hγ₀.2, le_rfl⟩)
  have f2 := fin (measurable_lenIs hC 2 MeasurableSet.univ) hq' hCt' (h1' 2 ⟨hγ₁, le_rfl⟩)
  filter_upwards [f1, f2, shape_critical, edge_critical hC] with ω g1 g2 g3 g4
  rw [perimeter_eq]
  refine ⟨?_, g1, ?_, g2⟩
  · have hne : (points quantumStrip).Nonempty := ⟨Complex.log Complex.I, S06P9.conf_log.maps (S03F1.mem_half.2 (by simp))⟩
    have h := g3.1.2.1.2.2 _ quantumStrip.isOpen Subset.rfl hne
    refine lt_of_lt_of_le h ?_
    show _ ≤ S04.stripArea 2 (stripShape 2 ω) univ
    rw [S04.stripArea, ite_eq_left rfl]
    exact measure_mono (subset_univ _)
  · rw [lenI_two]
    exact lt_of_lt_of_le (g4.2.2 _ isOpen_compl_singleton ⟨1, one_ne_zero⟩ Subset.rfl) (measure_mono (subset_univ _))

theorem U4_2_untilted_limit_of (hC : CriticalFK.S04.U4_2_local_chaos) (hW : CriticalFK.S04.U4_2_whitney) :
    CriticalFK.S04.U4_2_untilted_limit := by
  obtain ⟨q, γ₀, hq, hγ₀, ⟨C, hCt, a1⟩, a2, a3⟩ := area_pack hW
  obtain ⟨q', γ₁, hq', hγ₁, ⟨C', hCt', b1⟩, b2, b3⟩ := len_pack hC
  have hbm : Measurable fun x => compactify (stripBoundary x) := measurable_compactify.comp P90.measurable_stripBoundary
  refine ⟨shape_tendsto, fun γ hγ => ⟨measurable_area γ, measurable_len hC γ, ?_⟩, fun f => ?_, fun f => ?_, ?_, ?_, ?_, critical_null hC⟩
  · rcases hγ with h | rfl
    · exact values_lt (P90.sub_mem h)
    · exact values_two hC hW
  · simp only [area_int _ _ f f.continuous]
    exact a3 _ (f.continuous.comp_continuousOn compactify_cont) (f.continuous.measurable.comp measurable_compactify) ‖f‖
      (norm_nonneg _) fun x => f.norm_coe_le_norm _
  · simp only [len_int _ _ f f.continuous]
    exact b3 _ (f.continuous.comp_continuousOn boundary_cont) (f.continuous.measurable.comp hbm) ‖f‖
      (norm_nonneg _) fun x => f.norm_coe_le_norm _
  · have h := a3 (fun _ => 1) continuousOn_const measurable_const 1 zero_le_one fun _ => by simp
    simp only [one_int] at h
    exact h
  · have h := b3 (fun _ => 1) continuousOn_const measurable_const 1 zero_le_one fun _ => by simp
    simp only [one_int] at h
    simp only [perimeter_eq]
    exact h
  · let s := min q q'
    have hs : 0 < s := lt_min hq hq'
    let g := max γ₀ γ₁
    have hg : S04.Subcritical g := ⟨lt_max_of_lt_left hγ₀.1, max_lt hγ₀.2 hγ₁⟩
    have ha : ∀ γ ∈ Ioc g 2, γ ∈ Ioc γ₀ 2 := fun γ h => ⟨(le_max_left _ _).trans_lt h.1, h.2⟩
    have hb : ∀ γ ∈ Ioc g 2, γ ∈ Ioc γ₁ 2 := fun γ h => ⟨(le_max_right _ _).trans_lt h.1, h.2⟩
    have one : ∀ {X : StripNoise → ℝ≥0∞} {r : ℝ} {D : ℝ≥0∞}, s ≤ r → ∫⁻ ω, X ω ^ r ∂stripNoiseLaw ≤ D →
        ∫⁻ ω, X ω ^ s ∂stripNoiseLaw ≤ 1 + D := fun {X r D} hr h => by
      refine (lintegral_mono fun ω => rpow_one_add hs.le hr (X ω)).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      gcongr
    refine ⟨s, g, hs, hg, (1 + C) + (1 + C'), ?_, fun γ hγ => ?_, fun ε δ hε hδ => ?_⟩
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCt⟩, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCt'⟩⟩
    · have m1 : Measurable fun ω => S04.shapeArea γ ω ^ s := (measurable_areaM γ MeasurableSet.univ).pow_const s
      rw [lintegral_add_left m1]
      refine add_le_add (one (min_le_left _ _) (a1 γ (ha γ hγ))) ?_
      simp only [perimeter_eq]
      exact one (min_le_right _ _) (b1 γ (hb γ hγ))
    · obtain ⟨K, hK⟩ := a2 (ε / 2) (δ / 2) (half_pos hε) (half_pos hδ)
      obtain ⟨L, hL⟩ := b2 (ε / 2) (δ / 2) (half_pos hε) (half_pos hδ)
      refine ⟨max (K : ℝ) (L : ℝ) + 1, by positivity, fun γ hγ => ?_⟩
      have hsl : MeasurableSet (slab (-(max (K : ℝ) (L : ℝ) + 1)) (max (K : ℝ) (L : ℝ) + 1)) := measurableSet_slab _ _
      refine split_prob hε hδ (Y := fun ω => areaM γ ω (slab (-(K : ℝ)) K)ᶜ) (Z := fun ω => lenI γ ω (far ℝ L))
        (fun ω => add_le_add (measure_mono (compl_subset_compl.2 fun z hz => ?_)) ?_) (hK γ (ha γ hγ)) (hL γ (hb γ hγ))
      · have := le_max_left (K : ℝ) L
        exact ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2⟩
      · rw [len_map, Measure.map_apply P90.measurable_stripBoundary hsl.compl, boundary_slab]
        refine measure_mono fun x hx => ?_
        have h1 : max (K : ℝ) (L : ℝ) + 1 < |Real.log ‖x‖| := hx
        have := le_max_right (K : ℝ) L
        show (L : ℝ) < |Real.log ‖x‖|
        linarith

end CriticalFK.P98
