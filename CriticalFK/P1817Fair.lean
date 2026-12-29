import CriticalFK.P1817Law
import CriticalFK.P1816Chance
import CriticalFK.P1437
import CriticalFK.P539Density

/-! P1817: the fair colour of the first mark by the duality of the maps, for every free surface whose charts converge along a
subsequence (`fair_of_charts`), and the repaired text `P1816.FairColour`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1817
open I01 P705 P701 P1758
open ST3 (Loop LoopCollection)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Along some subsequence the uniformized maps converge to the sphere in the chart of its marks (the conclusion of Proposition 8.5). -/
def ChartsSettle (x : RawSurfaceData Ω) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law, TendstoUniformly (fun j z => primaryCoordinate x.primary ω (φ j) z)
    (S16.prescribedNormalization (x.sphere ω).1.2) atTop

theorem seen_of {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω : Ω} (h1 : x.SpatialComparison ω)
    (hu : TendstoUniformly (fun j z => primaryCoordinate x.primary ω (φ j) z) (S16.prescribedNormalization (x.sphere ω).1.2) atTop) :
    Seen (fun j => x.primary.finite (φ j) ω) (x.sphere ω) (fun j => x.primary.placement ω (φ j)) := by
  have hT := hφ.tendsto_atTop
  obtain ⟨h2, h3, h4, ⟨ζ, k1, k2⟩, h6, ⟨η, h7, h8⟩, -, -⟩ := h1
  exact {
    pos := fun j => h2 (φ j)
    mesh := fun ε hε => hT.eventually (h3 ε hε)
    area := ⟨fun j => h4.1 (φ j), h4.2.1, fun f h5 h6 => (h4.2.2 f h5 h6).comp hT⟩
    loops := ⟨fun j => ζ (φ j), fun j => k1 (φ j), fun ε hε => hT.eventually (k2 ε hε)⟩
    marks := fun k => (h6 k).comp hT
    unif := by
      simp only [P703.primary_spec] at hu
      exact hu
    central := ⟨fun j => η (φ j), fun j => h7 (φ j), h8.comp hT⟩ }

theorem reading_measurable (hx : IsSurface .free x) : Measurable fun ω => limitReading (x.sphere ω) (x.height ω) := by
  have h1 : Measurable x.sphere := hx.1.2.1
  have h2 := ((P589.gaugeTarget_measurable .marks).comp measurable_fst).comp h1
  exact ((continuous_snd.measurable.comp h2.fst).prodMk h2.snd).prodMk (((P704.gaugeLoop_measurable .marks).comp h1).prodMk hx.1.2.2.1)

/-- One inequality between the limits, on two events. -/
theorem one_way {μ : Measure Ω} [IsProbabilityMeasure μ] {z : ℕ → Ω → PalmSample} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hz : ∀ j, Measurable (z j)) (hl : ∀ j, μ.map (z j) = pairLaw (s j)) {r : Ω → Reading}
    (hr : ∀ᵐ ω ∂μ, Tendsto (fun j => finRead (s j) (z j ω)) atTop (𝓝 (r ω)))
    (hd : ∀ᵐ ω ∂μ, Tendsto (fun j => finRead (s j) (dual (z j ω))) atTop (𝓝 (r ω)))
    (hq : ∀ᵐ ω ∂μ, Tendsto (fun j => ratio (s j) (z j ω)) atTop (𝓝 1))
    {E : Set PalmSample} (hE : MeasurableSet E) {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h1 : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, (dual (z j ω) ∈ E ↔ ω ∈ A₁)) (h2 : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, (z j ω ∈ E ↔ ω ∈ A₂))
    (t : Reading →ᵇ ℝ≥0) : ∫⁻ ω in A₁, t (r ω) ∂μ ≤ ∫⁻ ω in A₂, t (r ω) ∂μ := by
  obtain ⟨C, hC⟩ := P539.bcf_bound t
  have ht : Measurable fun v => (t v : ℝ≥0∞) := t.continuous.measurable.coe_nnreal_ennreal
  have hct : Continuous fun v => (t v : ℝ≥0∞) := ENNReal.continuous_coe.comp t.continuous
  let G : ℕ → PalmSample → ℝ≥0∞ := fun j => E.indicator fun w => t (finRead (s j) w)
  have hG (j) : Measurable (G j) := (ht.comp (finRead_measurable _)).indicator hE
  have hGC (j w) : G j w ≤ C := (indicator_le_self _ _ _).trans (ENNReal.coe_le_coe.2 (hC _))
  have R : Tendsto (fun j => ∫⁻ w, G j w ∂pairLaw (s j) + C * pairLaw (s j) {w | Skew (palmBlue w) (palmRed w)}) atTop
      (𝓝 (∫⁻ ω in A₂, t (r ω) ∂μ + C * 0)) := by
    refine Tendsto.add ?_ (ENNReal.Tendsto.const_mul (skew_null.comp hs) (.inr ENNReal.coe_ne_top))
    refine (P539.test_limit (K := C) hz hE (fun j => finRead_measurable (s j)) hA₂ h2 (hr.mono fun ω h _ => h) ht ENNReal.coe_ne_top
      (fun v => ENNReal.coe_le_coe.2 (hC v)) (.of_forall fun ω _ => hct.continuousAt)).congr fun j => ?_
    rw [hl, ← lintegral_indicator hE]
  have L : Tendsto (fun j => ∫⁻ w, ratio (s j) w * G j (dual w) ∂pairLaw (s j)) atTop (𝓝 (∫⁻ ω in A₁, t (r ω) ∂μ)) := by
    have m (j) : Measurable fun w => ratio (s j) w * G j (dual w) := (ratio_measurable _).mul ((hG j).comp dual_measurable)
    have e (j) : ∫⁻ w, ratio (s j) w * G j (dual w) ∂pairLaw (s j) = ∫⁻ ω, ratio (s j) (z j ω) * G j (dual (z j ω)) ∂μ := by
      rw [← hl j, lintegral_map (m j) (hz j)]
    simp_rw [e, ← lintegral_indicator hA₁]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞)) (fun j => (m j).comp (hz j)) (fun j => .of_forall fun ω => ?_) ?_ ?_
    · exact (mul_le_mul' (min_le_left _ _) (hGC j _)).trans (one_mul _).le
    · simp
    · filter_upwards [hd, hq, h1] with ω k1 k2 k3
      have k4 : Tendsto (fun j => G j (dual (z j ω))) atTop (𝓝 (A₁.indicator (fun ω => (t (r ω) : ℝ≥0∞)) ω)) := by
        by_cases h : ω ∈ A₁
        · rw [indicator_of_mem h]
          refine ((hct.tendsto _).comp k1).congr' ?_
          filter_upwards [k3] with j hj
          exact (indicator_of_mem (hj.2 h) fun w => (t (finRead (s j) w) : ℝ≥0∞)).symm
        · rw [indicator_of_notMem h]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [k3] with j hj
          exact (indicator_of_notMem (fun hc => h (hj.1 hc)) fun w => (t (finRead (s j) w) : ℝ≥0∞)).symm
      have k5 := ENNReal.Tendsto.mul k2 (.inl one_ne_zero) k4 (.inr ENNReal.one_ne_top)
      rwa [one_mul] at k5
  have := le_of_tendsto_of_tendsto' L R fun j => pair_le (hG j) (hGC j)
  rwa [mul_zero, add_zero] at this

/-- From the reading back to the place and the central loop. -/
def back (ρ : ST2.SphereProbability → ST2.State) (v : Reading) : Place × Loop := (((ρ v.1.1,v.1.2),v.2.2),v.2.1)

/-- **The fair colour by duality**, for every free surface whose charts converge along a subsequence. -/
theorem fair_of_charts (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface .free x) (hc : ChartsSettle x)
    {B : Set (Place × Loop)} (hB : MeasurableSet B) :
    x.primary.law {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = 2⁻¹ * x.primary.law {ω | centred x ω ∈ B} := by
  obtain ⟨φ, hφ, hu⟩ := hc
  obtain ⟨hp, hsm, -, -, hfin⟩ := free_law hx
  set μ := x.primary.law
  let r : Ω → Reading := fun ω => limitReading (x.sphere ω) (x.height ω)
  have hrm : Measurable r := reading_measurable hx
  have hA : MeasurableSet {ω | markBlue (x.sphere ω)} := hsm P589.Colours.markBlue_measurable
  set A := {ω | markBlue (x.sphere ω)}
  have hs : Tendsto (fun j => x.primary.scale (φ j)) atTop atTop := hx.1.1.1.1.comp hφ.tendsto_atTop
  have hall : ∀ᵐ ω ∂μ, Seen (fun j => x.primary.finite (φ j) ω) (x.sphere ω) (fun j => x.primary.placement ω (φ j)) := by
    filter_upwards [hx.1.2.2.2.2.2, hu] with ω h1 h2
    exact seen_of hφ h1 h2
  have hh : ∀ᵐ ω ∂μ, Tendsto (fun j => pairAreaUnit (x.primary.scale (φ j)) * (2 * ((x.primary.finite (φ j) ω).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * x.height ω))) := by
    filter_upwards [hx.1.2.2.2.2.2] with ω h1
    exact h1.2.2.2.2.2.2.2.comp hφ.tendsto_atTop
  have hr : ∀ᵐ ω ∂μ, Tendsto (fun j => finRead (x.primary.scale (φ j)) (x.primary.finite (φ j) ω)) atTop (𝓝 (r ω)) := by
    filter_upwards [hall, hh] with ω h1 h2
    exact finRead_limit (z := fun j => x.primary.finite (φ j) ω) h1.normal h1.near h2
  have hd : ∀ᵐ ω ∂μ, Tendsto (fun j => finRead (x.primary.scale (φ j)) (dual (x.primary.finite (φ j) ω))) atTop (𝓝 (r ω)) := by
    filter_upwards [hall, hh] with ω h1 h2
    exact finRead_limit (z := fun j => dual (x.primary.finite (φ j) ω)) h1.dual.normal h1.dual.near h2
  have hq : ∀ᵐ ω ∂μ, Tendsto (fun j => ratio (x.primary.scale (φ j)) (x.primary.finite (φ j) ω)) atTop (𝓝 1) :=
    (ratio_ae hx).mono fun ω h => h.comp hφ.tendsto_atTop
  have hg : ∀ᵐ ω ∂μ, GoodMarked (x.sphere ω) ∧ (x.sphere ω).2.2 = false :=
    free_ae hx (p := fun S => GoodMarked S ∧ S.2.2 = false) ((good_marked hC h9).mono fun S h1 h2 => ⟨h1, h2⟩)
  have hb : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, (FirstBlue (x.primary.finite (φ j) ω) ↔ ω ∈ A) := by
    filter_upwards [hx.1.2.2.2.2.2, hg] with ω h1 h2
    exact hφ.tendsto_atTop.eventually (blue_bit (z := fun j => x.primary.finite j ω) h1.2.2.2.2.2.2.1 h2.1 h2.2)
  have hf : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, (FirstBlue (dual (x.primary.finite (φ j) ω)) ↔ ω ∉ A) := by
    filter_upwards [hall, hg, hb] with ω h1 h2 h3
    filter_upwards [colour_flips h1 h2.1, h3] with j k1 k2
    exact k1.trans (not_congr k2)
  have hE := firstBlue_measurableSet
  have way {E : Set PalmSample} (hE : MeasurableSet E) {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :=
    one_way hs (fun j => (hfin (φ j)).1) (fun j => (hfin (φ j)).2) hr hd hq hE hA₁ hA₂
  have e1 : (μ.restrict A).map r = (μ.restrict Aᶜ).map r := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun t => ?_
    have ht : Measurable fun v => (t v : ℝ≥0∞) := t.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map ht hrm, lintegral_map ht hrm]
    refine le_antisymm (way hE.compl hA hA.compl ?_ ?_ t) (way hE hA.compl hA ?_ ?_ t)
    · exact hf.mono fun ω h => h.mono fun j hj => (not_congr hj).trans not_not
    · exact hb.mono fun ω h => h.mono fun j hj => not_congr hj
    · exact hf
    · exact hb
  obtain ⟨ρ, hρ, hρs⟩ := StateFromArea_of P1437.sphere_area_input hC
  have hbm : Measurable (back ρ) := (((hρ.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have hback : ∀ᵐ ω ∂μ, back ρ (r ω) = centred x ω := by
    refine (free_ae hx (p := fun S => ρ (gaugeTarget .marks S.1).1.2 = (gaugeTarget .marks S.1).1)
      ((P192.marked_of_sample hρs).mono fun S h _ => h)).mono fun ω h => ?_
    change (((ρ (gaugeTarget .marks (x.sphere ω).1).1.2,_),_),_) = _
    rw [h]; rfl
  have hD : MeasurableSet (r ⁻¹' (back ρ ⁻¹' B)) := hrm (hbm hB)
  have e2 : μ (r ⁻¹' (back ρ ⁻¹' B) ∩ A) = μ (r ⁻¹' (back ρ ⁻¹' B) ∩ Aᶜ) := by
    have h := congrArg (fun ν : Measure Reading => ν (back ρ ⁻¹' B)) e1
    simpa only [Measure.map_apply hrm (hbm hB), Measure.restrict_apply hD] using h
  have e3 : μ {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = μ (r ⁻¹' (back ρ ⁻¹' B) ∩ A) :=
    measure_congr (hback.mono fun ω h => propext (by
      change (centred x ω ∈ B ∧ _) ↔ (back ρ (r ω) ∈ B ∧ _); rw [h]; rfl))
  have e4 : μ {ω | centred x ω ∈ B} = μ (r ⁻¹' (back ρ ⁻¹' B)) :=
    measure_congr (hback.mono fun ω h => propext (by
      change centred x ω ∈ B ↔ back ρ (r ω) ∈ B; rw [h]))
  rw [e3, e4, ← measure_inter_add_sdiff (μ := μ) (r ⁻¹' (back ρ ⁻¹' B)) hA, sdiff_eq_compl_inter, inter_comm Aᶜ, ← e2, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The repaired text of `P1758.Gap2`** (`P1816.FairColour`). -/
theorem FairColour_of (h9 : S08.P5_9) : P1816.FairColour :=
  P1816.FairColour_of ((P1758.exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)).imp fun _ h => h.1)

end CriticalFK.P1817
#print axioms CriticalFK.P1817.fair_of_charts
#print axioms CriticalFK.P1817.FairColour_of
