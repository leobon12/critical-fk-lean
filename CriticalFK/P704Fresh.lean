import CriticalFK.P704Bare
import CriticalFK.P704Removal
import CriticalFK.P704Transfer
import CriticalFK.P49ThreeMarks

/-! P704. Labels and profiles under a change of chart, the surface with a FRESH triple of area marks (`IsFresh`), and the
passage of neutrality from the single stages to the limit (`neutral_limit`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

abbrev Marks := Fin 3 → ST1.Sphere

/-- The label of the same sphere after the marks m are put at 0, 1, ∞. -/
def gaugeLabel (p : Label × Marks) : Label := ((gaugeTarget .marks (p.1.1.1,p.2),p.1.1.2),p.1.2)

theorem gaugeLabel_measurable : Measurable gaugeLabel :=
  (((P589.gaugeTarget_measurable .marks).comp (by fun_prop : Measurable fun p : Label × Marks =>
    ((p.1.1.1,p.2) : S09.SphereSample))).prodMk (by fun_prop)).prodMk (by fun_prop)

theorem label_marks {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) :
    label .marks x ω = gaugeLabel (label .sphere x ω,(x.sphere ω).1.2) := by
  simp [label, coreData, gaugeLabel, gaugeTarget]

def marksKernel : Kernel Label Marks where
  toFun := labelMarks
  measurable' := by
    have h := (Measure.measurable_map _ (measurable_snd (α := ST2.State) (β := Marks))).comp P49.threeMarkKernel_measurable
    have h' : Measurable fun s : ST2.State => ST2.threeAreaMarks (s.2 : Measure ST2.Sphere) := by
      convert h using 1
      funext s
      change _ = Measure.map Prod.snd (Measure.map (fun p => (s, p)) _)
      rw [Measure.map_map measurable_snd measurable_prodMk_left]
      exact Measure.map_id.symm
    exact h'.comp (by fun_prop : Measurable fun v : Label => v.1.1.1)

instance marksKernel_markov : IsMarkovKernel marksKernel :=
  ⟨fun v => P49.threeAreaMarks_probability (v.1.1.1.2 : Measure ST2.Sphere)⟩

/-- The profiles after the marks m are put at 0, 1, ∞, and the way back. -/
def chartMove (p : Marks × SurfaceProfiles) : SurfaceProfiles :=
  gaugeRead (P589.homeoCode (S16.prescribedNormalization p.1),p.2)
def chartBack (p : Marks × SurfaceProfiles) : SurfaceProfiles :=
  gaugeRead (P589.homeoCode (S16.prescribedNormalization p.1).symm,p.2)

theorem normal_code : Measurable fun m : Marks => P589.homeoCode (S16.prescribedNormalization m) :=
  Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.mpr fun z => by
    simpa [S16.prescribedNormalization, Function.comp_def] using
      P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk (measurable_const (a := z))))

theorem normal_code_symm : Measurable fun m : Marks => P589.homeoCode (S16.prescribedNormalization m).symm := by
  have := P589.measurable_inverse (fun m : Marks => S16.prescribedNormalization m) (measurable_subtype_coe.comp normal_code)
  exact this.subtype_mk

theorem chartMove_measurable : Measurable chartMove :=
  gaugeRead_measurable.comp ((normal_code.comp measurable_fst).prodMk measurable_snd)
theorem chartBack_measurable : Measurable chartBack :=
  gaugeRead_measurable.comp ((normal_code_symm.comp measurable_fst).prodMk measurable_snd)

theorem profiles_move {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    surfaceProfiles .marks x T ω = chartMove ((x.sphere ω).1.2,surfaceProfiles .sphere x T ω) :=
  profiles_gauge _ _ _ _ (fun j z => by simp [surfaceMap, stageMap, gaugeMap]) T

theorem profiles_back {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    surfaceProfiles .sphere x T ω = chartBack ((x.sphere ω).1.2,surfaceProfiles .marks x T ω) :=
  profiles_gauge _ _ _ _ (fun j z => by simp [surfaceMap, stageMap, gaugeMap]) T

/-- The label of an embedded input with the colour number r. -/
def inputLabel (g : ReadChart) (v : SurfaceInput × ℝ) : Label := ((gaugeTarget g v.1.2.1.1.1,v.1.2.1.2),v.2)

theorem inputLabel_measurable (g : ReadChart) : Measurable (inputLabel g) :=
  (((P589.gaugeTarget_measurable g).comp (by fun_prop : Measurable fun v : SurfaceInput × ℝ => v.1.2.1.1.1)).prodMk
    (by fun_prop)).prodMk (by fun_prop)

/-- y is the surface x with a FRESH triple of area marks; the embedded input X of x stands next to it. The new marks are
drawn from the area alone, after X and after the maps. So, at every single stage, X is drawn from the tree without looking at
the map with the NEW marks; for the old marks this is false (the cell in which a mark lies is seen on both sides). -/
structure IsFresh {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (T : CostUnits)
    (y : RawSurfaceData Ω') (X : Ω' → SurfaceInput) : Prop where
  surface : ∃ κ, IsSurface κ y ∧ κ.Shared y
  values : ∀ j, Measurable (surfaceValues .marks y T j)
  profiles : Measurable (surfaceProfiles .sphere y T)
  /-- The values in the chart of the NEW marks need not converge; `profiles_read` does without. -/
  limits : ∀ᵐ ω ∂y.primary.law, ∃ v : StageValues, Tendsto (fun j => surfaceValues .sphere y T j ω) atTop (𝓝 v)
  input : Measurable X
  /-- same law of input, colour number and profiles in the chart without marks -/
  same : y.primary.law.map (fun ω => ((X ω,mainLimit y ω),surfaceProfiles .sphere y T ω)) =
    x.primary.law.map (fun ω => ((surfaceInput x ω,mainLimit x ω),surfaceProfiles .sphere x T ω))
  core : ∀ᵐ ω ∂y.primary.law, (y.primary.limit ω).tree = (X ω).1 ∧ (y.sphere ω).1.1 = (X ω).2.1.1.1.1 ∧
    y.height ω = (X ω).2.1.2
  /-- the marks are drawn from the area alone -/
  marks : y.primary.law.map (fun ω => (((X ω,mainLimit y ω),surfaceProfiles .sphere y T ω),(y.sphere ω).1.2)) =
    (y.primary.law.map fun ω => ((X ω,mainLimit y ω),surfaceProfiles .sphere y T ω)) ⊗ₘ
      marksKernel.comap (fun v => inputLabel .sphere v.1) ((inputLabel_measurable .sphere).comp measurable_fst)
  neutral : ∃ q : Kernel S12.PrimaryInput EmbeddedPart, IsMarkovKernel q ∧ ∀ j,
    y.primary.law.map (fun ω => (((y.primary.limit ω).tree,bare y j ω),(X ω).2)) =
      (y.primary.law.map fun ω => ((y.primary.limit ω).tree,bare y j ω)) ⊗ₘ q.comap Prod.fst measurable_fst

/-- What is drawn from T without looking at each bare map, is drawn from T without looking at a readable variable. -/
theorem neutral_limit {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law]
    (hb : ∀ j, Measurable (bare x j)) {E F R : Type} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace R]
    {T : Ω → E} {e : Ω → F} {V : Ω → R} (hT : Measurable T) (he : Measurable e) (hV : Measurable V)
    (hVr : Measurable[readSpace x] V) (q : Kernel E F) [IsMarkovKernel q]
    (h : ∀ j, x.primary.law.map (fun ω => ((T ω,bare x j ω),e ω)) =
      (x.primary.law.map fun ω => (T ω,bare x j ω)) ⊗ₘ q.comap Prod.fst measurable_fst) :
    x.primary.law.map (fun ω => ((T ω,V ω),e ω)) =
      (x.primary.law.map fun ω => (T ω,V ω)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  let μ := x.primary.law
  refine Measure.ext_prod₃_iff'.2 fun {A C D} hA hC hD => ?_
  have hTV : Measurable fun ω => (T ω,V ω) := hT.prodMk hV
  let S := T ⁻¹' A
  let d := e ⁻¹' D
  have hS : MeasurableSet S := hT hA
  have hq : Measurable fun ω => q (T ω) D := (q.measurable_coe hD).comp hT
  -- the rectangle formula for every measurable set c of the sample in place of {V ∈ C}
  have rect {R' : Type} [MeasurableSpace R'] {W : Ω → R'} (hW : Measurable W) {C' : Set R'} (hC' : MeasurableSet C') :
      ((μ.map fun ω => (T ω,W ω)) ⊗ₘ q.comap Prod.fst measurable_fst) ((A ×ˢ C') ×ˢ D) =
        ∫⁻ ω in S ∩ W ⁻¹' C', q (T ω) D ∂μ := by
    rw [Measure.compProd_apply_prod (hA.prod hC') hD]
    exact setLIntegral_map (hA.prod hC') ((q.measurable_coe hD).comp measurable_fst) (hT.prodMk hW)
  rw [rect hV hC, Measure.map_apply (hTV.prodMk he) ((hA.prod hC).prod hD)]
  change μ (S ∩ V ⁻¹' C ∩ d) = _
  have stage (j : ℕ) {B : Set Bare} (hB : MeasurableSet B) :
      μ (S ∩ bare x j ⁻¹' B ∩ d) = ∫⁻ ω in S ∩ bare x j ⁻¹' B, q (T ω) D ∂μ := by
    have := congrArg (fun m => m ((A ×ˢ B) ×ˢ D)) (h j)
    rw [rect (hb j) hB, Measure.map_apply ((hT.prodMk (hb j)).prodMk he) ((hA.prod hB).prod hD)] at this
    exact this
  -- both sides change little when the set changes little
  have left {c c' : Set Ω} : μ (S ∩ c ∩ d) ≤ μ (S ∩ c' ∩ d) + μ (symmDiff c c') := by
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h : ω ∈ c'
    · exact Or.inl ⟨⟨hω.1.1, h⟩, hω.2⟩
    · exact Or.inr (Or.inl ⟨hω.1.2, h⟩)
  have right {c c' : Set Ω} : ∫⁻ ω in S ∩ c, q (T ω) D ∂μ ≤ ∫⁻ ω in S ∩ c', q (T ω) D ∂μ + μ (symmDiff c c') := by
    have hs : S ∩ c ⊆ (S ∩ c') ∪ symmDiff c c' := fun ω hω => by
      by_cases h : ω ∈ c'
      · exact Or.inl ⟨hω.1, h⟩
      · exact Or.inr (Or.inl ⟨hω.2, h⟩)
    refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_))
    calc ∫⁻ ω in symmDiff c c', q (T ω) D ∂μ ≤ ∫⁻ _ in symmDiff c c', 1 ∂μ := lintegral_mono fun ω => prob_le_one
      _ = _ := by simp
  have hr := (hVr hC).2
  have both : ∀ ε : ℝ≥0, 0 < ε → μ (S ∩ V ⁻¹' C ∩ d) ≤ ∫⁻ ω in S ∩ V ⁻¹' C, q (T ω) D ∂μ + ε ∧
      ∫⁻ ω in S ∩ V ⁻¹' C, q (T ω) D ∂μ ≤ μ (S ∩ V ⁻¹' C ∩ d) + ε := by
    intro ε hε
    obtain ⟨j, B, hB, hj⟩ := (hr (ε / 2 : ℝ) (by positivity)).exists
    have hj' : μ (symmDiff (V ⁻¹' C) (bare x j ⁻¹' B)) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
      convert hj using 1
      rw [ENNReal.ofReal, show ((ε : ℝ) / 2).toNNReal = ε / 2 from
        NNReal.eq (by rw [Real.coe_toNNReal _ (by positivity)]; push_cast; ring)]
    have hj2 : μ (symmDiff (bare x j ⁻¹' B) (V ⁻¹' C)) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by rwa [symmDiff_comm]
    have ha : ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) = ε := by rw [← ENNReal.coe_add, add_halves]
    constructor
    · refine (left (c' := bare x j ⁻¹' B)).trans ?_
      rw [stage j hB]
      refine (add_le_add (right (c' := V ⁻¹' C)) le_rfl).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl ((add_le_add hj2 hj').trans ha.le)
    · refine (right (c' := bare x j ⁻¹' B)).trans ?_
      rw [← stage j hB]
      refine (add_le_add (left (c' := V ⁻¹' C)) le_rfl).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl ((add_le_add hj2 hj').trans ha.le)
  exact le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => (both ε hε).1)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => (both ε hε).2)

end CriticalFK.P704
