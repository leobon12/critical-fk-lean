import CriticalFK.P548Transfer

/-! P1384: an almost sure statement on the profiles in a compact set, in the chart of the three marks, passes between two
surfaces with exactly n edges on the same scales (L7.26 with equal fields). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1384
open I01 P548

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem profile_law (hi : FieldInputMeasurable) {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y)
    {T : CostUnits} (hl : HasSurfaceLimits y T) (K : Set ℂ) (U : Window) {B : Set LocalProfiles} (hB : MeasurableSet B) :
    (fieldInputLaw .marks y ⊗ₘ (profileExperiment .marks y T K U).fullKernel 0) (Prod.snd ⁻¹' B) = 0 ↔
      ∀ᵐ ω ∂y.primary.law, restrictProfiles K (surfaceProfiles .marks y T ω) 0 ∉ B := by
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  have hZ0 : Measurable fun ω => restrictProfiles K (surfaceProfiles .marks y T ω) 0 :=
    (measurable_pi_apply 0).comp ((P704.restrictProfiles_measurable K).comp (profiles_measurable hl))
  have hZ : AEMeasurable (fun s : Ω × S10.WallSample =>
      (fieldInput y s, restrictProfiles K (surfaceProfiles .marks y T s.1) 0)) (surfaceLaw .marks y) :=
    hX.prodMk (hZ0.comp measurable_fst).aemeasurable
  rw [← joint_eq hi hy hl K U, Measure.map_apply_of_aemeasurable hZ (measurable_snd hB),
    ← (hi κ Ω y hy .marks (by decide)).2.1]
  refine Iff.trans ?_ (ae_map_iff (p := fun ω => restrictProfiles K (surfaceProfiles .marks y T ω) 0 ∉ B)
    measurable_fst.aemeasurable (hZ0 hB.compl)).symm
  rw [ae_iff]
  refine iff_of_eq (congrArg (fun s => surfaceLaw .marks y s = 0) ?_)
  ext s; simp

/-- **L7.26 with equal fields.** -/
theorem pass (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hBC : P705.BothColours)
    (h26 : L7_26_actual) {n n' : ℕ → ℕ} {y : RawSurfaceData Ω}
    (hy : IsSurface (.unit n) y) {y' : RawSurfaceData Ω'} (hy' : IsSurface (.unit n') y') {T : CostUnits}
    (hT : T.Positive) (hl : HasSurfaceLimits y T) (hl' : HasSurfaceLimits y' T)
    (hs : y'.primary.scale = y.primary.scale) (hpos : ∀ j, 0 < y.primary.scale j) {K : Set ℂ} (hK : IsCompact K)
    {B : Set LocalProfiles} (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂y.primary.law, restrictProfiles K (surfaceProfiles .marks y T ω) 0 ∉ B) :
    ∀ᵐ ω ∂y'.primary.law, restrictProfiles K (surfaceProfiles .marks y' T ω) 0 ∉ B := by
  have hi := P545.fieldInputs hS hU
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  obtain ⟨hp', hX'⟩ := fieldInput_aem hi hy'
  have h1 : IsProbabilityMeasure (fieldInputLaw .marks y) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have h1' : IsProbabilityMeasure (fieldInputLaw .marks y') := (Measure.isProbabilityMeasure_map_iff hX').2 inferInstance
  have h2 : IsProbabilityMeasure (P701.fieldsLaw y') :=
    (Measure.isProbabilityMeasure_map_iff inputFields_meas.aemeasurable).2 inferInstance
  have hac : P701.fieldsLaw y' ≪ P701.fieldsLaw y := by
    have a := (P701.fieldsLaw_class hS hU hi hBC hy).2
    have b := (P701.fieldsLaw_class hS hU hi hBC hy').1
    rw [P701.realLaw_unit] at a b
    exact b.trans a
  have hm : Measurable fun F : P701.Fields => (F,F) := measurable_id.prodMk measurable_id
  set P := (P701.fieldsLaw y').map fun F => (F,F) with hP
  have e1 : P.map Prod.fst = P701.fieldsLaw y' := by
    rw [hP, Measure.map_map measurable_fst hm]; exact Measure.map_id
  have e2 : P.map Prod.snd = P701.fieldsLaw y' := by
    rw [hP, Measure.map_map measurable_snd hm]; exact Measure.map_id
  have hG : MeasurableSet {p : P701.Fields × P701.Fields | p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ fun _ => 0} :=
    (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).inter
      (measurableSet_eq_fun measurable_snd.fst ((Lib.N25_2.measurable_add_fld _).comp measurable_fst.fst))
  have hPG : ∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ fun _ => 0 :=
    (ae_map_iff hm.aemeasurable hG).2 (ae_of_all _ fun F => ⟨rfl, by
      change F.1 = F.1 + _; rw [regular_const_zero, add_zero]⟩)
  have hlim : Tendsto (fun j => y'.primary.scale j / y.primary.scale j) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun j => ?_
    rw [hs, div_self (hpos j).ne']
  obtain ⟨Q, -, q2, -, -, q5, q4⟩ := h26 (.unit n) (.unit n') Ω Ω' y y' T 1 hy hy' hT hl hl' one_pos hlim K ⊤ hK
    (fun _ _ => trivial) P ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance)
    (by rw [e1]; exact hac) (by rw [e2]; exact Measure.AbsolutelyContinuous.rfl)
    (hPG.mono fun p hp => ⟨hp.1, fun _ => 0, by
      have := weylChange_const ⊤ (0 : ℝ); simpa using this, hp.2⟩)
  have h3 := coupling_ac (k := (profileExperiment .marks y T K ⊤).fullKernel 0)
    (k' := (profileExperiment .marks y' T K ⊤).fullKernel 0) (g := fun _ => ()) measurable_const
    (g' := fun _ => ()) measurable_const q2 (q5 (by rw [e2]; exact Measure.AbsolutelyContinuous.rfl))
    (q4.mono fun q a => ⟨rfl, a 0⟩)
  refine (profile_law hi hy' hl' K ⊤ hB).1 ?_
  have h4 := (profile_law hi hy hl K ⊤ hB).2 h
  have hN : MeasurableSet (Prod.snd ⁻¹' B : Set (Unit × LocalProfiles)) := measurable_snd hB
  have h5 := h3 (s := Prod.snd ⁻¹' B) (by
    rw [Measure.map_apply (measurable_const.prodMap measurable_id) hN]; exact h4)
  rwa [Measure.map_apply (measurable_const.prodMap measurable_id) hN] at h5

end CriticalFK.P1384
