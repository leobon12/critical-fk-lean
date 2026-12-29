import CriticalFK.P701Kernel
import CriticalFK.P701Zoom
import CriticalFK.P701Measure

/-! P701: Lemma 7.26 (repaired) from the pieces of the plan. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

theorem input_congr (hi : FieldInputMeasurable) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
    {x' : RawSurfaceData Ω'} (hx : IsSurface κ x) (hx' : IsSurface κ' x') {T T' : CostUnits}
    (hl : HasSurfaceLimits x T) (hl' : HasSurfaceLimits x' T')
    (e : x'.primary.law.map (inputProfiles x' T') = x.primary.law.map (inputProfiles x T)) :
    fieldInputLaw .marks x' = fieldInputLaw .marks x := by
  have := P704.kernel_markov hi hx (g := .marks) (by decide)
  have h := congrArg (Measure.map Prod.fst) (joint_congr hx hx' hl hl' e (measurable_const : Measurable fun _ => ()))
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hi _ _ x' hx' .marks (by decide)).2.2.1.prodMk aemeasurable_const),
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hi _ _ x hx .marks (by decide)).2.2.1.prodMk aemeasurable_const)] at h
  exact h

theorem experiment_congr (hi : FieldInputMeasurable) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
    {x' : RawSurfaceData Ω'} (hx : IsSurface κ x) (hx' : IsSurface κ' x') {T T' : CostUnits}
    (hl : HasSurfaceLimits x T) (hl' : HasSurfaceLimits x' T')
    (e : x'.primary.law.map (inputProfiles x' T') = x.primary.law.map (inputProfiles x T)) (K : Set ℂ) (U : Window) :
    profileExperiment .marks x' T' K U = profileExperiment .marks x T K U := by
  have := P704.kernel_markov hi hx (g := .marks) (by decide)
  have h := joint_congr hx hx' hl hl' e (P704.restrictProfiles_measurable K)
  unfold profileExperiment
  rw [h]

section Lift
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {P : Measure (Fields × Fields)} {Λ : Measure (Pt Ω × Pt Ω')}

theorem left_quasi (h : IsLift x y P Λ) :
    Measure.QuasiMeasurePreserving (fun q : Pt Ω × Pt Ω' => q.1.1) Λ (surfaceLaw .marks x) := by
  refine ⟨measurable_fst.fst, ?_⟩
  have := (h.left.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
  rwa [Measure.map_map measurable_fst measurable_fst] at this

theorem right_quasi (h : IsLift x y P Λ) :
    Measure.QuasiMeasurePreserving (fun q : Pt Ω × Pt Ω' => q.2.1) Λ (surfaceLaw .marks y) := by
  refine ⟨measurable_snd.fst, ?_⟩
  have := (h.right.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
  rwa [Measure.map_map measurable_fst measurable_snd] at this

/-- The coupling of the full inputs under a lift. -/
def inputs (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (Λ : Measure (Pt Ω × Pt Ω')) :
    Measure (FieldInput × FieldInput) := Λ.map fun q => (ptInput x q.1,ptInput y q.2)

theorem inputs_facts (hi : FieldInputMeasurable) (hx : IsSurface κ x) (hy : IsSurface κ' y) (h : IsLift x y P Λ) :
    AEMeasurable (fun q : Pt Ω × Pt Ω' => (ptInput x q.1,ptInput y q.2)) Λ ∧
    (inputs x y Λ).map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
    (inputs x y Λ).map Prod.fst = Λ.map (fun q => ptInput x q.1) ∧
    (inputs x y Λ).map Prod.snd = Λ.map (fun q => ptInput y q.2) ∧
    (inputs x y Λ).map Prod.fst ≪ fieldInputLaw .marks x ∧ (inputs x y Λ).map Prod.snd ≪ fieldInputLaw .marks y := by
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  have hY := (hi κ' Ω' y hy .marks (by decide)).2.2.1
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have a1 : AEMeasurable (fun q : Pt Ω × Pt Ω' => ptInput x q.1) Λ := hX.comp_quasiMeasurePreserving (left_quasi h)
  have a2 : AEMeasurable (fun q : Pt Ω × Pt Ω' => ptInput y q.2) Λ := hY.comp_quasiMeasurePreserving (right_quasi h)
  have b1 : (inputs x y Λ).map Prod.fst = Λ.map (fun q => ptInput x q.1) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (a1.prodMk a2)
  have b2 : (inputs x y Λ).map Prod.snd = Λ.map (fun q => ptInput y q.2) :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (a1.prodMk a2)
  refine ⟨a1.prodMk a2, ?_, b1, b2, ?_, ?_⟩
  · rw [← h.fields]
    exact AEMeasurable.map_map_of_aemeasurable ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd)).aemeasurable
      (a1.prodMk a2)
  · rw [b1]
    have := map_ac (left_quasi h).absolutelyContinuous hX
    rwa [AEMeasurable.map_map_of_aemeasurable (hX.mono_ac (left_quasi h).absolutelyContinuous)
      measurable_fst.fst.aemeasurable] at this
  · rw [b2]
    have := map_ac (right_quasi h).absolutelyContinuous hY
    rwa [AEMeasurable.map_map_of_aemeasurable (hY.mono_ac (right_quasi h).absolutelyContinuous)
      measurable_snd.fst.aemeasurable] at this

theorem fields_aem (hi : FieldInputMeasurable) (hx : IsSurface κ x) (hy : IsSurface κ' y) (h : IsLift x y P Λ) :
    AEMeasurable (fun q : Pt Ω × Pt Ω' => (ptFields x q.1,ptFields y q.2)) Λ := by
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hG : Measurable fun p : FieldInput × FieldInput => (inputFields .marks p.1,inputFields .marks p.2) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  have h1 := hG.comp_aemeasurable (inputs_facts hi hx hy h).1
  exact h1.congr (ae_of_all _ fun q => rfl)

/-- What holds for almost all pairs of fields holds under the lift. -/
theorem fields_ae (hi : FieldInputMeasurable) (hx : IsSurface κ x) (hy : IsSurface κ' y) (h : IsLift x y P Λ)
    {A : Fields × Fields → Prop} (hA : ∀ᵐ p ∂P, A p) : ∀ᵐ q ∂Λ, A (ptFields x q.1,ptFields y q.2) := by
  rw [← h.fields] at hA
  exact ae_of_ae_map (fields_aem hi hx hy h) hA

end Lift

theorem L7_26_repaired_of (hc : CommonBlocks) (hv : UniversalView) (hs : SharedWeyl) (he : EntriesFromPlaces)
    (h20 : L7_20_readout_actual) (h21 : L7_21_kernels_actual) (hi : FieldInputMeasurable) : L7_26_repaired := by
  intro κ κ' Ω Ω' _ _ x y T t hx hy hT lx ly ht hr K U hK hKU P hP p1 p2 hae
  obtain ⟨Φ, hΦ⟩ := h20
  obtain ⟨r, Ω₁, Ω₂, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
    hc κ κ' Ω Ω' x y T Φ hx hy hT lx ly hΦ
  obtain ⟨V, hV⟩ := hv
  have fx := input_congr hi hx bx.1 lx bx.2.2.1 ex
  have fy := input_congr hi hy by'.1 ly by'.2.2.1 ey
  have dx := experiment_congr hi hx bx.1 lx bx.2.2.1 ex K U
  have dy := experiment_congr hi hy by'.1 ly by'.2.2.1 ey K U
  have gx : fieldsLaw x' = fieldsLaw x := by unfold fieldsLaw; rw [fx]
  have gy : fieldsLaw y' = fieldsLaw y := by unfold fieldsLaw; rw [fy]
  have hr' : Tendsto (fun j => y'.primary.scale j / x'.primary.scale j) atTop (𝓝 t) := by
    rw [sx, sy]; exact hr.comp hmono.tendsto_atTop
  obtain ⟨Λ, hΛ, c1, c2, hch⟩ := hs V hV (κ.restrict r) (κ'.restrict r) Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by' ht hr'
    K U hK hKU P hP (gx ▸ p1) (gy ▸ p2) hae
  obtain ⟨am, a1, a2, a3, a4, a5⟩ := inputs_facts hi bx.1 by'.1 hΛ
  have ix := (P589.surface_core _ x' bx.1).1
  have iy := (P589.surface_core _ y' by'.1).1
  have jx := (hi _ _ x' bx.1 .marks (by decide)).1
  have jy := (hi _ _ y' by'.1 .marks (by decide)).1
  refine ⟨inputs x' y' Λ, a1, fx ▸ a4, fy ▸ a5, fun h => ?_, fun h => ?_, ?_⟩
  · rw [a2, ← fx]; exact c1 (gx ▸ h)
  · rw [a3, ← fy]; exact c2 (gy ▸ h)
  rw [← dx, ← dy]
  have hm : MeasurableSet {q : FieldInput × FieldInput | ∀ a,
      (profileExperiment .marks x' (T.restrict r) K U).fullKernel a q.1 =
        (profileExperiment .marks y' (T.restrict r) K U).fullKernel a q.2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => kernel_eq_measurable _ _
  refine (ae_map_iff am hm).2 ?_
  obtain ⟨l0, l1, l2⟩ := lift_charts hi bx.1 by'.1 hΛ
  have hcm : Measurable (Prod.map (ptChart : Pt Ω₁ → _) (ptChart : Pt Ω₂ → _)) :=
    ptChart_measurable.prodMap ptChart_measurable
  -- the real fields agree on U
  have hloc : ∀ᵐ q ∂Λ, restrictField U (realMarks y' q.2.1.1) = restrictField U
      (shift (MoT.S03F1.comp ⊤ (fun w => 0 + 1 * w) (realMarks x' q.1.1.1)) (2 * Real.log ‖(1 : ℂ)‖ + -Real.log t)) := by
    filter_upwards [fields_ae hi bx.1 by'.1 hΛ hae] with q h
    obtain ⟨-, f, hf, hq⟩ := h
    have h1 : realMarks y' q.2.1.1 = realMarks x' q.1.1.1 + regular ⊤ f := hq
    rw [h1, restrict_change hf, comp_id]
    simp
  have hent := he (κ.restrict r) (κ'.restrict r) Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by' ht hr' 0 1 K U one_ne_zero hK hKU
    (Pt Ω₁ × Pt Ω₂) Λ (Prod.map ptChart ptChart) hΛ.prob hcm
    (by rw [Measure.map_map measurable_fst hcm] at l1; exact l1)
    (by rw [Measure.map_map measurable_snd hcm] at l2; exact l2) hloc
  have hker := ae_of_ae_map hcm.aemeasurable
    (kernels_of_signature h21 hΦ bx by' ht hr' hK (U := U) (Λ.map (Prod.map ptChart ptChart)) l1 l2)
  have ux := (left_quasi hΛ).ae (P704.given_fieldInput hi bx.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (bx.2.2.1 .marks).2.1))
  have uy := (right_quasi hΛ).ae (P704.given_fieldInput hi by'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (by'.2.2.1 .marks).2.1))
  have hX := (hi _ _ x' bx.1 .marks (by decide)).2.2.1
  have hY := (hi _ _ y' by'.1 .marks (by decide)).2.2.1
  have vx := (left_quasi hΛ).ae (ae_of_ae_map hX (fullKernel_ae hi bx.1 bx.2.2.1 K U))
  have vy := (right_quasi hΛ).ae (ae_of_ae_map hY (fullKernel_ae hi by'.1 by'.2.2.1 K U))
  filter_upwards [hch, hent, hker, ux, uy, vx, vy] with q ⟨c, b, hp, hn⟩ h1 h2 h3 h4 h5 h6 a
  refine (h5 a).trans (Eq.trans ?_ (h6 a).symm)
  refine congrArg (fun m : Measure SurfaceProfiles => m.map fun w => w a) ?_
  exact h3.trans ((h2 ⟨c, b, hp, h1 c b hp hn⟩).trans h4.symm)

end CriticalFK.P701
