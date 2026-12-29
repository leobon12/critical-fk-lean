import CriticalFK.P701FieldsLaw
import CriticalFK.P701Gaps
import CriticalFK.P701Zoom
import CriticalFK.P701Measure

/-! P701: Lemma 7.27 (repaired) from Lemma 7.26 (repaired) and the coupling `RefreshPlane` of the fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

theorem vector_measurable {X L : Type} [MeasurableSpace X] [MeasurableSpace L]
    (D : S14.ProfileExperiment X L ℕ (fun _ => LocalProfiles)) : Measurable D.vector := by
  refine Measurable.of_eval fun a => Measurable.subtype_mk ?_
  exact (D.fullKernel a).measurable

theorem inputLaw_eq (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) {T : CostUnits} (hl : HasSurfaceLimits x T) (K : Set ℂ) (U : Window) :
    (profileExperiment .marks x T K U).inputLaw = fieldInputLaw .marks x := by
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  have hZ : Measurable fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks x T s.1) := by
    have h := (hl .marks).2.1
    have hr : Measurable (restrictProfiles K) := by unfold restrictProfiles; fun_prop
    exact hr.comp (h.comp measurable_fst)
  exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hX.prodMk hZ.aemeasurable)

/-- An almost sure statement on a product, moved to pairs with a common second coordinate. -/
theorem pairs_ae {P₀ : Measure (PlaneField × PlaneField)} [SFinite P₀] {B : PlaneField × PlaneField → Prop}
    (h : ∀ᵐ p ∂P₀, B p) {R : (PlaneField × PlaneField) × S10.AuxiliaryField → Fields × Fields} (hR : Measurable R)
    (e : ∀ u, R u = ((u.1.1,u.2),(u.1.2,u.2))) :
    ∀ᵐ p ∂(P₀.prod S10.auxiliaryLaw).map R, p.1.2 = p.2.2 ∧ B (p.1.1,p.2.1) := by
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hs : MeasurableSet {p : Fields × Fields | p.1.2 = p.2.2 ∧ (p.1.1,p.2.1) ∉ N} :=
    (measurableSet_eq_fun (measurable_fst.snd) (measurable_snd.snd)).inter
      ((measurable_fst.fst.prodMk measurable_snd.fst) hm.compl)
  have h1 : ∀ᵐ u ∂P₀.prod S10.auxiliaryLaw, u.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 := (ae_map_iff hR.aemeasurable hs).2 (h1.mono fun u hu => by rw [e u]; exact ⟨rfl, hu⟩)
  exact h2.mono fun p hp => ⟨hp.1, by_contra fun hb => hp.2 (hN hb)⟩

theorem scale_top {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    Tendsto x.primary.scale atTop atTop := hx.1.1.1.1

theorem shift_zero' (h : PlaneField) : shift h 0 = h := by
  ext φ
  change h φ + regular ⊤ (fun _ => (0 : ℝ)) φ = h φ
  rw [Lib.N25_2.regular_apply (locallyIntegrable_const (0 : ℝ) |>.locallyIntegrableOn _)]
  simp

theorem L7_27_repaired_of (h26 : L7_26_repaired) (hR : RefreshPlane) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hB : P705.BothColours)
    (hi : FieldInputMeasurable) : L7_27_repaired := by
  intro n Ω Ω' _ _ x y T hx hy hT lx ly hs K U hK hKU hroom D D' E hE hae
  obtain ⟨P₀, hP, p1, p2, hf⟩ := hR U hroom
  obtain ⟨-, cx⟩ := fieldsLaw_class hC hU hi hB hx
  obtain ⟨cy1, cy2⟩ := fieldsLaw_class hC hU hi hB hy
  rw [realLaw_free] at cx
  rw [realLaw_unit] at cy1 cy2
  let R : (PlaneField × PlaneField) × S10.AuxiliaryField → Fields × Fields := fun u => ((u.1.1,u.2),(u.1.2,u.2))
  have hRm : Measurable R := (measurable_fst.fst.prodMk measurable_snd).prodMk (measurable_fst.snd.prodMk measurable_snd)
  let P := (P₀.prod S10.auxiliaryLaw).map R
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 inferInstance
  have m1 : P.map Prod.fst = (P₀.map Prod.fst).prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map P₀ S10.auxiliaryLaw measurable_fst measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map measurable_fst hRm]; rfl
  have m2 : P.map Prod.snd = unitRealLaw.prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map P₀ S10.auxiliaryLaw measurable_snd measurable_id
    rw [Measure.map_id, p2] at this
    rw [this, Measure.map_map measurable_snd hRm]; rfl
  have hPf : ∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log 1) f ∧ p.2.1 = p.1.1 + regular ⊤ f := by
    have := pairs_ae hf hRm fun _ => rfl
    simpa using this
  have hyp : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 1) := by
    have h : Tendsto x.primary.scale atTop atTop := scale_top hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0] with j hj
    rw [← hs, div_self hj.ne']
  obtain ⟨Q, q0, q1, q2, -, q3, q4⟩ := h26 .free (.unit n) Ω Ω' x y T 1 hx hy hT lx ly one_pos hyp K U hK hKU P hPp
    (by rw [m1]; exact (p1.prod Measure.AbsolutelyContinuous.rfl).trans cx) (by rw [m2]; exact cy2) hPf
  have q3 := q3 (by rw [m2]; exact cy1)
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hFF : Measurable fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  have hS : MeasurableSet {v | (D'.localData v,D'.vector v) ∈ E} :=
    (((P589.localFields_measurable U).comp hF).prodMk (vector_measurable D')) hE
  have eD : D.inputLaw = fieldInputLaw .marks x := inputLaw_eq hi hx lx K U
  have eD' : D'.inputLaw = fieldInputLaw .marks y := inputLaw_eq hi hy ly K U
  rw [eD] at hae
  rw [eD']
  refine q3.ae_le ((ae_map_iff measurable_snd.aemeasurable hS).2 ?_)
  rw [← q0] at hPf
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hae), ae_of_ae_map hFF.aemeasurable hPf, q4]
    with q h1 h2 h3
  obtain ⟨e2, f, hf, e1⟩ := h2
  have e3 : D'.localData q.2 = D.localData q.1 := by
    change S16.localFields U (inputFields .marks q.2) = S16.localFields U (inputFields .marks q.1)
    refine Prod.ext ?_ (congrArg (S10.localField U) e2.symm)
    change restrictField U (inputFields .marks q.2).1 = restrictField U (inputFields .marks q.1).1
    rw [e1, restrict_change hf, Real.log_one, neg_zero, shift_zero']
  have e4 : D'.vector q.2 = D.vector q.1 := by
    funext a
    exact Subtype.ext (h3 a).symm
  change (D'.localData q.2,D'.vector q.2) ∈ E
  rw [e3, e4]
  exact h1

end CriticalFK.P701
