import CriticalFK.P548Law
import CriticalFK.I01StatementsActualFields

/-! P548: null sets of (field, profiles) pass from one scale to another (L7.26) and from the maps of random size to the
maps with exactly n edges (L7.27). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

theorem regular_const_add (a b : ℝ) :
    regular ⊤ (fun _ => a) + regular ⊤ (fun _ => b) = (regular ⊤ (fun _ => a + b) : PlaneField) := by
  ext φ
  change regular ⊤ (fun _ => a) φ + regular ⊤ (fun _ => b) φ = _
  have hc : ∀ c : ℝ, LocallyIntegrableOn (fun _ : ℂ => c) ((⊤ : Window) : Set ℂ) volume := fun c =>
    (continuous_const.locallyIntegrable).locallyIntegrableOn _
  rw [Lib.N25_2.regular_apply (hc a), Lib.N25_2.regular_apply (hc b), Lib.N25_2.regular_apply (hc (a + b))]
  simp only [add_mul]
  rw [integral_const_mul, integral_const_mul, integral_add, integral_const_mul, integral_const_mul]
  all_goals exact (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _

theorem regular_const_zero : (regular ⊤ (fun _ => 0) : PlaneField) = 0 := by
  have h := regular_const_add 0 0
  rw [add_zero] at h
  exact add_eq_left.1 h

theorem shift_shift' (h : PlaneField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  unfold shift; rw [add_assoc, regular_const_add]

theorem shift_zero' (h : PlaneField) : shift h 0 = h := by
  unfold shift; rw [regular_const_zero, add_zero]

/-- A constant added to the field of random height keeps the null sets. -/
theorem freeRealLaw_shift (c : ℝ) : P701.Equiv' (P701.freeRealLaw.map fun h => shift h c) P701.freeRealLaw := by
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hu : IsProbabilityMeasure P701.unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have hS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hc : Measurable fun h : PlaneField => shift h c := Lib.N25_2.measurable_add_fld _
  have hg : P701.Equiv' ((gaussianReal 0 1).map (· + c)) (gaussianReal 0 1) := by
    rw [gaussianReal_map_add_const]
    exact ⟨(gaussianReal_absolutelyContinuous _ one_ne_zero).trans (gaussianReal_absolutelyContinuous' _ one_ne_zero),
      (gaussianReal_absolutelyContinuous _ one_ne_zero).trans (gaussianReal_absolutelyContinuous' _ one_ne_zero)⟩
  have e : P701.freeRealLaw.map (fun h => shift h c) =
      (P701.unitRealLaw.prod ((gaussianReal 0 1).map (· + c))).map fun p => shift p.1 p.2 := by
    have h1 := Measure.map_prod_map P701.unitRealLaw (gaussianReal 0 1) measurable_id (measurable_add_const c)
    rw [Measure.map_id] at h1
    unfold P701.freeRealLaw
    rw [h1, Measure.map_map hc hS, Measure.map_map hS (measurable_id.prodMap (measurable_add_const c))]
    congr 1
    funext p
    exact shift_shift' _ _ _
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (· + c)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const c).aemeasurable).2 inferInstance
  rw [e]
  exact ⟨(Measure.AbsolutelyContinuous.rfl.prod hg.1).map hS, (Measure.AbsolutelyContinuous.rfl.prod hg.2).map hS⟩

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The class of the fields of a surface of random size is kept when a constant is added. -/
theorem fieldsLaw_shift (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hB : P705.BothColours) {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    {y' : RawSurfaceData Ω'} (hy' : IsSurface .free y') (c : ℝ) :
    P701.Equiv' ((P701.fieldsLaw y).map (S16.changedFields fun _ => c)) (P701.fieldsLaw y') := by
  have hi := P545.fieldInputs hS hU
  obtain ⟨a1, a2⟩ := P701.fieldsLaw_class hS hU hi hB hy
  obtain ⟨b1, b2⟩ := P701.fieldsLaw_class hS hU hi hB hy'
  rw [P701.realLaw_free] at a1 a2 b1 b2
  have hT := P544.measurable_changedFields fun _ : ℂ => c
  have hc : Measurable fun h : PlaneField => shift h c := Lib.N25_2.measurable_add_fld _
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hu : IsProbabilityMeasure P701.unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have hfr : IsProbabilityMeasure P701.freeRealLaw :=
    (Measure.isProbabilityMeasure_map_iff Lib.N25_2.measurable_shiftMap.aemeasurable).2 inferInstance
  have h4 : (P701.freeRealLaw.prod S10.auxiliaryLaw).map (S16.changedFields fun _ => c) =
      (P701.freeRealLaw.map fun h => shift h c).prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map P701.freeRealLaw S10.auxiliaryLaw hc measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  obtain ⟨c1, c2⟩ := freeRealLaw_shift c
  constructor
  · refine (a1.map hT).trans (Measure.AbsolutelyContinuous.trans ?_ b2)
    rw [h4]; exact c1.prod Measure.AbsolutelyContinuous.rfl
  · refine b1.trans (Measure.AbsolutelyContinuous.trans ?_ (a2.map hT))
    rw [h4]; exact c2.prod Measure.AbsolutelyContinuous.rfl

/-- L7.26: the same null sets on another scale, for the field with the logarithm of the ratio added. -/
theorem scale_ac (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) (h26 : L7_26_actual) {y : RawSurfaceData Ω}
    (hy : IsSurface .free y) {y' : RawSurfaceData Ω'} (hy' : IsSurface .free y') {T : CostUnits} (hT : T.Positive)
    (hl : HasSurfaceLimits y T) (hl' : HasSurfaceLimits y' T) {r : ℝ} (hr : 0 < r)
    (hlim : Tendsto (fun j => y'.primary.scale j / y.primary.scale j) atTop (𝓝 r)) {K : Set ℂ} (hK : IsCompact K)
    {Z : Type} [MeasurableSpace Z] {φ : PlaneField → Z} (hφ : Measurable φ) :
    readLaw (fun h => φ (shift h (Real.log r))) K y' T ≪ readLaw φ K y T := by
  have hi := P545.fieldInputs hS hU
  let c : ℝ := -Real.log r
  have hc : Measurable fun h : PlaneField => shift h (Real.log r) := Lib.N25_2.measurable_add_fld _
  have hTm := P544.measurable_changedFields fun _ : ℂ => c
  have hm : Measurable fun F : P701.Fields => (F,S16.changedFields (fun _ => c) F) := measurable_id.prodMk hTm
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  obtain ⟨hp', hX'⟩ := fieldInput_aem hi hy'
  have h1 : IsProbabilityMeasure (fieldInputLaw .marks y) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have h1' : IsProbabilityMeasure (fieldInputLaw .marks y') := (Measure.isProbabilityMeasure_map_iff hX').2 inferInstance
  have h2 : IsProbabilityMeasure (P701.fieldsLaw y) :=
    (Measure.isProbabilityMeasure_map_iff inputFields_meas.aemeasurable).2 inferInstance
  obtain ⟨hs1, hs2⟩ := fieldsLaw_shift hS hU hB hy hy' c
  set P := (P701.fieldsLaw y).map fun F => (F,S16.changedFields (fun _ => c) F) with hP
  have e1 : P.map Prod.fst = P701.fieldsLaw y := by
    rw [hP, Measure.map_map measurable_fst hm]; exact Measure.map_id
  have e2 : P.map Prod.snd = (P701.fieldsLaw y).map (S16.changedFields fun _ => c) := by
    rw [hP, Measure.map_map measurable_snd hm]; rfl
  have hG : MeasurableSet {p : P701.Fields × P701.Fields | p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ fun _ => c} :=
    (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).inter
      (measurableSet_eq_fun measurable_snd.fst ((Lib.N25_2.measurable_add_fld _).comp measurable_fst.fst))
  have hPG : ∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ fun _ => c :=
    (ae_map_iff hm.aemeasurable hG).2 (ae_of_all _ fun F => ⟨rfl, rfl⟩)
  obtain ⟨Q, q1, q2, -, -, q5, q4⟩ := h26 .free .free Ω Ω' y y' T r hy hy' hT hl hl' hr hlim K ⊤ hK
    (fun _ _ => trivial) P ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance)
    (Eq.absolutelyContinuous e1) (by rw [e2]; exact hs1)
    (hPG.mono fun p hp => ⟨hp.1, fun _ => c, weylChange_const ⊤ c, hp.2⟩)
  have hF := inputFields_meas
  have hQ : ∀ᵐ q ∂Q, (inputFields .marks q.2).1 = (inputFields .marks q.1).1 + regular ⊤ fun _ => c := by
    rw [← q1] at hPG
    exact (ae_of_ae_map ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd)).aemeasurable hPG).mono fun q hq => hq.2
  have hg : Measurable fun v => φ (inputFields .marks v).1 := hφ.comp (measurable_fst.comp hF)
  have hg' : Measurable fun v => φ (shift (inputFields .marks v).1 (Real.log r)) :=
    (hφ.comp hc).comp (measurable_fst.comp hF)
  have h3 := coupling_ac (k := (profileExperiment .marks y T K ⊤).fullKernel 0)
    (k' := (profileExperiment .marks y' T K ⊤).fullKernel 0) hg hg' q2 (q5 (by rw [e2]; exact hs2)) (by
      filter_upwards [q4, hQ] with q a b'
      refine ⟨congrArg φ ?_, a 0⟩
      rw [b']
      change _ = shift (shift _ c) _
      rw [shift_shift', neg_add_cancel, shift_zero'])
  rw [readLaw_eq hi hy hl K ⊤ hφ, readLaw_eq hi hy' hl' K ⊤ (φ := fun h => φ (shift h (Real.log r))) (hφ.comp hc)]
  exact h3.map (measurable_id.prodMap costPart_measurable)

/-- L7.27: the same null sets for the maps with exactly n edges, for readings of the field in a window with room. -/
theorem unit_ac (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (h27 : L7_27_actual) {n : ℕ → ℕ} {y : RawSurfaceData Ω}
    (hy : IsSurface .free y) {y' : RawSurfaceData Ω'} (hy' : IsSurface (.unit n) y') {T : CostUnits} (hT : T.Positive)
    (hl : HasSurfaceLimits y T) (hl' : HasSurfaceLimits y' T) (hs : y.primary.scale = y'.primary.scale)
    {K : Set ℂ} (hK : IsCompact K) {U : Window} (hKU : K ⊆ (U : Set ℂ)) (hR : LeavesRoom U) {Z : Type}
    [MeasurableSpace Z] {ψ : Fld U → Z} (hψ : Measurable ψ) :
    readLaw (fun h => ψ (restrictField U h)) K y' T ≪ readLaw (fun h => ψ (restrictField U h)) K y T := by
  have hi := P545.fieldInputs hS hU
  have hφ : Measurable fun h : PlaneField => ψ (restrictField U h) :=
    hψ.comp (Lib.N2_3R.measurable_restrictField le_top)
  have hF := inputFields_meas
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  obtain ⟨hp', hX'⟩ := fieldInput_aem hi hy'
  have h1 : IsProbabilityMeasure (fieldInputLaw .marks y) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have h1' : IsProbabilityMeasure (fieldInputLaw .marks y') := (Measure.isProbabilityMeasure_map_iff hX').2 inferInstance
  rw [readLaw_eq hi hy hl K U hφ, readLaw_eq hi hy' hl' K U hφ]
  refine Measure.AbsolutelyContinuous.map ?_ (measurable_id.prodMap costPart_measurable)
  have hg : Measurable fun v => ψ (restrictField U (inputFields .marks v).1) := hφ.comp (measurable_fst.comp hF)
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hN' := (hg.prodMap measurable_id) hN
  rw [Measure.map_apply (hg.prodMap measurable_id) hN] at h0 ⊢
  have h2 := (compProd_zero hN').1 h0
  refine (compProd_zero hN').2 ?_
  let ev : Kernel (S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles)) LocalProfiles :=
    ⟨fun p => (p.2 0 : Measure LocalProfiles),
      measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd)⟩
  have : IsMarkovKernel ev := ⟨fun p => (p.2 0).2⟩
  have hM : MeasurableSet {q : (S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles)) × LocalProfiles |
      (ψ q.1.1.1,q.2) ∈ N} := ((hψ.comp measurable_fst.fst.fst).prodMk measurable_snd) hN
  have hE := (Kernel.measurable_kernel_prodMk_left (κ := ev) hM) (measurableSet_singleton 0)
  have eL (z : Type) (_ : MeasurableSpace z) (u : RawSurfaceData z) (κ : SurfaceKind) (hu : IsSurface κ u)
      (hlu : HasSurfaceLimits u T) : (profileExperiment .marks u T K U).inputLaw = fieldInputLaw .marks u := by
    have hZ : Measurable fun s : z × S10.WallSample => restrictProfiles K (surfaceProfiles .marks u T s.1) :=
      (P704.restrictProfiles_measurable K).comp ((profiles_measurable hlu).comp measurable_fst)
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((fieldInput_aem hi hu).2.prodMk hZ.aemeasurable)
  have h3 := h27 n Ω Ω' y y' T hy hy' hT hl hl' hs K U hK hKU hR _ hE (by
    rw [eL _ _ y _ hy hl]; exact h2)
  rw [eL _ _ y' _ hy' hl'] at h3
  exact h3

end CriticalFK.P548
