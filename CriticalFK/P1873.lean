import CriticalFK.P1873Limit
import CriticalFK.H20Four
import CriticalFK.P348Patch
import CriticalFK.P519Fields
import CriticalFK.P1604Window

/-! P1873: `H20.Gap4`, the kernels of hole, exterior and plateau after a shift by a placed recipe (pp. 161-163). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1873
open I01 P545 P567

section Given
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω}

/-- Given the fields F the sample has the fields F. -/
theorem given_fields (hx : IsOrdinaryExtraction x) :
    ∀ᵐ F ∂fieldLaw x, ∀ᵐ ω ∂ordinaryGivenFields x F, ordinaryFields x ω = F := by
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have := hG.1
  have hf := ordinaryFields_measurable hx
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Fields × OrdinaryFieldSample Ω => ordinaryFields x z.2 = z.1)
  unfold fieldLaw
  rw [← hG.2]
  exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)

/-- The profiles in K given the fields have the kernel of the surface. -/
theorem given_read (hx : IsOrdinaryExtraction x) {ξ : ℝ} (c : Carrier x ξ 0) (h : P8_7_actual) (hi : FieldInputMeasurable)
    [IsFiniteMeasure c.law] [IsFiniteMeasure (ordinaryFieldLaw x)] {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ F ∂fieldLaw x, (ordinaryGivenFields x F).map (fun ω => readK K (ordinaryProfiles x ξ 0 ω.1)) = c.ker K F := by
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have := hG.1
  have hf := ordinaryFields_measurable hx
  have : IsProbabilityMeasure x.law := hx.2.1
  have : Nonempty Ω := x.law.nonempty_of_neZero
  have : Nonempty (OrdinaryFieldSample Ω) := ⟨(Classical.arbitrary Ω, (reduceField S10.commonPeriod 0, fun _ => none))⟩
  have hr : Measurable fun ω : OrdinaryFieldSample Ω => readK K (ordinaryProfiles x ξ 0 ω.1) :=
    (readK_measurable K).comp ((ordinaryProfiles_measurable hx ξ 0).comp measurable_fst)
  have hk := c.free h hi hK costOf_measurable
  simp only [← readK_passOf] at hk
  have h1 := c.kernel_eq hx hi (readK_measurable K) hk
  have h2 := condDistrib_ae_eq_of_measure_eq_compProd (μ := ordinaryFieldLaw x) hf.aemeasurable measurable_id.aemeasurable hG.2
  have h3 := condDistrib_comp (μ := ordinaryFieldLaw x) hf.aemeasurable measurable_id.aemeasurable hr
  filter_upwards [h1, h2, h3] with F a1 a2 a3
  rw [Kernel.map_apply _ hr, a2] at a3
  exact a3.symm.trans a1

end Given

/-- The law of the fields has the class of the fields of the surface. -/
theorem fieldLaw_class {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (hS : S02.CLE4SphereLaw)
    (hU : S10.U6_1b) (hB : P705.BothColours) : P701.Equiv' (fieldLaw x) (P701.freeRealLaw.prod S10.auxiliaryLaw) := by
  rw [P1604.real_eq]
  exact P1451.ordinary_class hS hU hB hx

/-- A smooth change with compact support keeps the null sets of the fields. -/
theorem fieldLaw_changed {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) : (fieldLaw x).map (S16.changedFields f) ≪ fieldLaw x := by
  obtain ⟨h1, h2⟩ := fieldLaw_class hx hS hU hB
  have hadd : Measurable fun h : PlaneField => h + regular ⊤ f := Lib.N25_2.measurable_add_fld _
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hu : IsProbabilityMeasure P701.unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have hfr : IsProbabilityMeasure P701.freeRealLaw :=
    (Measure.isProbabilityMeasure_map_iff Lib.N25_2.measurable_shiftMap.aemeasurable).2 inferInstance
  have h3 : P701.freeRealLaw.map (fun h => h + regular ⊤ f) ≪ P701.freeRealLaw := by
    rw [P1604.real_eq]; exact P1433.Gap2_of f hf hfc
  have h4 : (P701.freeRealLaw.prod S10.auxiliaryLaw).map (S16.changedFields f) =
      (P701.freeRealLaw.map fun h => h + regular ⊤ f).prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map P701.freeRealLaw S10.auxiliaryLaw hadd measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  refine (h1.map (P544.measurable_changedFields f)).trans (Measure.AbsolutelyContinuous.trans ?_ h2)
  rw [h4]
  exact h3.prod Measure.AbsolutelyContinuous.rfl

/-- **Two disjoint compact sets.** f vanishes near K and is b near L. -/
theorem compact_kernels {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (ξ : ℝ) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours)
    (hc : OrdinarySurfaceCompanion) (h : P8_7_actual) (h26 : L7_26_actual) (hP : P1748.CompactProducts)
    {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) {b : ℝ} (h0 : S16.ConstantNear K f 0) (hb : S16.ConstantNear L f b) :
    ∀ᵐ F ∂fieldLaw x, (ordinaryGivenFields x (S16.changedFields f F)).map
        (fun ω => (readK K (ordinaryProfiles x ξ 0 ω.1),readK L (ordinaryProfiles x ξ 0 ω.1))) =
      ((ordinaryGivenFields x F).map fun ω => readK K (ordinaryProfiles x ξ 0 ω.1)).prod
        ((ordinaryGivenFields x (shift F.1 b,F.2)).map fun ω => readK L (ordinaryProfiles x ξ 0 ω.1)) := by
  have hi := fieldInputs hS hU
  obtain ⟨c⟩ := carrier_exists hc (P513.FieldCompanionExtension_of hS hU) hx ξ 0
  have := c.prob hi
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have hac : fieldLaw x ≪ c.nu := c.fields_ac hx hi
  have hca : c.nu ≪ fieldLaw x := (c.nu_class hS hU hB).1.trans (fieldLaw_class hx hS hU hB).2
  have hT := P544.measurable_changedFields f
  have hTb := P544.measurable_changedFields fun _ : ℂ => b
  have n1 : c.nu.map (S16.changedFields f) ≪ c.nu := c.nu_change P1433.Gap2_of hS hU hB hf hfc
  have n2 : c.nu.map (S16.changedFields fun _ => b) ≪ c.nu := by
    have h1 := (P548.fieldsLaw_shift hS hU hB c.isSurface c.isSurface b).1
    unfold P701.fieldsLaw at h1
    rwa [← c.nu_eq hi] at h1
  have t1 := fieldLaw_changed hx hS hU hB hf hfc
  have t2 : (fieldLaw x).map (S16.changedFields fun _ => b) ≪ fieldLaw x := ((hac.map hTb).trans n2).trans hca
  have k1 := c.ker_change P1433.Gap2_of h26 h hS hU hB hK hf hfc h0
  have k2 : ∀ᵐ F ∂c.nu, c.ker L (S16.changedFields (fun _ => b) F) = c.ker L (S16.changedFields f F) := by
    obtain ⟨V, hV, hLV, hfV⟩ := hb
    refine ker_pair c h26 h hS hU hL hTb hT n2 n1 (V := ⟨V,hV⟩) hLV (g := fun z => f z - b)
      ⟨hf.sub contDiff_const, ⟨-b, by simpa using hfc⟩, fun z hz => by simp [hfV z hz]⟩ fun F => ⟨rfl, ?_⟩
    change F.1 + regular ⊤ f = F.1 + regular ⊤ (fun _ => b) + regular ⊤ fun z => f z - b
    rw [add_assoc]
    congr 1
    ext φ
    change _ = regular ⊤ (fun _ => b) φ + regular ⊤ (fun z => f z - b) φ
    have l1 : LocallyIntegrableOn f ((⊤ : Window) : Set ℂ) volume := hf.continuous.locallyIntegrable.locallyIntegrableOn _
    have l2 : LocallyIntegrableOn (fun _ : ℂ => b) ((⊤ : Window) : Set ℂ) volume :=
      continuous_const.locallyIntegrable.locallyIntegrableOn _
    have hc3 : Continuous fun z => f z - b := hf.continuous.sub continuous_const
    rw [Lib.N25_2.regular_apply l1, Lib.N25_2.regular_apply l2,
      Lib.N25_2.regular_apply (hc3.locallyIntegrable.locallyIntegrableOn _), ← integral_add]
    · exact integral_congr_ae (ae_of_all _ fun z => by ring)
    · exact (continuous_const.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    · exact (hc3.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have g1 := given_read hx c h hi hK
  have g2 := given_read hx c h hi hL
  have g3 := given_read hx c h hi (hK.union hL)
  have hk : Measurable fun v : Costs => (keep K v,keep L v) := (keep_measurable K).prodMk (keep_measurable L)
  have hr : Measurable fun ω : OrdinaryFieldSample Ω => readK (K ∪ L) (ordinaryProfiles x ξ 0 ω.1) :=
    (readK_measurable _).comp ((ordinaryProfiles_measurable hx ξ 0).comp measurable_fst)
  filter_upwards [g1, ae_of_ae_map hTb.aemeasurable (t2.ae_le g2), ae_of_ae_map hT.aemeasurable (t1.ae_le g3),
    ae_of_ae_map hT.aemeasurable (t1.ae_le (hac.ae_le (ker_prod c hP h hi hK hL hd))), hac.ae_le k1, hac.ae_le k2]
    with F a1 a2 a3 a4 a5 a6
  have e : (fun ω : OrdinaryFieldSample Ω => (readK K (ordinaryProfiles x ξ 0 ω.1),readK L (ordinaryProfiles x ξ 0 ω.1))) =
      (fun v => (keep K v,keep L v)) ∘ fun ω => readK (K ∪ L) (ordinaryProfiles x ξ 0 ω.1) := by
    funext ω
    simp only [Function.comp, keep_read subset_union_left, keep_read subset_union_right]
  rw [e, ← Measure.map_map hk hr, a3, a4, a5, ← a6, a1]
  congr 1
  exact a2.symm

/-- All tests with bounded support in V. -/
def openRead (V : Set ℂ) (p : PassageProfiles) : Costs :=
  fun j => (p.1 (H20.compactCoordinate V j),p.2 (H20.compactCoordinate V j))

theorem openRead_measurable (V : Set ℂ) : Measurable (openRead V) := by unfold openRead; fun_prop

/-- The same with an open set in the place of K. -/
theorem open_kernels {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (ξ : ℝ) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours)
    (hc : OrdinarySurfaceCompanion) (h : P8_7_actual) (h26 : L7_26_actual) (hP : P1748.CompactProducts)
    {V L : Set ℂ} (hV : IsOpen V) (hL : IsCompact L) (hd : Disjoint V L) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) {b : ℝ} (h0 : ∀ z ∈ V, f z = 0) (hb : S16.ConstantNear L f b) :
    ∀ᵐ F ∂fieldLaw x, (ordinaryGivenFields x (S16.changedFields f F)).map
        (fun ω => (openRead V (ordinaryProfiles x ξ 0 ω.1),readK L (ordinaryProfiles x ξ 0 ω.1))) =
      ((ordinaryGivenFields x F).map fun ω => openRead V (ordinaryProfiles x ξ 0 ω.1)).prod
        ((ordinaryGivenFields x (shift F.1 b,F.2)).map fun ω => readK L (ordinaryProfiles x ξ 0 ω.1)) := by
  obtain ⟨K, hK, hKV, hlim⟩ := exists_exhaustion hV
  have := (P513.OrdinaryGivenFields_of Ω x hx).1
  have hp : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ 0 ω.1 :=
    (ordinaryProfiles_measurable hx ξ 0).comp measurable_fst
  have hr (M : Set ℂ) := (readK_measurable M).comp hp
  have ho := (openRead_measurable V).comp hp
  have hl (p : PassageProfiles) : Tendsto (fun n => readK (K n) p) atTop (𝓝 (openRead V p)) :=
    tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ((hlim j).mono fun n hn => by simp only [openRead, readK, hn])
  filter_upwards [ae_all_iff.2 fun n => compact_kernels hx ξ hS hU hB hc h h26 hP (hK n) hL (hd.mono_left (hKV n)) hf hfc
    ⟨V, hV, hKV n, h0⟩ hb] with F hF
  have e (m m' : Measure (OrdinaryFieldSample Ω)) [IsFiniteMeasure m] [IsFiniteMeasure m'] {g g' : OrdinaryFieldSample Ω → Costs}
      (hg : Measurable g) (hg' : Measurable g') : (m.map g).prod (m'.map g') = (m.prod m').map (Prod.map g g') :=
    Measure.map_prod_map m m' hg hg'
  refine (map_limit (fun n => (hr (K n)).prodMk (hr L)) (ho.prodMk (hr L)) (fun n => (hr (K n)).prodMap (hr L))
    (ho.prodMap (hr L)) (fun ω => (hl _).prodMk_nhds tendsto_const_nhds)
    (fun ω => (hl _).prodMk_nhds tendsto_const_nhds) fun n => (hF n).trans (e _ _ (hr _) (hr _))).trans (e _ _ ho (hr _)).symm

/-- The zoomed fields do not see a change which vanishes in the window. -/
theorem zoom_changed (U : Window) (s : S15.Shell) (hs : 0 < s.radius) {f : ℂ → ℝ} (hf : Continuous f)
    (h0 : ∀ z ∈ place s '' (U : Set ℂ), f z = 0) (F : Fields) :
    S15.zoomPair U s.center s.radius 0 (S16.changedFields f F).1 (S16.changedFields f F).2 =
      S15.zoomPair U s.center s.radius 0 F.1 F.2 := by
  refine Prod.ext ?_ rfl
  change shift (MoT.S03F1.comp U _ (F.1 + regular ⊤ f)) _ = shift (MoT.S03F1.comp U _ F.1) _
  have hc := P519.zoom_conf U s.center hs
  congr 1
  rw [P348.comp_add' hc, P348.comp_reg' hc hf.continuousOn]
  convert add_zero _
  have e : regular U (fun z => f (s.center + s.radius * z)) = regular U fun _ => 0 := by
    ext φ
    have hc' : Continuous fun z : ℂ => f (s.center + s.radius * z) := hf.comp (by fun_prop)
    rw [Lib.N25_2.regular_apply (hc'.locallyIntegrable.locallyIntegrableOn _),
      Lib.N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ (U : Set ℂ)
    · have h1 : f (s.center + s.radius * z) = 0 := h0 _ ⟨z, hz, rfl⟩
      simp only [h1]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]
  rw [e, Lib.N25_2.regular_zero]

/-- The profiles of a region from the tests with bounded support in a larger open set. -/
def part (V : Set ℂ) (v : Costs) : PassageProfiles :=
  (fun q => (v (H20.compactCoordinate V q)).1,fun q => (v (H20.compactCoordinate V q)).2)

theorem part_measurable (V : Set ℂ) : Measurable (part V) := by unfold part; fun_prop

theorem empty_support {V : Set ℂ} (q : ℕ) : testSupport (H20.compactCoordinate V q) ⊆ V ∧
    Bornology.IsBounded (testSupport (H20.compactCoordinate V q)) := by
  by_cases hq : testSupport q ⊆ V ∧ Bornology.IsBounded (testSupport q)
  · rwa [H20.compactCoordinate_exact V q hq.1 hq.2]
  · rw [H20.compactCoordinate, ite_eq_right hq]
    have h : testSupport emptyTestIndex ⊆ ∅ := by
      by_cases h1 : testSupport emptyTestIndex ⊆ ∅
      · exact h1
      · simpa only [supportCoordinate, h1, ite_false] using P705.support_coordinate ∅ emptyTestIndex
    exact ⟨h.trans (empty_subset _), Bornology.isBounded_empty.subset h⟩

theorem part_open {V V' : Set ℂ} (h : V ⊆ V') (p : PassageProfiles) : part V (openRead V' p) =
    (fun q => p.1 (H20.compactCoordinate V q),fun q => p.2 (H20.compactCoordinate V q)) := by
  have e q : H20.compactCoordinate V' (H20.compactCoordinate V q) = H20.compactCoordinate V q :=
    H20.compactCoordinate_exact _ _ ((empty_support q).1.trans h) (empty_support q).2
  simp only [part, openRead, e]

/-- **`H20.Gap4`.** -/
theorem kernels_of (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) (hc : OrdinarySurfaceCompanion)
    (h : P8_7_actual) (h26 : L7_26_actual) (hP : P1748.CompactProducts) : H20.Gap4 := by
  intro Ω _ _ x ξ c hsafe r W b hr hW
  have hx := x.property.1
  set s := actualShell c with hsdef
  have hs : 0 < s.radius := P1450.radius_pos c
  have hs' : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcont : Continuous (place s) := by unfold place; fun_prop
  have hback (w : ℂ) : (place s w - s.center) / s.radius = w := by unfold place; field_simp; ring
  have hinj : Function.Injective (place s) := fun u v e => by rw [← hback u, e, hback]
  have hopen (U : Set ℂ) (hU : IsOpen U) : IsOpen (place s '' U) := by
    have e : place s '' U = (fun z => (z - s.center) / s.radius) ⁻¹' U := by
      ext z
      refine ⟨?_, fun hz => ⟨_, hz, ?_⟩⟩
      · rintro ⟨w, hw, rfl⟩; change (place s w - _) / _ ∈ U; rwa [hback]
      · unfold place; field_simp; ring
    rw [e]; exact hU.preimage (by fun_prop)
  have hval (w : ℂ) : r.placed s (place s w) = r.shift w := by unfold S18.Recipe.placed; rw [hback]
  have g1 : shellGeometry.inner - shellGeometry.clearance = 3/4 := by norm_num [shellGeometry]
  have g2 : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  let U₁ := innerWindow shellGeometry
  let U₂ := exteriorWindow shellGeometry
  have m1 {w : ℂ} (hw : w ∈ (U₁ : Set ℂ)) : ‖w‖ < 3/4 := by
    have : w ∈ Metric.ball (0:ℂ) (shellGeometry.inner - shellGeometry.clearance) := hw
    rwa [g1, mem_ball_zero_iff] at this
  have m2 {w : ℂ} (hw : w ∈ (U₂ : Set ℂ)) : 4 < ‖w‖ := by
    have : w ∉ Metric.closedBall (0:ℂ) shellGeometry.enlargement := hw
    rwa [g2, mem_closedBall_zero_iff, not_le] at this
  have z1 {w : ℂ} (hw : w ∈ (U₁ : Set ℂ)) : r.shift w = 0 := by
    by_contra h0
    exact disjoint_left.1 hr.2.2.2.2.1 (subset_tsupport _ h0) (Metric.ball_subset_closedBall hw)
  have z2 {w : ℂ} (hw : w ∈ (U₂ : Set ℂ)) : r.shift w = 0 := by
    by_contra h0
    have := mem_ball_zero_iff.1 (hr.2.2.2.2.2 (subset_tsupport _ h0))
    linarith [m2 hw]
  let V := place s '' ((U₁ : Set ℂ) ∪ U₂)
  let L := place s '' closure W
  have hV0 : ∀ z ∈ V, r.placed s z = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hval]
    exact hw.elim z1 z2
  have hd : Disjoint V L := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    obtain rfl := hinj e
    have h3 := hW.2.2.1 hw'
    exact hw.elim (fun h4 => by linarith [m1 h4, h3.1]) fun h4 => by linarith [m2 h4, h3.2]
  have hb : S16.ConstantNear L (r.placed s) b := by
    obtain ⟨O, hO, hWO, hfO⟩ := hW.2.2.2
    refine ⟨place s '' O, hopen O hO, image_mono hWO, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hval]; exact hfO w hw
  have hf := P569.placed_smooth hr s
  have hfc := (placed_support hr hsafe).1
  have hac := fieldLaw_changed hx hS hU hB hf hfc
  have hG := P513.OrdinaryGivenFields_of Ω x.val hx
  have := hG.1
  have hp : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x.val ξ 0 ω.1 :=
    (ordinaryProfiles_measurable hx ξ 0).comp measurable_fst
  -- the regions, from the fields and the tests in V and L
  let Φ : Fields → Costs → RetainedOrdinary U₁ × RetainedOrdinary U₂ := fun F v =>
    ((S15.zoomPair U₁ s.center s.radius 0 F.1 F.2,part (place s '' (U₁ : Set ℂ)) v),
      (S15.zoomPair U₂ s.center s.radius 0 F.1 F.2,part (place s '' (U₂ : Set ℂ)) v))
  have hΦ F : Measurable (Φ F) :=
    (measurable_const.prodMk (part_measurable _)).prodMk (measurable_const.prodMk (part_measurable _))
  let Ψ : Costs → PassageProfiles := fun v =>
    (fun q => (v (supportCoordinate (place s '' W) q)).1,fun q => (v (supportCoordinate (place s '' W) q)).2)
  have hΨ : Measurable Ψ := by simp only [Ψ]; fun_prop
  have eΦ (ω : OrdinaryFieldSample Ω) : H20.boundedPair x.val ξ s ω =
      Φ (ordinaryFields x.val ω) (openRead V (ordinaryProfiles x.val ξ 0 ω.1)) := by
    have e1 := part_open (image_mono subset_union_left : place s '' (U₁ : Set ℂ) ⊆ V) (ordinaryProfiles x.val ξ 0 ω.1)
    have e2 := part_open (image_mono subset_union_right : place s '' (U₂ : Set ℂ) ⊆ V) (ordinaryProfiles x.val ξ 0 ω.1)
    change _ = ((_,part (place s '' (U₁ : Set ℂ)) _),(_,part (place s '' (U₂ : Set ℂ)) _))
    rw [e1, e2]
    rfl
  have eΨ (ω : OrdinaryFieldSample Ω) : profilesIn x.val ξ (place s '' W) ω = Ψ (readK L (ordinaryProfiles x.val ξ 0 ω.1)) := by
    have e q : supportCoordinate L (supportCoordinate (place s '' W) q) = supportCoordinate (place s '' W) q :=
      supportCoordinate_exact _ _ ((P705.support_coordinate _ q).trans (image_mono subset_closure))
    simp only [Ψ, readK, e]
    rfl
  have hΦ0 F : Φ (S16.changedFields (r.placed s) F) = Φ F := by
    funext v
    simp only [Φ]
    rw [zoom_changed U₁ s hs hf.continuous (fun z hz => hV0 z (image_mono subset_union_left hz)) F,
      zoom_changed U₂ s hs hf.continuous (fun z hz => hV0 z (image_mono subset_union_right hz)) F]
  have hT := P544.measurable_changedFields (r.placed s)
  filter_upwards [open_kernels hx ξ hS hU hB hc h h26 hP (hopen _ (U₁.isOpen.union U₂.isOpen))
    (hW.2.1.image hcont) hd hf hfc hV0 hb, given_fields hx, ae_of_ae_map hT.aemeasurable (hac.ae_le (given_fields hx))]
    with F a1 a2 a3
  have c1 : (ordinaryGivenFields x.val (S16.changedFields (r.placed s) F)).map
      (fun ω => (H20.boundedPair x.val ξ s ω,profilesIn x.val ξ (place s '' W) ω)) =
      (ordinaryGivenFields x.val (S16.changedFields (r.placed s) F)).map (Prod.map (Φ F) Ψ ∘
        fun ω => (openRead V (ordinaryProfiles x.val ξ 0 ω.1),readK L (ordinaryProfiles x.val ξ 0 ω.1))) := by
    refine Measure.map_congr (a3.mono fun ω hω => ?_)
    simp only [Function.comp, Prod.map]
    rw [eΦ, eΨ, hω, hΦ0]
  have c2 : (ordinaryGivenFields x.val F).map (H20.boundedPair x.val ξ s) =
      (ordinaryGivenFields x.val F).map (Φ F ∘ fun ω => openRead V (ordinaryProfiles x.val ξ 0 ω.1)) := by
    refine Measure.map_congr (a2.mono fun ω hω => ?_)
    simp only [Function.comp]
    rw [eΦ, hω]
  have c3 : profilesIn x.val ξ (place s '' W) = Ψ ∘ fun ω => readK L (ordinaryProfiles x.val ξ 0 ω.1) := funext eΨ
  have ho : Measurable fun ω : OrdinaryFieldSample Ω => openRead V (ordinaryProfiles x.val ξ 0 ω.1) :=
    (openRead_measurable V).comp hp
  have hl : Measurable fun ω : OrdinaryFieldSample Ω => readK L (ordinaryProfiles x.val ξ 0 ω.1) :=
    (readK_measurable L).comp hp
  rw [c1, c2, c3, ← Measure.map_map ((hΦ F).prodMap hΨ) (ho.prodMk hl), a1, ← Measure.map_map (hΦ F) ho,
    ← Measure.map_map hΨ hl, Measure.map_prod_map _ _ (hΦ F) hΨ]

/-- **The result**, from named statements. -/
theorem Gap4_of (hS : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (he : CriticalFK.I01.WholeWallExhaustion) (hc : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h : CriticalFK.I01.P8_7_actual) (h26 : CriticalFK.I01.L7_26_actual) (k1 : CriticalFK.I01.ChartsFromInput)
    (k2 : CriticalFK.I01.E7_2_embedded_actual) (k3 : CriticalFK.I01.L7_20_readout_actual)
    (k4 : CriticalFK.I01.SurfaceBlockExtractionExists) (k5 : CriticalFK.I01.FiniteChartCompilation)
    (k6 : CriticalFK.I01.U7_11a) : CriticalFK.H20.Gap4 :=
  kernels_of hS h6.1 (P705.BothColours_of hS h9 h6 he) hc h h26 fun _ _ _ _ _ hx hT hl _ _ hK hd _ hD =>
    P1603.compact_product k1 k2 k3 k4 (fun _ _ x hx => P865.Products.supply_free k5 k6 P553.U7_11a_first_of x hx)
      hx hT hl (by decide) hK hd hD

end CriticalFK.P1873

#print axioms CriticalFK.P1873.Gap4_of
