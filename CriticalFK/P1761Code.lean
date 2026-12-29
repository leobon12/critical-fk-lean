import CriticalFK.P1761Walls
import CriticalFK.P220LocalWalls
import CriticalFK.P209Loops
import CriticalFK.P556Walls

/-! P1761: `WallCode` proved. The outermost whole wall around z contains all others, so its code only says which ball unions are
met by SOME whole wall around z; such an event does not change when the field is resampled outside the ball. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 S10

/-- Some whole wall around z in U has a side which meets O. -/
def Hits (z : ℂ) (U : Window) (O : Set ST1.Sphere) (J : AuxiliaryField) : Prop :=
  ∃ W side, S16.WholeWallAround (0,J) {z} U W side ∧ (wallSide W side ∩ O).Nonempty

/-- Whole walls are read from finitely many conditions, as in `P545.walled_covered`, for one wall. -/
theorem around_iff {J : AuxiliaryField} {K : Set ℂ} (hK : IsCompact K) (U : Window) (C : CompactExhaustion (points U))
    {W : S10.Wall} (hW : Occurs (walls false J) W) (hvalid : W.Valid) (b : Bool) :
    S16.WholeWallAround (0,J) K U W b ↔
      ∃ m n : ℕ, P545.Fits (cthickening (1 / ((n : ℝ) + 1)) K) (Subtype.val '' C m) W (if b then .left else .right) := by
  constructor
  · rintro ⟨-, -, hp, hcl, δ, hδ, hin⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hc1 : closure (W.side (if b then .left else .right)) ⊆ pt '' points U := subset_union_left.trans hcl
    have hcc : IsCompact (pt ⁻¹' closure (W.side (if b then .left else .right))) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_).2 isClosed_closure.isCompact
      exact hc1.trans (image_subset_range _ _)
    have hsub : pt ⁻¹' closure (W.side (if b then .left else .right)) ⊆ points U := by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := hc1 hz
      rwa [← OnePoint.coe_injective hwz]
    obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hsub) |>.2 hcc)
    refine ⟨m, n, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
      exact hin x hx ⟨z, closedBall_subset_closedBall hn.le hzx, rfl⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hc1 hz
      exact ⟨w, ⟨⟨w, hw⟩, hm hz, rfl⟩, rfl⟩
  · rintro ⟨m, n, hi, ho⟩
    have hCU : pt '' (Subtype.val '' C m) ⊆ pt '' points U := image_mono (by rintro _ ⟨z, -, rfl⟩; exact z.2)
    refine ⟨hW, hvalid, ?_, ?_, 1 / ((n : ℝ) + 1), by positivity, ?_⟩
    · intro hp
      obtain ⟨z, _, hz⟩ := ho hp
      exact OnePoint.coe_ne_infty z hz
    · exact union_subset (ho.trans hCU) ((P706.side_trace_closure hvalid _).trans (ho.trans hCU))
    · rintro x hx _ ⟨z, hz, rfl⟩
      exact hi ⟨z, closedBall_subset_cthickening hx _ hz, rfl⟩

def HitSys (K C : Set ℂ) (O : Set ST1.Sphere) (S : WallSystem) : Prop :=
  ∃ W s, Occurs S W ∧ P545.Fits K C W s ∧ (W.side s ∩ O).Nonempty

theorem hitSys_meas {K C : Set ℂ} (hK : IsCompact K) (hC : IsCompact C) {O : Set ST1.Sphere} (hO : IsOpen O) :
    MeasurableSet {S | HitSys K C O S} := by
  have he : {S | HitSys K C O S} = ⋃ n : ℕ, ⋃ s : Side,
      {S : WallSystem | S n ≠ none} ∩ {S | P545.Fits K C (selectedWall S n) s ∧ ((selectedWall S n).side s ∩ O).Nonempty} := by
    ext S
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, HitSys]
    constructor
    · rintro ⟨W, s, ⟨n, hn⟩, h⟩
      exact ⟨n, s, by simp [hn], by simpa [selectedWall, hn] using h⟩
    · rintro ⟨n, s, hn, h⟩
      obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
      exact ⟨W, s, ⟨n, hW⟩, by simpa [selectedWall, hW] using h⟩
  have hside (s : Side) : MeasurableSet {W : S10.Wall | (W.side s ∩ O).Nonempty} := by
    have e : {W : S10.Wall | (W.side s ∩ O).Nonempty} = ⋃ n : ℕ, {W : S10.Wall |
        TopologicalSpace.denseSeq Sph n ∈ W.side s} ∩ {_W : S10.Wall | TopologicalSpace.denseSeq Sph n ∈ O} := by
      ext W
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h => ?_, fun ⟨n, h1, h2⟩ => ⟨_, h1, h2⟩⟩
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Sph).exists_mem_open ((P706.side_open_all W s).inter hO) h
      exact ⟨n, hn⟩
    rw [e]
    exact .iUnion fun n => ((measurable_id.prodMk measurable_const) (P207.measurableSet_point_mem_wall_side s)).inter
      (MeasurableSet.const _)
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun s => ?_
  have hon : MeasurableSet {S : WallSystem | S n ≠ none} :=
    (measurable_pi_apply n : Measurable (fun S : WallSystem => S n))
      (IGBlueprint.Lib.N34_2.measurableSet_option_ne_none S10.Wall)
  exact hon.inter ((P208.measurable_selectedWall n) ((P545.measurableSet_fits hK hC s).inter (hside s)))

/-- The event `Hits` is Borel up to a null set, with an explicit Borel version. -/
theorem hits_version (hh : S10.U6_1h) (z : ℂ) (U : Window) {O : Set ST1.Sphere} (hO : IsOpen O) :
    ∃ E : Set AuxiliaryField, MeasurableSet E ∧
      ∀ J, ValidSystem false (walls false J) → (J ∈ E ↔ Hits z U O J) := by
  have hU : LocallyCompactSpace (points U) := (U.isOpen : IsOpen (points U)).locallyCompactSpace
  let C : CompactExhaustion (points U) := default
  refine ⟨{J | ∃ m n : ℕ, HitSys (cthickening (1 / ((n : ℝ) + 1)) {z}) (Subtype.val '' C m) O (walls false J)}, ?_, ?_⟩
  · simp only [ofPred_exists]
    exact .iUnion fun m => .iUnion fun n => ((hh false).1.1)
      (hitSys_meas isCompact_singleton.cthickening ((C.isCompact m).image continuous_subtype_val) hO)
  · intro J hv
    constructor
    · rintro ⟨m, n, W, s, hW, hf, hs⟩
      obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then Side.left else Side.right) = s := by
        cases s
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      refine ⟨W, b, (around_iff isCompact_singleton U C hW (hv.1 W hW).1 b).2 ⟨m, n, by rwa [hb]⟩, ?_⟩
      rwa [wallSide, hb]
    · rintro ⟨W, b, h, hs⟩
      obtain ⟨m, n, hf⟩ := (around_iff isCompact_singleton U C h.1 h.2.1 b).1 h
      exact ⟨m, n, W, _, h.1, hf, hs⟩

/-- Walls in U are the same in two fields with the same local walls. -/
theorem hits_transfer {z : ℂ} {U : Window} {O : Set ST1.Sphere} {J J' : AuxiliaryField}
    (h : ValidSystem false (walls false J)) (h' : ValidSystem false (walls false J'))
    (hl : SameLocalWalls (onSphere U) (walls false J) (walls false J')) (hJ : Hits z U O J) : Hits z U O J' := by
  obtain ⟨W, b, ⟨h1, h2, h3, h4, δ, hδ, h5⟩, h6⟩ := hJ
  obtain ⟨V, hV, hWV⟩ := (P209.loopsFromPortions false U _ _ h h' hl).1 W h1 (subset_union_right.trans h4)
  have hs (s : Side) : W.side s = V.side s := P556.sameWall_sides hWV s
  simp only [wallSide, hs] at h3 h4 h5 h6
  rw [hWV.1] at h4
  exact ⟨V, b, ⟨hV, (h'.1 V hV).1, h3, h4, δ, hδ, h5⟩, h6⟩

/-- An event which is constant under almost every conditional law is read by the conditional probability. -/
theorem read_by_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Kernel X Y} [IsMarkovKernel K] {E : Set Y} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂μ, ∃ c : Prop, ∀ᵐ y ∂K x, (y ∈ E ↔ c)) : ∀ᵐ p ∂μ ⊗ₘ K, (p.2 ∈ E ↔ K p.1 E = 1) := by
  have hm : MeasurableSet {p : X × Y | (p.2 ∈ E ↔ K p.1 E = 1)} :=
    (measurable_snd hE).iff (((K.measurable_coe hE).comp measurable_fst) (measurableSet_singleton 1))
  refine (Measure.ae_compProd_iff hm).2 ?_
  filter_upwards [h] with x ⟨c, hc⟩
  by_cases h0 : c
  · have h1 : ∀ᵐ y ∂K x, y ∈ E := hc.mono fun y hy => hy.2 h0
    filter_upwards [h1] with y hy
    exact ⟨fun _ => (measure_congr (eventuallyEqSet_univ.2 h1)).trans measure_univ, fun _ => hy⟩
  · have h1 : ∀ᵐ y ∂K x, y ∉ E := hc.mono fun y hy h => h0 (hy.1 h)
    have h2 : K x E = 0 := measure_eq_zero_iff_ae_notMem.2 h1
    filter_upwards [h1] with y hy
    simp [hy, h2]

theorem hits_read (h6 : S10.P6_1) (z : ℂ) (U : Window) {O : Set ST1.Sphere} (hO : IsOpen O) :
    ∃ A : Set (LocalAuxiliaryField U), MeasurableSet A ∧ ∀ᵐ J ∂auxiliaryLaw, (Hits z U O J ↔ localField U J ∈ A) := by
  obtain ⟨E, hE, hv⟩ := hits_version h6.2.1 z U hO
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1
  have hu : Measurable (localField U) := P200.Aux.measurable_part U
  have : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  have hg : Measurable fun J : AuxiliaryField => (localField U J, J) := hu.prodMk measurable_id
  have hvalid : ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂exteriorKernel U x, ValidSystem false (walls false J) := by
    have h1 : ∀ᵐ p ∂(auxiliaryLaw.map (localField U)).compProd (exteriorKernel U), ValidSystem false (walls false p.2) := by
      have h2 : ∀ᵐ J ∂((auxiliaryLaw.map (localField U)).compProd (exteriorKernel U)).map Prod.snd,
          ValidSystem false (walls false J) := by
        rw [← hK.2, Measure.map_map measurable_snd hg, show Prod.snd ∘ (fun J => (localField U J, J)) = id from rfl,
          Measure.map_id]
        exact (h6.2.1 false).1.2.2
      exact ae_of_ae_map measurable_snd.aemeasurable h2
    exact Measure.ae_ae_of_ae_compProd h1
  obtain ⟨F, hF⟩ := P220.exists_reference_walls h6.2.2.1 U
  have key : ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∃ c : Prop, ∀ᵐ J ∂exteriorKernel U x, (J ∈ E ↔ c) := by
    filter_upwards [hvalid, hF] with x h1 h2
    refine ⟨∃ J, ValidSystem false (walls false J) ∧ SameLocalWalls (onSphere U) (walls false J) (walls false (F x)) ∧
      Hits z U O J, ?_⟩
    filter_upwards [h1, h2] with J h1 h2
    rw [hv J h1]
    refine ⟨fun h => ⟨J, h1, h2 false, h⟩, fun ⟨J', h3, h4, h5⟩ => ?_⟩
    exact hits_transfer h3 h1 (P220.sameLocalWalls_trans h4 (P220.sameLocalWalls_symm (h2 false))) h5
  have h1 := read_by_kernel hE key
  rw [← hK.2] at h1
  refine ⟨{x | exteriorKernel U x E = 1}, (exteriorKernel U).measurable_coe hE (measurableSet_singleton 1), ?_⟩
  filter_upwards [ae_of_ae_map hg.aemeasurable h1, (h6.2.1 false).1.2.2] with J h2 h3
  exact (hv J h3).symm.trans h2

/-- **WallCode**, from Proposition 6.1. -/
theorem wallCode (h6 : S10.P6_1) : WallCode := by
  intro z n
  choose A hA hr using fun i => hits_read h6 z (win z n) (P1602.ballUnion_open i)
  refine ⟨fun x i => decide (x ∈ A i), measurable_pi_iff.2 fun i => ?_, ?_⟩
  · refine measurable_to_bool ?_
    convert hA i using 1
    ext x
    simp
  filter_upwards [ae_all_iff.2 hr] with J hJ W side hW hout
  funext i
  refine decide_eq_decide.2 (Iff.trans ?_ (hJ i))
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨v, h3, h4⟩ := mem_closure_iff.1 h1 _ (P1602.ballUnion_open i) h2
    exact ⟨W, side, hW, v, h4, h3⟩
  · rintro ⟨W', side', hW', v, h1, h2⟩
    exact ⟨v, hout W' side' hW' (subset_closure h1), h2⟩

end CriticalFK.P1761
#print axioms CriticalFK.P1761.wallCode
