import CriticalFK.P706Walls

/-! P545: to have a whole wall around a compact set in a window is, up to null sets, a Borel property of the auxiliary
field; and almost surely it happens in some ball. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P545
open S10

/-- Some whole wall of J goes around K inside U. The real field plays no role. -/
def Walled (K : Set ℂ) (U : Window) (J : AuxiliaryField) : Prop := ∃ wall side, S16.WholeWallAround (0,J) K U wall side

theorem walled_iff (h : PlaneField) (J : AuxiliaryField) (K : Set ℂ) (U : Window) :
    (∃ wall side, S16.WholeWallAround (h,J) K U wall side) ↔ Walled K U J := Iff.rfl

theorem walled_mono {K : Set ℂ} {U V : Window} (h : (points U) ⊆ points V) {J : AuxiliaryField} (hJ : Walled K U J) :
    Walled K V J := by
  obtain ⟨W, s, h1, h2, h3, h4, h5⟩ := hJ
  exact ⟨W, s, h1, h2, h3, h4.trans (image_mono h), h5⟩

/-- Closed side in the compact C, thickened K inside the side. -/
def Fits (K C : Set ℂ) (W : S10.Wall) (s : Side) : Prop := pt '' K ⊆ W.side s ∧ closure (W.side s) ⊆ pt '' C

theorem measurableSet_fits {K C : Set ℂ} (hK : IsCompact K) (hC : IsCompact C) (s : Side) :
    MeasurableSet {W : S10.Wall | Fits K C W s} := by
  have hD : IsClosed (pt '' C) := (hC.image OnePoint.continuous_coe).isClosed
  have he : {W : S10.Wall | closure (W.side s) ⊆ pt '' C} = ⋂ n : ℕ, {W : S10.Wall |
      TopologicalSpace.denseSeq Sph n ∈ W.side s}ᶜ ∪ {_W : S10.Wall | TopologicalSpace.denseSeq Sph n ∈ pt '' C} := by
    ext W
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or]
    refine ⟨fun h n hn => h (subset_closure hn), fun h => hD.closure_subset_iff.2 fun x hx => ?_⟩
    by_contra hnx
    obtain ⟨n, hn, hnk⟩ := (TopologicalSpace.denseRange_denseSeq Sph).exists_mem_open
      ((P706.side_open_all W s).inter hD.isOpen_compl) ⟨x, hx, hnx⟩
    exact hnk (h n hn)
  have hm : MeasurableSet {W : S10.Wall | closure (W.side s) ⊆ pt '' C} := by
    rw [he]
    exact MeasurableSet.iInter fun n =>
      ((measurable_id.prodMk measurable_const) (P207.measurableSet_point_mem_wall_side s)).compl.union
        (MeasurableSet.const _)
  have hi : MeasurableSet {W : S10.Wall | pt '' K ⊆ W.side s} := by
    convert P206.measurableSet_side hK s using 1
    ext W
    change (pt '' K ⊆ W.side s) ↔ (K ⊆ points (sideWindow W s))
    rw [P206.points_side]
    exact image_subset_iff
  exact hi.inter hm

def Covered (K C : Set ℂ) (S : WallSystem) : Prop := ∃ W s, Occurs S W ∧ Fits K C W s

theorem measurableSet_covered {K C : Set ℂ} (hK : IsCompact K) (hC : IsCompact C) :
    MeasurableSet {S | Covered K C S} := by
  have he : {S | Covered K C S} = ⋃ n : ℕ, ⋃ s : Side,
      {S : WallSystem | S n ≠ none} ∩ {S | Fits K C (selectedWall S n) s} := by
    ext S
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Covered]
    constructor
    · rintro ⟨W, s, ⟨n, hn⟩, h⟩
      exact ⟨n, s, by simp [hn], by simpa [selectedWall, hn] using h⟩
    · rintro ⟨n, s, hn, h⟩
      obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
      exact ⟨W, s, ⟨n, hW⟩, by simpa [selectedWall, hW] using h⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun s => ?_
  have hon : MeasurableSet {S : WallSystem | S n ≠ none} :=
    (measurable_pi_apply n : Measurable (fun S : WallSystem => S n))
      (IGBlueprint.Lib.N34_2.measurableSet_option_ne_none S10.Wall)
  exact hon.inter ((P208.measurable_selectedWall n) (measurableSet_fits hK hC s))

/-- For a valid system of walls: whole wall in U around K = thickened K in a side whose closure is in a compact of U. -/
theorem walled_covered {J : AuxiliaryField} (hv : ValidSystem false (walls false J)) {K : Set ℂ} (hK : IsCompact K)
    (U : Window) (C : CompactExhaustion (points U)) :
    Walled K U J ↔ ∃ m n : ℕ, Covered (cthickening (1 / ((n : ℝ) + 1)) K) (Subtype.val '' C m) (walls false J) := by
  constructor
  · rintro ⟨W, b, hW, hval, hp, hcl, δ, hδ, hin⟩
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
    refine ⟨m, n, W, if b then .left else .right, hW, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
      exact hin x hx ⟨z, closedBall_subset_closedBall hn.le hzx, rfl⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hc1 hz
      exact ⟨w, ⟨⟨w, hw⟩, hm hz, rfl⟩, rfl⟩
  · rintro ⟨m, n, W, s, hW, hi, ho⟩
    have hvalid := (hv.1 W hW).1
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then Side.left else Side.right) = s := by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    have hCU : pt '' (Subtype.val '' C m) ⊆ pt '' points U := image_mono (by rintro _ ⟨z, -, rfl⟩; exact z.2)
    refine ⟨W, b, ?_⟩
    simp only [S16.WholeWallAround, hb]
    refine ⟨hW, hvalid, ?_, ?_, 1 / ((n : ℝ) + 1), by positivity, ?_⟩
    · intro hp
      obtain ⟨z, _, hz⟩ := ho hp
      exact OnePoint.coe_ne_infty z hz
    · exact union_subset (ho.trans hCU) ((P706.side_trace_closure hvalid s).trans (ho.trans hCU))
    · rintro x hx _ ⟨z, hz, rfl⟩
      exact hi ⟨z, closedBall_subset_cthickening hx _ hz, rfl⟩

theorem walled_null (hh : S10.U6_1h) {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    NullMeasurableSet {J | Walled K U J} auxiliaryLaw := by
  have hU : LocallyCompactSpace (points U) := (U.isOpen : IsOpen (points U)).locallyCompactSpace
  let C : CompactExhaustion (points U) := default
  have hm : MeasurableSet {J : AuxiliaryField | ∃ m n : ℕ,
      Covered (cthickening (1 / ((n : ℝ) + 1)) K) (Subtype.val '' C m) (walls false J)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => ((hh false).1.1)
      (measurableSet_covered hK.cthickening ((C.isCompact m).image continuous_subtype_val))
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [(hh false).1.2.2] with J hv
  exact propext (walled_covered hv hK U C).symm

def ballWindow (n : ℕ) : Window := ⟨ball (0 : ℂ) n,isOpen_ball⟩

theorem walled_some (he : I01.WholeWallExhaustion) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ J ∂auxiliaryLaw, ∃ n, Walled K (ballWindow n) J := by
  have h := he 0 K hK.isBounded
  refine ae_iff.2 (le_antisymm (ge_of_tendsto' h fun n => measure_mono fun J hJ => ?_) zero_le)
  exact fun h => hJ ⟨n, h⟩

end CriticalFK.P545
