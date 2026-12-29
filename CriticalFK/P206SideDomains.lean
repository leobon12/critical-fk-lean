import CriticalFK.P205Left
import CriticalFK.P202Dirichlet

/-! Both side domains in the conditional collar estimate. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10

theorem isOpen_right (W : S10.Wall) : IsOpen W.right := by
  refine isOpen_iff_forall_mem_open.mpr fun z hz =>
    ⟨connectedComponentIn W.loop.traceᶜ z, ?_,
      (P170.trace_isClosed W.loop).isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn hz.1⟩
  intro w hw
  refine ⟨connectedComponentIn_subset _ _ hw, fun h => hz.2 ?_⟩
  change z ∈ connectedComponentIn W.loop.traceᶜ W.leftPoint
  rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hz.1

theorem points_side (W : S10.Wall) (s : Side) :
    points (sideWindow W s) = pt ⁻¹' W.side s := by
  have ho : IsOpen (W.side s) := by
    cases s
    · exact P205.isOpen_left W
    · exact isOpen_right W
  exact (ho.preimage OnePoint.continuous_coe).interior_eq

theorem measurableSet_left_point (z : ℂ) :
    MeasurableSet {W : S10.Wall | pt z ∈ W.left} := by
  let := P12.loop_secondCountable
  exact (measurable_wallCode.fst.prodMk
    (measurable_wallCode.snd.fst.prodMk measurable_const))
      P205.isOpen_component.measurableSet

theorem measurableSet_right {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {W : S10.Wall | K ⊆ points (sideWindow W .right)} := by
  obtain ⟨D, hDc, hDK, hKD⟩ := TopologicalSpace.exists_countable_dense_subset K
  have hmiss : MeasurableSet {W : S10.Wall | Disjoint W.loop.trace (pt '' K)} := by
    let := P12.loop_secondCountable
    exact measurable_wallCode.fst
      (P170.isOpen_miss (hK.image OnePoint.continuous_coe)).measurableSet
  have hn : MeasurableSet {W : S10.Wall | ∀ z ∈ D, pt z ∉ W.left} := by
    simp only [setOf_forall]
    exact MeasurableSet.biInter hDc fun z _ => (measurableSet_left_point z).compl
  convert hmiss.inter hn using 1
  ext W
  rw [mem_ofPred, points_side]
  change (∀ z ∈ K, pt z ∈ W.loop.traceᶜ \ W.left) ↔
    Disjoint W.loop.trace (pt '' K) ∧ ∀ z ∈ D, pt z ∉ W.left
  constructor
  · intro h
    exact ⟨disjoint_right.mpr (fun _ ⟨z, hz, he⟩ => he ▸ (h z hz).1),
      fun z hz => (h z (hDK hz)).2⟩
  · rintro ⟨hm, hd⟩ z hz
    refine ⟨disjoint_right.mp hm ⟨z, hz, rfl⟩, ?_⟩
    have hs : D ⊆ (pt ⁻¹' W.left)ᶜ := hd
    have hclosed := ((P205.isOpen_left W).preimage OnePoint.continuous_coe).isClosed_compl
    exact (hclosed.closure_subset_iff.mpr hs) (hKD hz)

theorem measurableSet_side {K : Set ℂ} (hK : IsCompact K) (s : Side) :
    MeasurableSet {W : S10.Wall | K ⊆ points (sideWindow W s)} := by
  cases s
  · exact P205.measurableSet_left hK
  · exact measurableSet_right hK

theorem measurable_green_side (s : Side) (φ ψ : ℂ → ℝ) :
    Measurable fun W : S10.Wall => greenCov (points (sideWindow W s)) φ ψ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun W => (sideWindow W s).isOpen)
    (fun _ hK => measurableSet_side hK s) φ ψ

theorem side_admissible {W : S10.Wall} (hW : W.Valid) (s : Side) :
    LQGMetric.ZBAdmissible (sideWindow W s) := by
  have hc := (P205.sideChart_spec hW s).1.1
  apply P202.admissible_of_uniformization hc
  · rintro _ ⟨z, hz, rfl⟩
    exact (points_side W s).subset hz
  · rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz

end CriticalFK.P206
