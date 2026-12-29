import CriticalFK.P25NbC
import CriticalFK.P202Measurable

/-! P25, Jordan cells: the event that the final cell of a point touches a closed part of the boundary,
on the tree and on the layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- Neighbourhoods which decide whether a closure meets a closed set. -/
theorem exists_nhd {J : Set Sph} (hJ : IsClosed J) : ∃ O : ℕ → Set Sph, (∀ n, IsOpen (O n)) ∧
    ∀ X : Set Sph, (closure X ∩ J).Nonempty ↔ ∀ n, (X ∩ O n).Nonempty := by
  have i0 : MetrizableSpace Sph := inferInstance
  letI : MetricSpace Sph := metrizableSpaceMetric Sph
  refine ⟨fun n => thickening (1 / ((n : ℝ) + 1)) J, fun n => isOpen_thickening, fun X => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, hy, hyJ⟩ n
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hy (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, mem_thickening_iff.2 ⟨y, hyJ, by rw [dist_comm]; exact hd⟩⟩
  · by_contra hn
    have h1 : J ⊆ (closure X)ᶜ := fun y hy hy' => hn ⟨y, hy', hy⟩
    obtain ⟨δ, hδ, h2⟩ := hJ.isCompact.exists_thickening_subset_open isClosed_closure.isOpen_compl h1
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hδ
    obtain ⟨x, hx, hx'⟩ := h n
    exact h2 (thickening_mono hn'.le J hx') (subset_closure hx)

/-- The final cell of `w` touches `J`. -/
def Tr.ts (T : Tr) (A : Set Nd) (J : Set Sph) (w : ℂ) : Set Om :=
  {ω | ∃ ν, T.bd A ω ν ∧ w ∈ V (T.ch ν ω) ∧ (closure (T.cs ν ω) ∩ J).Nonempty}

theorem Tr.ts_mono {T : Tr} {A : Set Nd} {J J' : Set Sph} (h : J ⊆ J') (w : ℂ) : T.ts A J w ⊆ T.ts A J' w :=
  fun _ ⟨ν, h1, h2, y, h3, h4⟩ => ⟨ν, h1, h2, y, h3, h h4⟩

section Meas
variable {T : Tr} {B : ℝ}

theorem Tr.Ok.meas_inV (h : T.Ok B) (ν : Nd) (w : ℂ) : MeasurableSet {ω | w ∈ V (T.ch ν ω)} :=
  (measurable_id.prodMk measurable_const)
    (meas_image (h.gd ν) (h.mch ν) QuantumZipper.isOpen_H.measurableSet subset_rfl)

theorem Tr.Ok.meas_bd (h : T.Ok B) (A : Set Nd) (ν : Nd) : MeasurableSet {ω | T.bd A ω ν} :=
  (MeasurableSet.const _).inter (h.mex ν)

/-- The closure of a cell meets a closed set: a measurable event. -/
theorem Tr.Ok.meas_cl (h : T.Ok B) (ν : Nd) {J : Set Sph} (hJ : IsClosed J) :
    MeasurableSet {ω | (closure (T.cs ν ω) ∩ J).Nonempty} := by
  obtain ⟨O, hO, hOJ⟩ := exists_nhd hJ
  have hne : Nonempty H := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩⟩
  have e : {ω | (closure (T.cs ν ω) ∩ J).Nonempty} =
      ⋂ n, ⋃ k, {ω | T.ch ν ω (IGBlueprint.pt (denseSeq H k : H)) ∈ O n} := by
    ext ω
    simp only [mem_ofPred_eq, hOJ, mem_iInter, mem_iUnion]
    refine forall_congr' fun n => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h1⟩
      have hc : Continuous fun z : H => T.ch ν ω (IGBlueprint.pt z) := by
        have h2 := (h.gd ν ω).cont.mono subset_closure
        exact h2.comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val)
          fun z => ⟨z, z.2, rfl⟩
      obtain ⟨k, hy⟩ := (denseRange_denseSeq H).exists_mem_open ((hO n).preimage hc) ⟨⟨z, hz⟩, h1⟩
      exact ⟨k, hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, ⟨_, ⟨_, (denseSeq H k).2, rfl⟩, rfl⟩, hk⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    (h.mch ν _ (denseSeq H k).2) (hO n).measurableSet

theorem Tr.Ok.meas_ts (h : T.Ok B) (A : Set Nd) {J : Set Sph} (hJ : IsClosed J) (w : ℂ) :
    MeasurableSet (T.ts A J w) := by
  have e : T.ts A J w = ⋃ ν, ({ω | T.bd A ω ν} ∩ ({ω | w ∈ V (T.ch ν ω)} ∩
      {ω | (closure (T.cs ν ω) ∩ J).Nonempty})) := by
    ext ω; simp only [Tr.ts, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun ν => (h.meas_bd A ν).inter ((h.meas_inV ν w).inter (h.meas_cl ν hJ))

end Meas

/-- The layers for which the cell of `u`, seen in the half-plane, touches `J`. -/
def BL (U : Window) (φ : ℂ → ℂ) (J : Set Sph) (u : ℂ) : Set Layer :=
  {A | ∃ i, u ∈ points (cell U A i) ∧
    (closure (IGBlueprint.pt '' (ig φ '' points (cell U A i))) ∩ J).Nonempty}

theorem BL_congr {U : Window} {φ : ℂ → ℂ} {J : Set Sph} {u : ℂ} {A A' : Layer} (h : A.trace = A'.trace) :
    A ∈ BL U φ J u ↔ A' ∈ BL U φ J u := by
  unfold BL
  simp only [mem_ofPred_eq, (cell_congr h _).2]

section Lay
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem meas_BL {J : Set Sph} (hJ : IsClosed J) (u : ℂ) : MeasurableSet (BL U φ J u) := by
  obtain ⟨O, hO, hOJ⟩ := exists_nhd hJ
  have hm : ∀ i z, MeasurableSet {A : Layer | z ∈ points (cell U A i)} := fun i z => by
    have h : Measurable fun A : Layer => (((U, A), z) : (Window × Layer) × ℂ) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    exact h (P202.measurableSet_mem_cell i)
  have e : BL U φ J u = ⋃ i, ({A | u ∈ points (cell U A i)} ∩ ⋂ n, ⋃ k,
      ({A | rationalPoint k ∈ points (cell U A i)} ∩ {_A | IGBlueprint.pt (ig φ (rationalPoint k)) ∈ O n})) := by
    ext A
    simp only [BL, mem_ofPred_eq, hOJ, mem_iUnion, mem_inter_iff, mem_iInter]
    refine exists_congr fun i => and_congr_right fun _ => forall_congr' fun n => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h1⟩
      have hsub : points (cell U A i) ⊆ points U := by
        by_cases hi : CellIndex U A i
        · rw [P202.points_cell hi]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
        · exact fun y hy => absurd (P202.index_of_mem hy) hi
      have hc : ContinuousOn (fun y => IGBlueprint.pt (ig φ y)) (points (cell U A i)) :=
        OnePoint.continuous_coe.comp_continuousOn ((ig_diff hφ).continuousOn.mono hsub)
      have ho := hc.isOpen_inter_preimage (cell U A i).isOpen (hO n)
      obtain ⟨k, hy⟩ := P202.denseRange_rationalPoint.exists_mem_open ho ⟨x, hx, h1⟩
      exact ⟨k, hy⟩
    · rintro ⟨k, hk, hk'⟩
      exact ⟨_, ⟨_, ⟨_, hk, rfl⟩, rfl⟩, hk'⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (hm i u).inter (MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun k => (hm i _).inter (MeasurableSet.const _))

/-- **The event on the layer is the event on the tree.** -/
theorem mem_BL {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ω : Om) (c : ℝ) (J : Set Sph) {w : ℂ} (hw : w ∈ H) :
    mkL U φ c (T.rg A ω) (T.vf A ω) ∈ BL U φ J (φ w) ↔ ω ∈ T.ts A J w := by
  have hD := h.rg_open A ω
  have hDH := h.rg_sub A ω
  have hV := fun ν => (h.gd ν ω).V_sub
  have hii : ∀ ν, ig φ '' (φ '' V (T.ch ν ω)) = V (T.ch ν ω) := fun ν => by
    rw [image_image]
    exact (image_congr fun x hx => ig_left hφ (hV ν hx)).trans (image_id' _)
  have hback : ∀ ν, φ w ∈ φ '' V (T.ch ν ω) → w ∈ V (T.ch ν ω) := by
    rintro ν ⟨x, hx, e⟩
    exact hφ.2.injOn (hV ν hx) hw e ▸ hx
  constructor
  · rintro ⟨i, hi, hc⟩
    obtain ⟨ν, hν, e, -⟩ := layer_cell hφ h A ω c (P202.index_of_mem hi)
    rw [e] at hi hc
    rw [hii ν, ← h.cs_eq] at hc
    exact ⟨ν, hν, hback ν hi, hc⟩
  · rintro ⟨ν, hν, hz, hc⟩
    have h1 : φ w ∈ points U \ (mkL U φ c (T.rg A ω) (T.vf A ω)).trace := by
      rw [mkL_off hφ hD hDH]; exact ⟨w, mem_iUnion₂.2 ⟨ν, hν, hz⟩, rfl⟩
    obtain ⟨i, hi⟩ := P202.exists_cell h1
    obtain ⟨ν', hν', e, -⟩ := layer_cell hφ h A ω c (P202.index_of_mem hi)
    have hi' := hi
    rw [e] at hi'
    obtain rfl := h.bd_eq hν' hν (hback ν' hi') hz
    exact ⟨i, hi, by rw [e, hii ν', ← h.cs_eq]; exact hc⟩

end Lay
end CriticalFK.P25
