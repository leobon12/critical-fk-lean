import CriticalFK.P1371Chart
import CriticalFK.P1317Plan

/-! P1371: the selected child cell of an experiment, its own record `d.child` and the union
record satisfy the hypotheses `CellData` of the comparison. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1371
open S10 P801 P1018 P1065 P1246 P1317
open P1074 (ScalarLawOn)

/-- The variance in an open set with a clopen part `S` is the one of the part, for tests
supported there; `V` cuts both. -/
theorem green_cell {O S V : Window} (hSO : S ≤ O) (ho : IsOpen (points O \ points S))
    {Y : S10.Wall} (hY : Y.Valid) {u : Side} (eS : S = sideWindow Y u) (φ : PlaneTest)
    (hφ : tsupport φ ⊆ points S) (t : ℝ) :
    greenCov (points (O ⊓ V)) (t • φ : PlaneTest) (t • φ : PlaneTest) =
      t ^ 2 * greenCov (points (S ⊓ V)) φ φ := by
  have hs : tsupport (t • φ : PlaneTest) ⊆ points S := by
    have h0 : Function.support (t • φ : PlaneTest) ⊆ Function.support φ := fun z hz h => hz (by
      show t * φ z = 0
      rw [h, mul_zero])
    exact (closure_mono h0).trans hφ
  have h1 : IsOpen (points (O ⊓ V) \ points S) := by
    have e : points (O ⊓ V) \ points S = (points O \ points S) ∩ points V := by
      ext z
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [e]; exact ho.inter V.isOpen
  have e : points (O ⊓ V) ∩ points S = points (S ⊓ V) := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hSO h.1, h.2⟩, h.1⟩⟩
  have h2 : greenCov (points (O ⊓ V)) (t • φ : PlaneTest) (t • φ : PlaneTest) =
      greenCov (points (O ⊓ V) ∩ points S) (t • φ : PlaneTest) (t • φ : PlaneTest) :=
    Lib.N21_2.greenCov_clopen_inter (O ⊓ V).isOpen S.isOpen h1 _ _ hs hs
  rw [h2, e]
  exact P1209.green_sq hY u (inf_le_left.trans eS.le) φ (eS ▸ hφ) t

/-- One test of a full record on an event where the variance is known. -/
theorem scalar_local {Ω : Type} {ℬ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G C : Set Ω} {h g : Ω → PlaneField} {O : Ω → Window}
    (hr : FullRecordOn ℬ P ⊤ G h g O) (hCG : C ⊆ G) (φ : PlaneTest) {m q : Ω → ℝ}
    (hq : ∀ᵐ ω ∂P, ω ∈ C → g ω φ = m ω ∧ ∀ t : ℝ,
      greenCov (points (O ω)) (t • φ : PlaneTest) (t • φ : PlaneTest) = t ^ 2 * q ω) :
    ScalarLawOn ℬ P C (fun ω => h ω φ) m q := by
  intro E hE hEC t
  have e1 : ∀ T : PlaneField, T (t • φ) = t * T φ := fun T => by rw [map_smul]; rfl
  have h1 := hr.cond E hE (hEC.trans hCG) (t • φ)
  simp only [e1] at h1
  rw [h1]
  refine setIntegral_congr_ae (hr.le _ hE) ?_
  filter_upwards [hq] with ω hq hω
  obtain ⟨a, b⟩ := hq (hEC hω)
  rw [a, b]

variable {d : Overlap} {P : Measure d.Ω}

/-- The base point lies in some child cell. -/
def Hit (d : Overlap) (i : ℕ) : Set d.Ω := {ω | rationalPoint i ∈ points (d.childOpen ω)}

/-- On `Hit` the selected window is a physical child side with its height. -/
theorem ae_pick (hb : IsBase d P) (i : ℕ) : ∀ᵐ ω ∂P, ω ∈ Hit d i → ∃ n X u,
    ChildAt (d.system ω) (d.wall ω) d.side n X u ∧ X.Valid ∧
      selectedCell d i ω = sideWindow X u ∧ selectedHeight d i ω = d.heights ω n := by
  filter_upwards [hb.valid, hb.layer, selectedCell_eq hb, selectedHeight_eq hb]
    with ω hv hl h1 h2 hω
  have hω' : rationalPoint i ∈ points (d.childOpen ω) := hω
  rw [hl.1, P1211.points_child hv.1] at hω'
  obtain ⟨n, X, u, hX, hz⟩ := hω'
  exact ⟨n, X, u, hX, (hv.1.1 X ⟨n, hX.1⟩).1, h1 n X u hX i hz, h2 n X u hX i hz⟩

theorem cell_le (d : Overlap) (i : ℕ) (ω : d.Ω) : selectedCell d i ω ≤ d.childOpen ω :=
  connectedComponentIn_subset _ _

theorem cell_clopen (d : Overlap) (i : ℕ) (ω : d.Ω) :
    IsOpen (points (d.childOpen ω) \ points (selectedCell d i ω)) :=
  P202.isOpen_sdiff_component (d.childOpen ω).isOpen _

/-- The field in the selected cell, given the child record. -/
theorem law_own (hb : IsBase d P) (i : ℕ) (φ : PlaneTest) :
    P1209.SLaw d P d.child (Hit d i ∩ {ω | tsupport φ ⊆ points (selectedCell d i ω)})
      (fun ω => d.K ω φ) (fun ω => selectedHeight d i ω * mass φ)
      (fun ω => greenCov (points (selectedCell d i ω)) φ φ) := by
  have hf := hb.full_child
  have hr : FullRecordOn d.child P ⊤ univ d.K d.childMean d.childOpen :=
    ⟨hf.le, hf.hm, hf.gm, hf.om, MeasurableSet.univ, hf.sub.mono fun _ h _ => h,
      fun E hE _ φ => hf.cond E hE φ⟩
  refine scalar_local hr (subset_univ _) φ ?_
  filter_upwards [ae_pick hb i, hb.valid, hb.mean] with ω hp hv hm hω
  obtain ⟨n, X, u, hX, hXv, e1, e2⟩ := hp hω.1
  have hs : tsupport φ ⊆ points (sideWindow X u) := e1 ▸ hω.2
  have hsU : tsupport φ ⊆ points (d.U ω) := fun z hz => by
    have h := hs hz
    rw [P206.points_side] at h
    change z ∈ points (sideWindow (d.wall ω) d.side)
    rw [P206.points_side]
    exact hX.2.2 h
  refine ⟨?_, fun t => ?_⟩
  · rw [(hm φ hsU).2, e2, mass, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have h := hs hz
      rw [P206.points_side] at h
      show childValue _ _ _ _ _ z * φ z = _
      rw [P1211.value_cell hv.1 hv.2 hX h]
    · show _ * φ z = _ * φ z
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · have h := green_cell (V := ⊤) (cell_le d i ω) (cell_clopen d i ω) hXv e1 φ hω.2 t
    rwa [inf_top_eq, inf_top_eq] at h

variable {ℛ 𝒰 : MeasurableSpace d.Ω} {g g' : d.Ω → PlaneField} {v v' : d.Ω → ℂ → ℝ}

/-- The field in the selected cell cut by the other side, given the union record. -/
theorem law_joint (hb : IsBase d P) (hu : IsUnion d P ℛ 𝒰 g' v') (i : ℕ) (φ : PlaneTest) :
    P1209.SLaw d P 𝒰 ((d.G ∩ Hit d i) ∩
        {ω | tsupport φ ⊆ points (selectedCell d i ω ⊓ sideWindow (d.other ω) d.oside)})
      (fun ω => d.K ω φ) (fun ω => g' ω φ)
      (fun ω => greenCov
        (points (selectedCell d i ω ⊓ sideWindow (d.other ω) d.oside)) φ φ) := by
  refine scalar_local hu.full (fun _ h => h.1.1) φ ?_
  filter_upwards [ae_pick hb i] with ω hp hω
  obtain ⟨n, X, u, hX, hXv, e1, e2⟩ := hp hω.1.2
  exact ⟨rfl, fun t => green_cell (cell_le d i ω) (cell_clopen d i ω) hXv e1 φ
    (hω.2.trans fun _ h => h.1) t⟩

/-- **The data of the selected child cell.** -/
theorem cell_data (hm : IsMeeting d P ℛ g v) (hu : IsUnion d P ℛ 𝒰 g' v') (i : ℕ) :
    @CellData d.Ω d.child 𝒰 d.mΩ P (selectedCell d i) d.other d.oside (Hit d i) (d.G ∩ Hit d i)
      (fun φ ω => d.K ω φ) (fun φ ω => g' ω φ) (selectedHeight d i) v'
      (fun p => P1187.value (g' p.1) p.2) := by
  have hb := hm.isBase
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hle : 𝒰 ≤ d.mΩ := @FullRecordOn.le _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hK : Measurable[d.mΩ] d.K := @FullRecordOn.hm _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hg : Measurable[𝒰] g' := @FullRecordOn.gm _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hG : MeasurableSet[𝒰] d.G := @FullRecordOn.success _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hO : Measurable[d.child] d.childOpen :=
    @FullRecord.om _ d.child d.mΩ _ _ _ _ _ hb.full_child
  have hA : MeasurableSet[d.child] (Hit d i) := hO (P201.meas_mem (rationalPoint i))
  have hsub : ∀ ω, selectedCell d i ω ⊓ sideWindow (d.other ω) d.oside ≤
      d.childOpen ω ⊓ d.V ω := fun ω => inf_le_inf_right _ (cell_le d i ω)
  refine @CellData.mk d.Ω d.child 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ hu.child_le hle
    (selectedCell_measurable hb i) (hm.measurable_other.mono hu.record_le le_rfl) hA
    (@MeasurableSet.inter _ 𝒰 _ _ hG (hu.child_le _ hA)) inter_subset_right ?_
    (hm.valid.mono fun _ h hω => h hω.1) (selectedHeight_measurable hb i)
    (fun φ => (e φ).comp hK) (fun φ => (e φ).comp hg)
    (@P1187.measurable_value d.Ω d.mΩ ⊤ g' (hg.mono hle le_rfl))
    (law_own hb i) (law_joint hb hu i) ?_
  · filter_upwards [ae_pick hb i] with ω h hω
    obtain ⟨n, X, u, -, hX, hS, -⟩ := h hω
    exact ⟨X, u, hX, hS⟩
  · filter_upwards [hu.mean] with ω h hω
    obtain ⟨h1, h2⟩ := h hω.1
    exact ⟨fun z hz => h1 z (hsub ω hz), fun φ hφ => h2 φ (hφ.trans (hsub ω)),
      fun z hz => P1187.value_eq le_top h1 h2 (hsub ω hz)⟩

end CriticalFK.P1371
