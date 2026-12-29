import CriticalFK.P1194Trace
import CriticalFK.P1064Plan
import CriticalFK.P38BoundaryHeight
import CriticalFK.P38NodeDomains
import CriticalFK.P38S43Readout

/-! P1194: inner traces of all cells of the nested tree, in all charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical
namespace CriticalFK.P1194
open P38 MoT.S05M2 QuantumZipper.CA

theorem cayleyInv_conformal : IsConformalBijection cayleyInv (points dWin) (points hWin) := by
  rw [P205.points_dWin]
  exact ⟨fun w hw => (differentiableAt_cayleyInv (by
    intro h
    rw [h] at hw
    simp [D] at hw)).differentiableWithinAt, Lib.HydroBdry.bijOn_cayleyInv⟩

/-- The event of the disc field, read from the half plane. -/
def HalfEvent (c : ℝ) (k : HField) : Prop :=
  Event c (pullAdd dWin cayleyInv (fun _ => 0) k)

theorem measurable_halfEvent : MeasurableSet {p : ℝ × HField | HalfEvent p.1 p.2} := by
  have hm : Measurable fun k : HField => pullAdd dWin cayleyInv (fun _ => 0) k := by
    simp only [pullAdd_zero_eq_distPullback cayleyInv_conformal]
    exact measurable_distPullback _
  exact (measurable_fst.prodMk (hm.comp measurable_snd)) measurable_event

/-- The good event of a cell, in the measurable charts at the rational points. -/
def CellEvent (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ n : ℕ, Disky U (S10.rationalPoint n) →
    HalfEvent c (pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0) k)

theorem measurableLocal_cellEvent : MeasurableLocalProperty CellEvent := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hn (n : ℕ) : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V ∧
      (Disky p.1 (S10.rationalPoint n) →
        HalfEvent p.2.1 (pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2)))} := by
    let z := S10.rationalPoint n
    let E : Set (Window × ℝ × Fld V) := {p | p.1 ≤ V ∧ Disky p.1 z}
    have hE : MeasurableSet E := hle.inter ((measurable_fst.prodMk measurable_const) meas_disky)
    let F (p : E) : ChartDomain V z × Fld V := (⟨p.val.1, p.property⟩, p.val.2.2)
    have hF : Measurable F :=
      (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd.snd
    have hB : MeasurableSet {p : E |
        HalfEvent p.val.2.1 (pullAdd hWin (boundaryChart p.val.1 z) (fun _ => 0) p.val.2.2)} :=
      (measurable_subtype_coe.snd.fst.prodMk
        ((measurable_boundaryChart_pull V z).comp hF)) measurable_halfEvent
    convert hle.diff (hE.subtype_image hB.compl) using 1
    ext p
    constructor
    · rintro ⟨hp, ha⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, he⟩
      subst p
      apply hq
      simp only [mem_ofPred_eq]
      rw [← boundaryChart_pull_restrict q.property.1 q.property.2]
      exact ha q.property.2
    · rintro ⟨hp, ha⟩
      refine ⟨hp, fun hd => ?_⟩
      rw [boundaryChart_pull_restrict hp hd]
      by_contra hb
      exact ha ⟨⟨p, hp, hd⟩, hb, rfl⟩
  have he : {p : Window × ℝ × Fld V |
      p.1 ≤ V ∧ CellEvent p.1 p.2.1 (restrictField p.1 p.2.2)} =
      ⋂ n : ℕ, {p | p.1 ≤ V ∧ (Disky p.1 (S10.rationalPoint n) →
        HalfEvent p.2.1 (pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2)))} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, CellEvent]
    exact ⟨fun hp n => ⟨hp.1, hp.2 n⟩, fun hp => ⟨(hp 0).1, fun n => (hp n).2⟩⟩
  rw [he]
  exact MeasurableSet.iInter hn

/-- The disc chart of a bounded disc. -/
theorem discChart_conformal {U : Window} (hU : S43.BoundedDisk U) {z : ℂ} (hz : z ∈ points U) :
    IsConformalBijection (boundaryChart U z ∘ cayleyInv) (points dWin) (points U) :=
  have hf := boundaryChart_disk hU hz
  ⟨hf.1.comp cayleyInv_conformal.1 cayleyInv_conformal.2.mapsTo,
    hf.2.comp cayleyInv_conformal.2⟩

theorem pull_disc {U : Window} (hU : S43.BoundedDisk U) {z : ℂ} (hz : z ∈ points U) (k : Fld U) :
    pullAdd dWin cayleyInv (fun _ => 0) (pullAdd hWin (boundaryChart U z) (fun _ => 0) k) =
      distPullback (discChart_conformal hU hz) k := by
  have hf := boundaryChart_disk hU hz
  have hc := cayleyInv_conformal
  rw [Lib.N4_6FieldCompose.pullAdd_comp hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const
    hc.1 hc.2.injOn hc.2.mapsTo continuousOn_const,
    ← pullAdd_zero_eq_distPullback (discChart_conformal hU hz)]
  simp only [zero_add]

theorem ae_cellEvent {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), CellEvent U c k := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hz : Disky U (S10.rationalPoint n)
  · have hf := discChart_conformal hU hz.1
    have ha := ae_event c
    rw [← gff_map_distPullback_const Lib.N31_1Fin.dwin_adm
      (P202.admissible_of_dirichlet (Or.inl hU)) hf c] at ha
    filter_upwards [ae_of_ae_map (measurable_distPullback hf).aemeasurable ha] with k hk _
    unfold HalfEvent
    rw [pull_disc hU hz.1]
    exact hk
  · exact Eventually.of_forall fun _ hk => (hz hk).elim

theorem nodeState_le (U : Window) (c : ℝ) (h : Fld U) : ∀ s, (nodeState U c h s).1 ≤ U
  | [] => le_rfl
  | _ :: s => (P202.cell_le' _ _ _).trans (nodeState_le U c h s)

/-- **Inner traces**: every cell of the nested tree carries its height in all charts. -/
theorem Gap1_of : CriticalFK.P1064.Gap1 := by
  intro hF U hU c
  filter_upwards [ae_all_node_properties hF.1 measurableLocal_cellEvent
    (fun _ hV c => ae_cellEvent hV c) hU c,
    s43_ae_node_boundedDisk hF hU c]
    with h h1 h2 s _ hs f hf _
  rw [s43_activeNode] at hs
  rw [s43_nodeState] at hf ⊢
  have hB := h2 s hs
  have hne : (points (nodeState U c h s).1).Nonempty := by
    obtain ⟨z, hz⟩ := hf.1.2.1.2.nonempty
    obtain ⟨w, hw, -⟩ := hz
    exact ⟨w, hw⟩
  obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open
    (nodeState U c h s).1.isOpen hne
  have h3 := h1 s hs n (boundedDisk_disky hB hn)
  unfold HalfEvent at h3
  rw [pull_disc hB hn] at h3
  exact full_trace (nodeState_le U c h s) h (discChart_conformal hB hn) h3 hf

#print axioms Gap1_of

end CriticalFK.P1194
