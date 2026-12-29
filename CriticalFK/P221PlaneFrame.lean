import CriticalFK.P221PlaneMeas
import CriticalFK.P223Sweep
import CriticalFK.P201Loops

/-! Closed Gaussian input for the geometry used in the all-side cell lemmas.
The full-layer trace bounds are tested on a countable basis, also in exterior
Dirichlet windows. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

theorem sub_closed_iff_basis {A B : Set ℂ} (hB : IsClosed B) :
    A ⊆ B ↔ ∀ n, (A ∩ points (P201.bl n)).Nonempty →
      (B ∩ points (P201.bl n)).Nonempty := by
  constructor
  · rintro h n ⟨z, hz, hn⟩
    exact ⟨z, h hz, hn⟩
  · intro h z hz
    by_contra hn
    obtain ⟨n, hzn, hsub⟩ := P201.exists_bl hB.isOpen_compl hn
    obtain ⟨w, hwB, hwn⟩ := h n ⟨z, hz, hzn⟩
    exact hsub hwn hwB

theorem measurableSet_traceBounds :
    MeasurableSet {x : Window × Layer | TraceBounds x.1 x.2} := by
  have he : {x : Window × Layer | TraceBounds x.1 x.2} =
      (⋂ n : ℕ, {x | (frontier (points x.1) ∩ points (P201.bl n)).Nonempty →
        (x.2.trace ∩ points (P201.bl n)).Nonempty}) ∩
      ⋂ n : ℕ, {x | (x.2.trace ∩ points (P201.bl n)).Nonempty →
        (points x.1 ∩ points (P201.bl n)).Nonempty} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have h : TraceBounds x.1 x.2 ↔
        frontier (points x.1) ⊆ x.2.trace ∧ x.2.trace ⊆ closure (points x.1) :=
      ⟨fun h => ⟨h.frontier, h.closure⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [h, sub_closed_iff_basis (B := x.2.trace) x.2.closed.isClosed,
      sub_closed_iff_basis isClosed_closure]
    simp only [points, closure_inter_open_nonempty_iff (P201.bl _).isOpen]
  rw [he]
  exact (MeasurableSet.iInter fun n => P212.meas_imp
    (measurable_fst (P223.measurable_frontier_hit (P201.bl n).isOpen))
    (measurable_snd (P202.measurable_layer_hit (P201.bl n).isOpen))).inter
    (.iInter fun n => P212.meas_imp
      (measurable_snd (P202.measurable_layer_hit (P201.bl n).isOpen))
      (measurable_fst (P223.measurable_window_hit (P201.bl n).isOpen)))

theorem traceBounds_ae {V : Window} {c a b : ℝ} {F : Fld V → Layer}
    (hF : TwoValuedMap V c a b F) :
    ∀ᵐ h ∂gffLaw V (fun _ => c), TraceBounds V (F h) :=
  (P212.map_spec hF).1.mono fun _ h => ⟨h.1.1, h.1.2.1⟩

theorem scalar_full_bounds_meas (hs : TwoValuedFamilySpec twoValuedFamily) :
    ScalarPropertyMeas (fun E m h => TraceBounds E (fullLayer E m h)) := by
  intro U
  let f : Window × ℝ × Fld U → Window × ℝ × Fld U :=
    fun y => (y.1, y.2.1 * heightGap, y.2.2)
  have hf : Measurable f := by fun_prop
  have hm := (measurable_fst.prodMk
    ((meas_lay hs U (2 * heightGap) (2 * heightGap)).comp hf))
      measurableSet_traceBounds
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter hm using 1
  ext y
  exact and_congr_right fun hle => by
    change TraceBounds y.1 (fullLayer y.1 y.2.1 (restrictField y.1 y.2.2)) ↔
      TraceBounds y.1 (lay U (2 * heightGap) (2 * heightGap) (f y))
    rw [show f y = (y.1, y.2.1 * heightGap, y.2.2) from rfl, lay_of_le hle]
    rfl

theorem scalar_full_bounds_ae :
    ScalarPropertyAE (fun E m h => TraceBounds E (fullLayer E m h)) := by
  intro E hE m
  exact traceBounds_ae (P201.U6_1a_new.1.1 E hE _ _ _
    (by linarith [heightGap_pos]) (by linarith [heightGap_pos])
    (by linarith [heightGap_pos]))

theorem scalar_planeTwo_meas :
    ScalarPropertyMeas (fun E m h => PlaneTwo (rootNode E m h)) := by
  intro U
  have ha := scalar_frame_meas P201.U6_1a_new.1 U
  have hf := scalar_full_bounds_meas P201.U6_1a_new.1 U
  convert ha.inter hf using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.A⟩, h.1, h.2.F⟩,
    fun h => ⟨h.1.1, ⟨h.1.2, h.2.2⟩⟩⟩

theorem scalar_planeTwo_ae :
    ScalarPropertyAE (fun E m h => PlaneTwo (rootNode E m h)) := by
  intro E hE m
  filter_upwards [scalar_frame_ae P201.U6_1a_new.1 E hE m,
    scalar_full_bounds_ae E hE m] with h ha hf
  exact ⟨ha, hf⟩

/-- Geometry for every raw descendant, including descendants beyond a
terminal flag. No wall-law hypothesis is used in this Gaussian statement. -/
theorem raw_planeTwo_ae (E : Window) (hE : IsDirichletDomain E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
      ∀ a : List ℕ, (points (sweepNode E m h a).domain).Nonempty →
        PlaneTwo (sweepNode E m h a) := by
  filter_upwards [raw_property_ae P201.U6_1a_new.1
    scalar_planeTwo_meas scalar_planeTwo_ae E hE m] with h hh a ha
  exact ⟨(hh a ha).A, (hh a ha).F⟩

end CriticalFK.P221
