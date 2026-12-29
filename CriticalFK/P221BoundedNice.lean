import CriticalFK.P221BoundedComposition
import CriticalFK.P221BoundedTransfer
import CriticalFK.P221FanInput

/-! Closed regularity for a bounded Jordan caller, continued through all
raw descendants, without an area-decay or a stopped-sweep hypothesis. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221.Bounded
open S10 P211

theorem fullLayer_shift {W : Window} (hW : IsDirichletDomain W) (d s : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
      (fullLayer W (d + s) (shift T (s * heightGap))).trace = (fullLayer W d T).trace := by
  have h0 := P202.heightGap_pos'
  have ha := P202.admissible_of_dirichlet hW
  have hF := (P201.U6_1a_new.2.1 W hW (d * heightGap) (2 * heightGap) (2 * heightGap) (by linarith) (by linarith)
    (by linarith)).1
  have hu := (P201.U6_1a_new.2.1 W hW (d * heightGap + s * heightGap) (2 * heightGap) (2 * heightGap) (by linarith)
    (by linarith) (by linarith)).2 _ (up_map ha (s * heightGap) hF).2
  have hG : Measurable fun T : Fld W => upL (s * heightGap)
      (twoValued W (d * heightGap) (2 * heightGap) (2 * heightGap) (shift T (-(s * heightGap)))) :=
    (measurable_upL _).comp (hF.1.comp (meas_shift _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu
  rw [← gff_up ha] at h
  filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable h] with T hT
  have h3 := hT.1
  simp only [id, shift_back] at h3
  have e : d * heightGap + s * heightGap = (d + s) * heightGap := by ring
  rw [e] at h3
  exact h3.symm


theorem ae_two {V : Window} (hD : IsDirichletDomain V)
    (hb : Bornology.IsBounded (points V)) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Two (rootNode V d k) := by
  have h0 := heightGap_pos
  have hV : DW V := ⟨hD, hb⟩
  filter_upwards [good_of_map hV (P201.U6_1a_new.1.1 V hD
      (d * heightGap) _ _ h0 h0 (by linarith)),
    good_of_map hV (P201.U6_1a_new.1.1 V hD (d * heightGap)
      (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith))]
    with k h2 h3
  exact ⟨h2, h3⟩

theorem raw_two_ae {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap),
      ∀ a : List ℕ, (points (sweepNode V d k a).domain).Nonempty →
        Two (sweepNode V d k a) := by
  have h := bounded_raw_property_spec_ae P201.U6_1a_new.1 L6_5_closed
    (Q := fun E m h => Two (rootNode E m h))
    (fun Ω _ V h N hh _ hN => P211.meas_two P201.U6_1a_new.1 hh
      ⟨hN.dom, hN.mean, measurable_const, measurable_const, hN.le, hN.field⟩)
    (fun E hE m => ae_two (P212.isDirichlet_of_jordan hE) hE.2 m) V hV d
  filter_upwards [h] with k hk a ha
  exact ⟨(hk a ha).A, (hk a ha).F⟩

theorem ae_kids {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Kids (rootNode V d k) := by
  filter_upwards [raw_two_ae hV d] with k hk j hj
  have hne : (points (sweepNode V d k [j]).domain).Nonempty :=
    ⟨_, P211.cell_nonempty hj⟩
  have h5 := hk [j] hne
  refine ⟨⟨h5.A, h5.F⟩, fun i hi _ => ?_⟩
  have hne' : (points (sweepNode V d k [j, i]).domain).Nonempty :=
    ⟨_, P211.cell_nonempty hi⟩
  have h6 := hk [j, i] hne'
  exact ⟨h6.A, h6.F⟩

theorem ae_nice {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Nice (rootNode V d k) := by
  have hD := P212.isDirichlet_of_jordan hV
  filter_upwards [ae_two hD hV.2 d, full_rim_ae hD d,
    P211.ae_fan L6_5_closed hV d, ae_comp hD hV.2 d, ae_sel hD hV.2 d,
    ae_all_iff.mpr fun z : ℤ => fullLayer_shift hD d (4 * z),
    P211.ae_reads (P202.admissible_of_dirichlet hD) (d * heightGap), ae_kids hV d]
    with k a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨a1, a2, a3.1, a3.2, a4, a5, fun z n => ?_, a7, a8⟩
  have := a6 z
  unfold Hit
  show ((fullLayer V (d + 4 * z) (shift k (4 * z * heightGap))).trace ∩ _).Nonempty ↔ _
  rw [this]; rfl

theorem raw_nice_ae {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), RawNice (rootNode V d k) := by
  have h := bounded_raw_property_spec_ae P201.U6_1a_new.1 L6_5_closed
    (Q := fun E m h => Nice (rootNode E m h))
    (fun Ω _ V h N hh hb hN => P211.meas_nice P201.U6_1a_new.1 hh
      ⟨hN.dom, hN.mean, measurable_const, measurable_const, hN.le, hN.field⟩ hb)
    (fun E hE m => ae_nice hE m) V hV d
  filter_upwards [h] with k hk a ha
  exact (nice_restartData _).mp (hk a ha)

end CriticalFK.P221.Bounded
