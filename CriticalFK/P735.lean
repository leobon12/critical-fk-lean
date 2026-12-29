import CriticalFK.P221Plan

/-! Gap2 of the plan of P221: Gaussian readers at all nonempty raw nodes and
the real lift, on both sides of every selected ordinary wall. The two named
wall-law inputs are `S10.U6_1b` and `S10.U6_1h`. -/
noncomputable section
open MeasureTheory Set IGBlueprint
namespace CriticalFK.P735
open S10 S11 P221

/-- Both sides, both parities, every nonempty raw node. -/
theorem wall_raw_readers (hb : S10.U6_1b) (hh : S10.U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s : Side,
      RawDirichletReads (P211.sideNode J W s) := by
  filter_upwards [wall_rawProperty_new hb hh scalar_dirichlet_meas scalar_dirichlet_ae p,
    wall_rawProperty_new hb hh (scalar_frame_meas P201.U6_1a_new.1)
      (scalar_frame_ae P201.U6_1a_new.1) p,
    wall_rawProperty_new hb hh scalar_reads_meas scalar_reads_ae p]
    with J hd hf hr W hW s a ha
  exact ⟨hd W hW s a ha, hf W hW s a ha, hr W hW s a ha⟩

theorem Gap2_of (hb : S10.U6_1b) (hh : S10.U6_1h) : CriticalFK.P221.Gap2 := by
  filter_upwards [ae_all_iff.mpr fun p => wall_raw_readers hb hh p,
    ae_all_iff.mpr fun p => P208.selected_liftAtWall_of hb hh p]
    with J hR hL base W hW _ s
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp ⟨base, hW⟩
  exact ⟨hR p W hp s, (hL p W hp).1⟩

#print axioms Gap2_of

end CriticalFK.P735
