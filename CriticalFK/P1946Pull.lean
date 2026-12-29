import CriticalFK.P1854Fit
import CriticalFK.P1864Det
import CriticalFK.P62BoundaryGluing

/-! P1946: a field pulled back in two charts of one caller; constant 0 against constant c. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854 P231
open K13 (depth)
open S04 (DiskAut autMap boundaryLabel boundaryCircle)

/-! ### The pulled back field in another chart -/

theorem pullAdd_rel {U V : Window} {f : ℂ → ℂ} (hc : MoT.Conf f V U) {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) (h : Fld U) :
    PullAdd f b h (pullAdd V f b h) := by
  intro φ
  obtain ⟨ψ, hψ, hs⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  exact ⟨ψ, hs.trans (image_mono φ.tsupport_subset), hψ.val, hψ.apply hc.diff hc.inj hc.maps hb h⟩

/-- A chart which differs by an automorphism pulls the field back too, also across infinity. -/
theorem pulls_move {q q' : S11.QuantumChart} {D : Window} (h : P223.Fits q D) (h' : P223.Fits q' D) {A : DiskAut}
    (hA : ChartsVia A q.embed q'.embed) {L : Fld D} {k : Fld dWin} (hp : q.Pulls 0 L k) : q'.Pulls 0 L (mv A k) := by
  have hle : P223.offPole q' ≤ dWin := fun z hz => by
    have hz : z ∈ points (P223.offPole q') := hz
    rw [P223.points_offPole] at hz; exact P88.mem_disk.2 (P223.mem_D.1 hz.1)
  have hle1 : P223.offPole q ≤ dWin := fun z hz => by
    have hz : z ∈ points (P223.offPole q) := hz
    rw [P223.points_offPole] at hz; exact P88.mem_disk.2 (P223.mem_D.1 hz.1)
  have ho := aut_off hA
  have hc := coord_into h
  have hc' := coord_into h'
  have e0 : mv A k = MoT.chg 0 dWin (autMap A) k := by unfold MoT.chg; rw [corr_zero]
  have e1 : restrictField (P223.offPole q') (mv A k) = MoT.chg 0 (P223.offPole q') q'.coord L := by
    have e2 := pulls_off h 0 le_rfl (L := L) (k := k) (by rw [Q_nil]; exact hp)
    rw [CriticalFK.P62.Boundary.restrict_self] at e2
    rw [e0, MoT.S03S2.rest_chg 0 (P88.conf_aut A) hle, ← MoT.S03S2.chg_rest 0 ho hle1, e2, MoT.chg_comp 0 hc ho]
    exact MoT.S03S2.chg_congr' 0 (fun z hz => (coord_via hA (P88.mem_disk.1 (hle hz)).le).symm) _
  refine ⟨?_, fun z hz => ?_⟩
  · have e3 : (fun z => (0 : ℝ) * Real.log ‖deriv q'.coord z‖) = fun _ => 0 := funext fun z => zero_mul _
    show PullAdd _ (fun z => (0 : ℝ) * Real.log ‖deriv q'.coord z‖) L (restrictField (P223.offPole q') (mv A k))
    rw [e1, e3]
    unfold MoT.chg
    rw [corr_zero]
    exact pullAdd_rel hc' continuousOn_const L
  · have hz1 : z ∈ points dWin := P88.mem_disk.2 (P223.mem_D.1 hz.1)
    refine noPoint_move A hz1 (hp.2 _ ⟨?_, ?_⟩) continuousOn_const
    · exact P223.mem_D.2 (P88.mem_disk.1 ((P88.conf_aut A).maps hz1))
    · rw [← hA.2.2 z (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz1).le)]; exact hz.2

theorem shift_back (J : Fld dWin) (c : ℝ) : shift (shift J c) (-c) = J := by
  rw [Lib.N25_2Pin.shift_shift, add_neg_cancel, Lib.N25_2Pin.shift_zero]

/-- The constant 0 and the field J against the constant c and the field J + c, in another chart. -/
theorem similar_shift {c : ℝ} {A : DiskAut} {d d' : S05.MarkedD} {J J' : Fld dWin} (h : GoodNode 0 d J) (h' : GoodNode c d' J')
    (hu : S05.unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (S05.unitField 2 d.1.1)) (hJ : shift J' (-c) = mv A J)
    (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2) : ∃ k : ℝ≥0, P100.Cov 2 A k d d' ∧ Similar k (gm 0 d J) (gm c d' J') := by
  obtain ⟨ρ, hρ, k, hz⟩ := cov_of_marks h.marks h'.marks hs ht hu
  refine ⟨_, k, ?_⟩
  have e := chord_dil h.marks h'.marks hρ hz 0 J
  have h2 := h'.scale
  rw [P1864.chord_shift h'.marks, hJ, e] at h2
  have := similar_of_scale hρ h.scale h2
  unfold gm
  rw [S44.geometry_eq _ _ _ _ h.marks, S44.geometry_eq _ _ _ _ h'.marks, P1864.chord_shift h'.marks, hJ, e]
  exact this

end CriticalFK.P1946
