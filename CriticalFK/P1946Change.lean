import CriticalFK.P1946Pull

/-! P1946: the change of chart between a birth and the caller of the data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854 P231
open K13 (depth)
open S04 (DiskAut autMap boundaryLabel boundaryCircle)

/-! ### At a birth -/

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {n : ℕ}

/-- The callers of the data are those of the scene. -/
theorem caller_eq (hD : DataFits S τ D) (n : ℕ) : K13.caller D.1 n = K13.caller S.bare n := by
  unfold K13.caller S11.slotCaller
  show S11.callerFrom depth D.1.1.1 D.1.1.2.2.1 _ _ _ = S11.callerFrom depth S.field S.wall _ _ _
  rw [hD.field, hD.wall]

theorem met_eq (hD : DataFits S τ D) (n : ℕ) : K13.Met D.1 n ↔ K13.Met S.bare n := by
  have e : ∀ m, S11.slotCaller depth (K13.alone D.1).1 0 m = S11.slotCaller depth (K13.alone S.bare).1 0 m := fun m => caller_eq hD m
  unfold K13.Met K13.present S11.Present S11.SlotCandidate
  rw [caller_eq hD n]
  simp only [e]
  have e1 : (K13.alone D.1).1.scalar 0 = (K13.alone S.bare).1.scalar 0 := hD.field
  have e2 : (K13.alone D.1).1.roots 0 = (K13.alone S.bare).1.roots 0 := hD.wall
  rw [e1, e2]

/-- **The change of chart** between the birth and the data: disk, field, map. -/
theorem change (hD : DataFits S τ D) (h : Cell S τ A n) : ∃ θ : DiskAut,
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (K13.quantum D.1 n).embed z = emb S τ A (autMap θ z)) ∧
    S05.unitField 2 (K13.quantum D.1 n).disk = MoT.chg 2 dWin (autMap θ) (S05.unitField 2 (P1854.diskAt S τ A)) ∧
    shift (S11.unitScalar depth (K13.alone D.1).1 0 n) (-((K13.caller D.1 n).node.mean * S10.heightGap)) = mv θ (giftAt S τ A).field := by
  have m : K13.Met D.1 n := (met_eq hD n).2 h.bare
  have v := hD.valid n m
  have v' := cell_valid h
  have f := fits_slot v
  have f' := fits_slot v'
  have eD : (S11.slotCaller depth (oneBase S (chartAt S τ A)) 0 n) = S11.slotCaller depth (K13.alone D.1).1 0 n := (caller_eq hD n).symm
  rw [eD] at f'
  obtain ⟨θ, hθ⟩ := exists_relative f f'
  obtain ⟨θ', hθ'⟩ := exists_relative f' f
  have hu := reading_eq f' f hθ 2 le_top le_top (c := 0) (by rw [Q_two]; exact v'.2.2) (by rw [Q_two]; exact v.2.2)
    (by rw [Lib.N25_2Pin.shift_zero]; exact congrArg _ hD.real)
  rw [Lib.N25_2Pin.shift_zero] at hu
  -- the chart of the birth pulls the field back, so `Cell.scalar` speaks of a true reading
  have r := hD.reads n m
  have r' : (chartAt S τ A).Pulls 0 (K13.caller D.1 n).node.field (S11.unitScalar depth (oneBase S (chartAt S τ A)) 0 n) := by
    have h1 := pulls_move f f' hθ' r
    unfold S11.unitScalar
    rw [eD]
    exact Classical.epsilon_spec (p := fun k => (chartAt S τ A).Pulls 0 (K13.caller D.1 n).node.field k) ⟨_, h1⟩
  have hs := reading_eq f' f hθ 0 le_rfl le_rfl (c := 0) (by rw [Q_nil]; exact r') (by rw [Q_nil]; exact r)
    (by rw [Lib.N25_2Pin.shift_zero])
  rw [Lib.N25_2Pin.shift_zero] at hs
  refine ⟨θ, fun z hz => ?_, hu, ?_⟩
  · refine (hθ.2.2 z hz).trans (cell_embed h ?_)
    exact mem_closedBall_zero_iff.2 (P100.aut_le θ (mem_closedBall_zero_iff.1 hz))
  · have e2 : S11.unitScalar depth (oneBase S (chartAt S τ A)) 0 n =
        shift (giftAt S τ A).field ((K13.caller D.1 n).node.mean * S10.heightGap) := by
      rw [caller_eq hD n]; exact h.scalar
    rw [hs, e2, P65.chg_shift 0 (P88.conf_aut θ), shift_back]
    unfold MoT.chg; rw [corr_zero]

/-- The region of a caller of the data is the image of the birth. -/
theorem change_ball (hD : DataFits S τ D) (h : Cell S τ A n) :
    (K13.quantum D.1 n).embed '' Metric.ball 0 1 = emb S τ A '' Metric.ball 0 1 := by
  obtain ⟨θ, hθ, -⟩ := change hD h
  have hb : autMap θ '' Metric.ball 0 1 = Metric.ball 0 1 := P100.aut_image_D θ
  have e : (K13.quantum D.1 n).embed '' Metric.ball 0 1 = (fun z => emb S τ A (autMap θ z)) '' Metric.ball 0 1 :=
    image_congr fun z hz => hθ z (Metric.ball_subset_closedBall hz)
  rw [e, ← image_image (emb S τ A) (autMap θ), hb]

end CriticalFK.P1946
