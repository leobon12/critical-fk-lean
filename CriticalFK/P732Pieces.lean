import CriticalFK.P626Boundary
import CriticalFK.P469CellPresent
import CriticalFK.P468PlanCore

/-! P732: regularity of the fields of all old-side pieces, as a deterministic property of a pair which survives
a dilation of the half-plane and the addition of a constant to the quantum field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P732
open S41 S44 P468 P469 MoT.S13M

/-- The two properties in `P468.CellRegular`. -/
def Reg (h : HField) : Prop := P47.CriticalGood h ∧ CriticalBoundaryFull2 h

theorem good_shift {h : HField} (H : P47.CriticalGood h) (c : ℝ) :
    P47.CriticalGood (IGBlueprint.shift h c) :=
  P47.criticalGood_add H (u := fun _ => c) continuousOn_const

theorem good_shift_iff (c : ℝ) (h : HField) :
    P47.CriticalGood (IGBlueprint.shift h c) ↔ P47.CriticalGood h := by
  refine ⟨fun H => ?_, fun H => good_shift H c⟩
  have hh := good_shift H (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at hh

theorem good_dil_iff (a : ℝ) (ha : 0 < a) (h : HField) :
    P47.CriticalGood (chg 2 hWin (mulChart a) h) ↔ P47.CriticalGood h := by
  refine ⟨fun H => ?_, fun H => critical_good_chg H (conf_mul_half ha)⟩
  have hh := critical_good_chg H (conf_mul_half (inv_pos.2 ha))
  rwa [P291.dil_inv ha] at hh

theorem Reg.shift {h : HField} (H : Reg h) (c : ℝ) : Reg (IGBlueprint.shift h c) :=
  ⟨good_shift H.1 c, P626.fullBoundary_shift H.2 c⟩

theorem Reg.dil {h : HField} (H : Reg h) {a : ℝ} (ha : 0 < a) : Reg (chg 2 hWin (mulChart a) h) :=
  ⟨(good_dil_iff a ha h).2 H.1, P626.fullBoundary_dil H.2 ha⟩

/-- Every chart of every old-side piece in every bead gives a regular field. No list is chosen here. -/
def PiecesRegular (x : Duo) : Prop := ∀ s σ, σ ≠ [] → ∀ v, bead s x σ = some v →
  ∀ p : Piece, IsPiece half (walls (sideOf s) fun _ => nodeLine s σ.length v.duo.2) p →
    Reg (chg 2 hWin (localCoord p.F) v.duo.1)

theorem PiecesRegular.cells {x : Duo} (H : PiecesRegular x) : CellRegular x := by
  intro s σ v hv
  obtain ⟨hσ, u, k, hu, hk⟩ := cell_entry hv
  obtain ⟨p, hp, -, hf, -⟩ := piece_entry hk
  rw [hf]
  exact H s σ hσ u hu p hp

theorem cell_of_piece {s : Side} {x : Duo} {σ : List ℕ} {v w : Node} {k : ℕ} (hσ : σ ≠ [])
    (hb : bead s x σ = some v) (hg : GoodNode s σ.length v)
    (hk : v.piece s s.opp (nodeLine s σ.length v.duo.2) k = some w) : cell s x σ = some w := by
  have he : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := ⟨k, by rw [hk]; rfl⟩
  have hn : σ.length ≠ 0 := by simpa using hσ
  simp only [cell, hσ, ite_false, hb, Option.bind_some, dite_eq_left he]
  rw [(hg.one hn).unique (Nat.find_spec he) (by rw [hk]; rfl : (v.piece s s.opp
    (nodeLine s σ.length v.duo.2) k).isSome), hk]

/-- One regular cell in a good bead is enough for all charts of this piece. -/
theorem pieces_of_cells {x : Duo} (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (H : CellRegular x) : PiecesRegular x := by
  intro s σ hσ v hv q hq
  have hn : σ.length ≠ 0 := by simpa using hσ
  have hG := hg s σ v hv
  have hd := (nodeLists_spec hG hn).1
  obtain ⟨m, hm, -, he⟩ := (hd s).2.2.1 0 0 v.duo.1 _ (P291.raw_zero (v.duo.1, nodeLine s σ.length v.duo.2)) q hq
  have hl := goodCut_lists hG.cut hd s
  obtain ⟨a, ha, -, hf⟩ := P290.dom_dil hl.good hq (hl.piece m hm) he.symm
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (piece_some_iff (v := v).2 hm)
  have hr := H s σ w (cell_of_piece hσ hv hG hw)
  have hfw := piece_field hw
  change fieldAt (nodeLists s σ.length v s).out m = w.duo.1 at hfw
  rw [← hfw, hl.fld m hm] at hr
  rw [show chg 2 hWin (localCoord q.F) v.duo.1 = chg 2 hWin (mulChart a)
    (chg 2 hWin (localCoord ((nodeLists s σ.length v s).piece m).F) v.duo.1) from hf 2 v.duo.1]
  exact Reg.dil hr ha

/-- After an ambient dilation the canonical beads carry the same pairs of fields. -/
theorem PiecesRegular.dilate {x : Duo} {a : ℝ} (ha : 0 < a) (H : PiecesRegular x)
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) (ht : trunkLen .left x < ⊤)
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) :
    PiecesRegular (dilDuo a x) := by
  intro s σ hσ v hv p hp
  have he := bead_data_eq (first_bead_data_dil ha (fun s => hg s [] ⟨0, x, id⟩ rfl)
    (initial_fields_dil hg ht) hl s) σ hσ
  rw [hv, Option.map_some] at he
  obtain ⟨w, hw, hdata⟩ := Option.map_eq_some_iff.1 he.symm
  have hd : w.duo = v.duo := congrArg Prod.snd hdata
  rw [← hd] at hp ⊢
  exact H s σ hσ w hw p hp

/-- A constant added to the quantum field is added in every bead. -/
theorem PiecesRegular.shifted {x : Duo} (H : PiecesRegular x) (hs : ScaleReady x) (c : ℝ) :
    PiecesRegular (shiftDuo c x) := by
  intro s σ hσ v hv p hp
  have he := hs.bead_shift c s σ
  rw [hv, Option.map_some] at he
  obtain ⟨w, hw, hdata⟩ := Option.map_eq_some_iff.1 he.symm
  have hd : v.duo = shiftDuo c w.duo := (congrArg Prod.snd hdata).symm
  rw [hd] at hp ⊢
  change Reg (chg 2 hWin (localCoord p.F) (IGBlueprint.shift w.duo.1 c))
  rw [S08J.chg_shift (S13S1.conf_piece hp)]
  exact (H s σ hσ w hw p hp).shift c

end CriticalFK.P732

#print axioms CriticalFK.P732.pieces_of_cells
#print axioms CriticalFK.P732.PiecesRegular.dilate
#print axioms CriticalFK.P732.PiecesRegular.shifted
