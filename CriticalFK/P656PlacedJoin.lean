import CriticalFK.P656Spatial
import CriticalFK.P656Inner
import CriticalFK.P490Bridge

/-! P656: preservation of the vertex and colour data under a cut. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490

variable {n : ℕ+} {M : ST1.Decorated n}

def inPiece (D : EmbeddedDisk M) (P : Piece D.filling) (t : ST1.Flag n) (blue : Bool) :
    EmbeddedDisk M := ⟨P.filling, D.dart ∘ P.dart, t, blue⟩

theorem piece_flip {D : EmbeddedDisk M} (h : Placed D) {P : Piece D.filling}
    (hp : Sub D.filling P) (a : DiskDart P.filling.2) :
    D.dart (P.dart (diskFlip _ a)) = tutteFlip M (D.dart (P.dart a)) := by
  rw [hp.flip, h.flip]

theorem piece_cross {D : EmbeddedDisk M} (h : Placed D) {P : Piece D.filling}
    (hp : Sub D.filling P) (a : DiskDart P.filling.2) :
    diskCrossed P.filling.2 a ↔ ∃ t, D.dart (P.dart a) = .inl t :=
  (hp.cross a).trans (h.cross _)

theorem piece_same_color {D : EmbeddedDisk M} (h : Placed D) {P : Piece D.filling}
    (hp : Sub D.filling P) {a : DiskDart P.filling.2} (ha : Slot P.filling.2 a) :
    P70.sideColor M (D.dart (P.dart (diskFlip _ a))) = P70.sideColor M (D.dart (P.dart a)) := by
  rw [hp.flip]
  exact h.uncrossed (fun hx => ha.uncrossed ((hp.cross a).2 hx))

theorem piece_rim {D : EmbeddedDisk M} (h : Placed D) {P : Piece D.filling}
    (hp : Sub D.filling P)
    (hc : Turn P.filling (fun a => P70.sideColor M (D.dart (P.dart a))))
    {b : Bool} {a : DiskDart P.filling.2} (ha : Slot P.filling.2 a)
    (hb : P70.sideColor M (D.dart (P.dart a)) = b) :
    ∀ d, Slot P.filling.2 d → P70.sideColor M (D.dart (P.dart d)) = b := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨a₀, ha₀⟩ := bd_exists P.filling.2 (pos_of_dart a) 0
  have he := boundary_const hc (fun a ha => piece_same_color h hp ha) j a a₀ hj ha₀
  rintro d ⟨i, hi⟩
  exact (boundary_const hc (fun a ha => piece_same_color h hp ha) i d a₀ hi ha₀).trans
    (he.symm.trans hb)

theorem placed_piece {D : EmbeddedDisk M} (h : Placed D) {P : Piece D.filling}
    (hp : Sub D.filling P) (t : ST1.Flag n) (blue : Bool)
    (hv : Turn P.filling (fun a => sideOrigin M (D.dart (P.dart a))))
    (hc : Turn P.filling (fun a => P70.sideColor M (D.dart (P.dart a))))
    (hr : ∀ a, Slot P.filling.2 a → P70.sideColor M (D.dart (P.dart a)) = blue) :
    Placed (inPiece D P t blue) :=
  ⟨piece_flip h hp, piece_cross h hp, hv, hc, hr⟩

theorem placed_bridge_left {D : EmbeddedDisk M} (h : Placed D)
    {A B : Filling} {e} (hj : BJoin A.2 B.2 D.filling e)
    (hper : A.1+B.1+2=D.filling.1) (t : ST1.Flag n) :
    Placed (inPiece D ⟨A, fun a => e (.inl (.inl a))⟩ t D.blue) := by
  apply placed_piece h (bridge_sub_left hj hper) t D.blue
    (bridge_turn_left hj h.vertex) (bridge_turn_left hj h.color)
  exact fun a ha => h.rim _ (bridge_slot_left hj hper ha)

theorem placed_bridge_right {D : EmbeddedDisk M} (h : Placed D)
    {A B : Filling} {e} (hj : BJoin A.2 B.2 D.filling e)
    (hper : A.1+B.1+2=D.filling.1) (t : ST1.Flag n) :
    Placed (inPiece D ⟨B, fun a => e (.inl (.inr a))⟩ t D.blue) := by
  apply placed_piece h (bridge_sub_right hj hper) t D.blue
    (bridge_turn_right hj h.vertex) (bridge_turn_right hj h.color)
  exact fun a ha => h.rim _ (bridge_slot_right hj hper ha)

theorem placed_face_outer {D : EmbeddedDisk M} (h : Placed D)
    {A B : Filling} {w : List Bool} {e} (H : RW A.2 B.2 w)
    (hj : FJoin A.2 B.2 w D.filling e)
    (hper : B.1+2=D.filling.1+ct w true w.length)
    (hpos : 0 < D.filling.1) (t : ST1.Flag n) :
    Placed (inPiece D ⟨B, fun a => e (.inl (.inl (.inr a)))⟩ t D.blue) := by
  have hp := face_sub_outer H hj hper
  have hc := face_turn_outer H hj h.color
  apply placed_piece h hp t D.blue (face_turn_outer H hj h.vertex) hc
  have hq := H.outer
  have hh := H.ct_pos H.pos
  obtain ⟨a, ha⟩ := bd_exists B.2 (by omega) 0
  apply piece_rim h hp hc (a := a) ⟨0, ha⟩
  exact (root_inv (fun a => P70.sideColor M (D.dart (e a))) H
    (face_turn hj h.color) ha).trans (h.rim _ ⟨0, hj.2.2.2 0 hpos⟩)

theorem placed_face_inner {D : EmbeddedDisk M} (h : Placed D)
    {A B : Filling} {w : List Bool} {e} (H : RW A.2 B.2 w)
    (hj : FJoin A.2 B.2 w D.filling e)
    (hper : B.1+2=D.filling.1+ct w true w.length)
    (hpos : 0 < D.filling.1) (t : ST1.Flag n) :
    Placed (inPiece D ⟨A, fun a => e (.inl (.inl (.inl a)))⟩ t (!D.blue)) := by
  have hp := face_sub_inner H hj hper
  have hc := face_turn_inner H hj h.color
  apply placed_piece h hp t (!D.blue) (face_turn_inner H hj h.vertex) hc
  intro a ha
  have hk := pos_of_dart a
  let i : Fin w.length := ⟨0, H.pos⟩
  obtain ⟨b, hb⟩ := bd_exists A.2 hk (A.1+1)
  have hinner := inner_link_inv (fun a => P70.sideColor M (D.dart (e a))) H
    (face_turn hj h.color) hk i (a := b) (by simpa [i, ct_zero] using hb)
  have houter := placed_face_outer h H hj hper hpos t
  have hq := H.outer
  have hh := H.ct_pos H.pos
  obtain ⟨c, hc'⟩ := bd_exists B.2 (by omega) (ct w true ((cyclicPrev i).val+1)-1)
  have hlink := link_inv' (fun a => P70.sideColor M (D.dart (e a))) H
    (face_turn hj h.color) (cyclicPrev i) hc'
  have hblue : P70.sideColor M (D.dart (e (.inr (cyclicPrev i, true)))) = D.blue :=
    hlink.trans (houter.rim c ⟨_, hc'⟩)
  have hne : P70.sideColor M (D.dart (e (.inr (i,false)))) ≠ D.blue := by
    have hx := (P70.sideColor_flip M (D.dart (e (.inr (i,false))))).2
      ((h.cross _).1 ((hj.2.2.1 _).1 trivial))
    rw [← h.flip, ← hj.1] at hx
    change P70.sideColor M (D.dart (e (.inr (i,false)))) ≠
      P70.sideColor M (D.dart (e (.inr (cyclicPrev i,true)))) at hx
    rwa [hblue] at hx
  have hcol : P70.sideColor M (D.dart (e (.inl (.inl (.inl b))))) = !D.blue := by
    rw [← hinner]
    have key : ∀ a b : Bool, a ≠ b → a = !b := by decide
    exact key _ _ hne
  exact piece_rim h hp hc ⟨_, hb⟩ hcol a ha

end CriticalFK.P656
