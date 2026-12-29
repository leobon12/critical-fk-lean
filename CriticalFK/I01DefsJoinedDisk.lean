import CriticalFK.ST4Finite
import CriticalFK.I01DefsPeeling
import CriticalFK.I01DefsDisk

/-! The joined sphere for a balanced Boltzmann disk. The cap is the all-blue
central ring with a red point filling. Selection uses full dart incidences;
neither a probability estimate nor a separator theorem enters the definition. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

def capWord (p : ℕ) : S03.RingWord p 0 :=
  ⟨fun _ => true, by simp⟩

structure JoinedDisk (p : ℕ) (D : S03.Disk p) where
  index : ℕ
  sample : ST1.Sample (ST4.size index)
  anchor : ST1.Flag (ST4.size index)
  darts : S03.TutteSide (ST1.representative sample.1) ≃
    S03.RingDart D S03.pointDisk

/-- The first clause fixes the colours: the dart permutations alone are also
satisfied by the dual map, with blue and red exchanged. -/
def JoinedDisk.Exact {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) : Prop :=
  J.anchor.2 = false ∧
  (∀ a, J.darts (S03.tutteFlip (ST1.representative J.sample.1) a) =
    S03.ringFlip D S03.pointDisk (J.darts a)) ∧
  (∀ a, J.darts (S03.tutteNext (ST1.representative J.sample.1) a) =
    S03.ringNext (capWord p) D S03.pointDisk (J.darts a)) ∧
  (∀ a, (∃ t, a = Sum.inl t) ↔ S03.ringCrossed D S03.pointDisk (J.darts a)) ∧
  ∃ i : Fin (p+0), i.val = 0 ∧ J.darts (.inl J.anchor) = .inr (i,true)

def joinedDisk {p : ℕ} (D : S03.Disk p) : Option (JoinedDisk p D) :=
  if h : ∃ J : JoinedDisk p D, J.Exact then some h.choose else none

def JoinedDisk.interior {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) :
    EmbeddedDisk (ST1.representative J.sample.1) :=
  ⟨⟨p,D⟩, fun a => J.darts.symm (.inl (.inl a)), J.anchor, true⟩

def JoinedDisk.place {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) :=
  ST4.uniformization (ST1.representative J.sample.1).1 J.sample.2

def EmbeddedDisk.rootState {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    PeelState M :=
  ⟨D, ⟨0, D.boundary[0]?.getD 0, [], []⟩⟩

/-- Rooted ring surgery without a second direction tape. Its direction is
already recorded in the SAME `diskCode` used by the balanced recursion. -/
def EmbeddedFaceModel {n : ℕ+} {M : ST1.Decorated n}
    (T D E : EmbeddedDisk M) (side : F14.Side) (runs : List ℕ) : Prop :=
  0 < runs.length ∧ runs.sum = D.filling.1 ∧
  E.filling.1 + 2 = T.filling.1 + runs.length ∧
  let w := runWord side runs
  ∃ e : FaceDart D.filling.2 E.filling.2 w.length ≃ S03.DiskDart T.filling.2,
    ActiveModel T.rootState (faceFlip D.filling.2 E.filling.2)
      (faceNext D.filling.2 E.filling.2 w)
      (faceCrossed D.filling.2 E.filling.2) (.inl (.inr false)) e ∧
    (∀ a, D.dart a = T.dart (e (.inl (.inl (.inl a))))) ∧
    (∀ a, E.dart a = T.dart (e (.inl (.inl (.inr a))))) ∧
    D.blue = !T.blue ∧ E.blue = T.blue ∧
    (E.filling.1 = 0 → E.point = sideOrigin M (T.dart (e (.inl (.inr false))))) ∧
    ∃ i : Fin w.length, ∃ t,
      T.dart (e (.inr (i,w[i]))) = .inl t ∧
      (D.filling.1 = 0 → D.point = ST1.flagInclusion M.1.val t
        (ST1.triangleCorner (if D.blue then 0 else 2)))

/-- E' is the same disk in the map as E, read from boundary slot i of E. -/
def EmbeddedReroot {n : ℕ+} {M : ST1.Decorated n} (E E' : EmbeddedDisk M) (i : ℕ) : Prop :=
  E'.filling.1 = E.filling.1 ∧ E'.anchor = E.anchor ∧ E'.blue = E.blue ∧
  if E.filling.1 = 0 then E' = E else
    ∃ (r : S03.DiskDart E.filling.2) (e : S03.DiskDart E'.filling.2 ≃ S03.DiskDart E.filling.2),
      S03.boundaryDart E.filling.2 i = some r ∧
      (S03.boundaryDart E'.filling.2 0).map e = some r ∧
      (∀ a, e (S03.diskFlip E'.filling.2 a) = S03.diskFlip E.filling.2 (e a)) ∧
      (∀ a, e (S03.diskNext E'.filling.2 a) = S03.diskNext E.filling.2 (e a)) ∧
      (∀ a, S03.diskCrossed E'.filling.2 a ↔ S03.diskCrossed E.filling.2 (e a)) ∧
      ∀ a, E'.dart a = E.dart (e a)

/-- The two children are ordered as in the recursive code, before the
larger-child rule. Full embedded fillings are retained, even at perimeter zero.
The survivor is read from its active slot, exactly as in `Represents`. -/
def IsEmbeddedSplit {n : ℕ+} {M : ST1.Decorated n} (c : F14.DiskCode)
    (T D E : EmbeddedDisk M) : Prop :=
  Represents c T.filling ∧ Function.Injective T.dart ∧
  Function.Injective D.dart ∧ Function.Injective E.dart ∧
  match c with
  | .point => False
  | .bridge a b => Represents a D.filling ∧ Represents b E.filling ∧
      ∃ D₀, EmbeddedReroot D₀ D (if a.perimeter ≤ b.perimeter then 0 else a.perimeter - 1) ∧
        EmbeddedBridge T.rootState D₀ E
  | .ring _ side runs a b => Represents a D.filling ∧ Represents b E.filling ∧
      ∃ E₀, EmbeddedReroot E₀ E (ringRoot side runs.length b.perimeter) ∧
        EmbeddedFaceModel T D E₀ side runs

def embeddedSplit {n : ℕ+} {M : ST1.Decorated n} (c : F14.DiskCode)
    (T : EmbeddedDisk M) : Option (EmbeddedDisk M × EmbeddedDisk M) :=
  if h : ∃ q : EmbeddedDisk M × EmbeddedDisk M, IsEmbeddedSplit c T q.1 q.2
  then some h.choose else none

def retainedEmbedding {n : ℕ+} {M : ST1.Decorated n} (c : F14.DiskCode)
    (T : EmbeddedDisk M) : Option (EmbeddedDisk M) := do
  let q ← embeddedSplit c T
  match c with
  | .point => none
  | .bridge a b => some (if a.perimeter ≤ b.perimeter then q.2 else q.1)
  | .ring _ _ _ _ _ => some q.2

/-- One state per executed operation, followed by the stopped survivor.
The clock, band and choice of the retained child are literally F14's. -/
def embeddedSegment {n : ℕ+} {M : ST1.Decorated n} (p : ℕ) :
    ℕ → F14.DiskCode → EmbeddedDisk M → List (EmbeddedDisk M)
  | 0, _, T => [T]
  | fuel+1, c, T =>
    if F14.InBand p c.perimeter ∧ c ≠ .point then
      match retainedEmbedding c T with
      | none => [T]
      | some U => T :: embeddedSegment p fuel c.retained U
    else [T]

def joinedSegment {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (coins : ℕ → Bool) :=
  embeddedSegment p (F14.segmentBudget p) (diskCode D coins) J.interior

theorem joinedDisk_spec {p : ℕ} (D : S03.Disk p)
    (h : ∃ J : JoinedDisk p D, J.Exact) :
    ∃ J, joinedDisk D = some J ∧ J.Exact :=
  ⟨h.choose, by simp [joinedDisk, h], h.choose_spec⟩

theorem embeddedSegment_stop {n : ℕ+} {M : ST1.Decorated n}
    (p : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) :
    embeddedSegment p 0 c T = [T] := rfl

end CriticalFK.I01
