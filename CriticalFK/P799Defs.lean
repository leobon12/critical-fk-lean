import CriticalFK.P657Plan
import CriticalFK.P659Located
import CriticalFK.P656JoinBoundary

/-! P799: numerical bookkeeping for inherited boundary intervals. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P799
open I01 S03 S08 S48 P490 P656 P657

/-- Exactly the first `n` entries belong to the inherited eligible list. -/
def Prefix (eligible xs : List ℕ) (n : ℕ) : Prop :=
  n ≤ xs.length ∧ ∀ i (hi : i < xs.length), xs[i] ∈ eligible ↔ i < n

def SidePrefix (eligible : List ℕ) (b : SlotFrame) (n : SideLengths) : Prop :=
  ∀ s, Prefix eligible (b.sideList s) (n.get s)

/-- Old boundary occurrences cannot become interior darts of a survivor. -/
def OldBoundary {n : ℕ+} {M : ST1.Decorated n}
    (eligible : List ℕ) (D : EmbeddedDisk M) : Prop :=
  ∀ a, sideNumber (D.dart a) ∈ eligible → Slot D.filling.2 a

def initialCounts (w : Window) (b : SideLengths) : SideLengths :=
  match w with
  | none => b
  | some p => ⟨b.left + 1 - max p.1 1, min b.right (p.2 - (b.left + 2))⟩

def clamp (n b : SideLengths) : SideLengths :=
  ⟨min n.left b.left, min n.right b.right⟩

def bridgeList (b : SlotFrame) (s : F14.Side) (j : ℕ) : List ℕ :=
  let xs := (b.sideList s).drop ((b.sideList s).length - j)
  match s with
  | .left => xs.reverse
  | .right => xs

def childWindow (b n : SideLengths) : F14.Step → Window
  | .face _ _ => none
  | .bridge s j =>
    let count := n.get s - (b.get s - j)
    if count = 0 then none else
      some (match s with | .left => (j - count, j) | .right => (0, count))

def windowsFrom (b n : SideLengths) : List F14.Step → ℕ → Window
  | [], _ => none
  | a :: _, 0 => childWindow b n a
  | a :: as, i + 1 =>
    match lengthStep b a with
    | none => none
    | some b' => windowsFrom b' (clamp n b') as i

def windows : Windows := fun w q => windowsFrom q.1 (initialCounts w q.1) q.2

/-- Initial prefix counts, including arbitrary real tapes and empty traces.
Use `P656.caller_initial`, `frameAt`, the target-membership theorem, and
the nodup boundary list. -/
def InitialPrefixes : Prop :=
  ∀ (D : Filling), 2 ≤ D.1 → ∀ (u : Seeds) w, ValidWindow D.1 w →
    ∀ J, joinedDisk D.2 = some J → ∀ t,
      (startCaller J u w).target (seeded J u) = some t →
      let c := startCaller J u w
      let b := frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)
      SidePrefix c.eligible b (initialCounts w b.lengths)

/-- The rooted boundary of a bridge child is the indicated side suffix.
Use `P656.valid_rooted`, `Rooted.join`, `bridge_boundary`, and `Rooted.rim`;
take or drop the appropriate number of entries. -/
def BridgeBoundaries : Prop :=
  ∀ k (x : FiniteSample k) z a, IsPeelEvent x z a → ∀ s j,
    a.step = .bridge s j → a.child.boundary = bridgeList z.frame s j

/-- A slot update truncates an old prefix or appends new occurrences.
Use `P160.bridge_eq`, `P160.face_eq`, and `P659.event_sub` to show that
replacement slots do not belong to the original eligible list. The prefix
count after either operation is its minimum with the new side length. -/
def UpdatedPrefixes : Prop :=
  ∀ k (x : FiniteSample k) z a, IsPeelEvent x z a → ∀ eligible n,
    OldBoundary eligible z.disk → SidePrefix eligible z.frame n →
    SidePrefix eligible a.after.frame (clamp n a.after.frame.lengths)

end CriticalFK.P799
