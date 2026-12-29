import CriticalFK.P1856Defs

/-! P2051, notions of the plan of `P1856.Gap7`. Every contact of two pieces goes through a base of a Tutte triangle. The label of the base stands on an OUTPUT PORT of the
older piece (`Open`), at a position which the raw block knows; it is used up at a SLOT of a sweep or of a terminal disk (`Slot`), and what lies behind a slot
inside this piece is in the raw block again (`Behind`, `Glued`). So two scenes with the same data can differ only in the question which output stands at which slot, and the rows
leave only finitely many LINES n = σ p + w for this. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

section one
variable (S : Scene)

abbrev Fl := ST1.Flag (ST4.size S.real.sample.1)

/-- The side of a flag which lies on the base of its Tutte triangle. -/
def side (t : Fl S) : Fin 3 := if t.1.1 ∈ S.map.2 then 2 else 0
/-- The flag on the other side of the base. -/
def opp (t : Fl S) : Fl S := ST1.across S.map.1.val (side S t) t
/-- The label of the base of the triangle of t. -/
def label (t : Fl S) : ℕ := sideNumber (M := S.map) (.inr (S03.triangleOf S.map t))

/-- The piece number k of the block as a number in the list of requests. -/
def member (k : ℕ) : Option ℕ := (S.code.groups.getD S.block.val [])[k]?
def request (k : ℕ) : Option MosaicRequest := (member S k).bind fun i => (mosaicRequests S.code.key.requests)[i]?

/-- Interface y of the piece number k of the block, created (`out = true`) or consumed. -/
def port (k : ℕ) (out : Bool) (y : ℕ) : List (ℕ × ℕ) :=
  ((member S k).map fun i => chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (i,out,y)).getD []

/-- The base of the triangle at the place a stands on the output port y of its piece, at position p. -/
def Open (a : Spot) (y p : ℕ) : Prop := ∃ t, S.flag a = some t ∧ (label S t,p) ∈ port S a.1 true y

/-- The rim y of the piece number k. It is the output port, except that a slice of a ring shows ALL its bases: whether one of them was used up at once
(the base at the root of the ring) is not in the raw block, so `Open` can differ at such a place in two scenes with the same data, `Rim` not. -/
def rim (k y : ℕ) : List (ℕ × ℕ) := ((S.piece k).map fun p => (match p.request with
  | .face _ _ | .chunk _ _ _ _ => [p.panel.interface p.outerStart p.outerStop true,p.panel.interface p.outerStart p.outerStop false]
  | _ => p.outputs)[y]?.getD []).getD []

/-- The base of the triangle at the place a stands on the rim y of its piece, at position p. -/
def Rim (a : Spot) (y p : ℕ) : Prop := ∃ t, S.flag a = some t ∧ (label S t,p) ∈ rim S a.1 y

/-- The label v is used up by the piece k at its slot (y,n): for a sweep the place in its input port, for a terminal disk the place on the rim, counted
from the root of the disk IN THE RAW BLOCK (so the place of the target does not matter). Bridges and chunks use up at most four labels each and are left out. -/
def Slot (k y n v : ℕ) : Prop :=
  match request S k with
  | some (.sweep _ _ _) => (v,n) ∈ port S k false y
  | some (.terminal _ _) => y = 0 ∧ ∃ p D, S.piece k = some p ∧ p.terminalCell = some D ∧ D.boundary[n]? = some v
  | _ => False

/-- The triangle at c belongs to the piece k and lies behind the slot (y,n) of this piece. -/
def Behind (c : Spot) (k y n : ℕ) : Prop := c.1 = k ∧ ∃ t, S.flag c = some t ∧ Slot S k y n (label S (opp S t))

/-- The labels at two slots of the piece k are the two sides of one edge. -/
def Glued (k y n y' n' : ℕ) : Prop := ∃ t, Slot S k y n (label S t) ∧ Slot S k y' n' (label S (opp S t))

/-- c is the neighbour of a over its side i. -/
def To (a : Spot) (i : Fin 3) (c : Spot) : Prop := ∃ t, S.flag a = some t ∧ S.flag c = some (ST1.across S.map.1.val i t)

/-- A flag is open if it is open at one of its places. -/
def Op (t : Fl S) : Prop := ∃ a y p, S.flag a = some t ∧ Open S a y p

def sgn (rev : Bool) : ℤ := if rev then -1 else 1

/-- The LINES of the scene: the position p of the output port q can stand at the slot (y,n) of the piece k only for n = σ p + w. They are the transport rows between q and the two input
ports of k; the input port 1 of a terminal disk runs backwards from the root. -/
def Line (k y : ℕ) (q : ℕ × ℕ) (σ w : ℤ) : Prop :=
  ∃ y' : ℕ, ∃ z ∈ transportValues (port S q.1 true q.2) (port S k false y') (transportReversed (port S q.1 true q.2) (port S k false y')),
    let s := sgn (transportReversed (port S q.1 true q.2) (port S k false y'))
    match request S k with
    | some (.sweep _ _ _) => y' = y ∧ σ = s ∧ w = z
    | some (.terminal _ _) => y = 0 ∧ ((y' = 0 ∧ σ = s ∧ w = z) ∨ (y' = 1 ∧ σ = -s ∧
        ∃ p D, S.piece k = some p ∧ p.terminalDisk = some D ∧ w = D.1 - z))
    | _ => False

/-- A way of length at most β P along the loop from t to u. -/
def LoopNear (β : ℝ) (t u : Fl S) : Prop :=
  ∃ w : (ST1.interfaceGraph S.map.1.val S.map.2).Walk t u, (w.length : ℝ) ≤ β * S.real.scale

/-- What holds in ONE scene which fits. N bounds the numbers of exceptions, of pieces and of lines. -/
structure Facts (N : ℕ) : Prop where
  pieces : ∀ a t, S.flag a = some t → a.1 < N
  consumers : ∀ k y n v, Slot S k y n v → k < N ∧ y < 2
  /-- One position, one label; one label, one position. -/
  portOne : ∀ k y p v v', (v,p) ∈ rim S k y → (v',p) ∈ rim S k y → v = v'
  portInj : ∀ k y p p' v, (v,p) ∈ rim S k y → (v,p') ∈ rim S k y → p = p'
  slotOne : ∀ k y n v v', Slot S k y n v → Slot S k y n v' → v = v'
  /-- The slots of a piece are used up from the active one outwards. -/
  slotDown : ∀ k y n m v, Slot S k y n v → m ≤ n → ∃ v', Slot S k y m v'
  slotBase : ∀ k y n v, Slot S k y n v → ∃ t, label S t = v
  fibre : ∀ t, {a | S.flag a = some t}.encard ≤ N
  /-- A contact without an open label stays in one piece, with few exceptions (ends of the slices of a ring). -/
  meet : ∃ E : Set Spot, E.encard ≤ N ∧ ∀ a ∉ E, ∀ t, S.flag a = some t → ∀ i c, S.flag c = some (ST1.across S.map.1.val i t) →
    (i = side S t → ¬ Op S t ∧ ¬ Op S (opp S t)) → ∃ c', c'.1 = a.1 ∧ S.flag c' = S.flag c
  /-- What lies on the other side of a label which the piece k uses up. -/
  beyond : ∀ t k y n c, Slot S k y n (label S t) → S.flag c = some (opp S t) →
    (∃ c', c'.1 = k ∧ S.flag c' = S.flag c) ∨ ∃ y' n', Slot S k y' n' (label S (opp S t))
  /-- Triangles at consecutive slots have a common corner. -/
  touch : ∀ k y n t u, Slot S k y n (label S t) → Slot S k y (n+1) (label S u) →
    ∃ t' u', label S t' = label S t ∧ label S u' = label S u ∧ (S.tile t' ∩ S.tile u').Nonempty

/-- What holds near a set which the block covers, and the lines. -/
structure Cover (N : ℕ) : Prop where
  seen : ∀ Z, S.Covers Z → ∀ t, (S.tile t ∩ pt '' Z).Nonempty → ∃ a, S.flag a = some t
  /-- The piece which uses the label up has a triangle. -/
  openSlot : ∀ Z, S.Covers Z → ∀ k y n t, Slot S k y n (label S t) → (∃ c u, c.1 = k ∧ S.flag c = some u) → (S.tile t ∩ pt '' Z).Nonempty →
    ∃ a y' p, S.flag a = some t ∧ Open S a y' p
  onLine : ∀ k y n v q p, Slot S k y n v → (v,p) ∈ port S q.1 true q.2 → ∃ σ w, Line S k y q σ w ∧ (n : ℤ) = σ * p + w
  signs : ∀ k y q σ w, Line S k y q σ w → σ = 1 ∨ σ = -1
  lines : ∀ k y, {l : (ℕ × ℕ) × ℤ × ℤ | Line S k y l.1 l.2.1 l.2.2}.encard ≤ N
end one

section two
variable (S S' : Scene)

/-- The piece number k is the same in both scenes: same flags, same rims, same slots, same gluing inside. -/
structure LocalRigid (N k : ℕ) : Prop where
  shape : ∀ n b, (S.flag (k,n,b)).map (fun t => (t.2,side S t)) = (S'.flag (k,n,b)).map fun t => (t.2,side S' t)
  same : ∀ n b n' b', S.flag (k,n,b) = S.flag (k,n',b') ↔ S'.flag (k,n,b) = S'.flag (k,n',b')
  rim : ∀ n b y p, Rim S (k,n,b) y p ↔ Rim S' (k,n,b) y p
  slots : ∀ y n, (∃ v, Slot S k y n v) ↔ ∃ v, Slot S' k y n v
  back : ∀ n b y m, Behind S (k,n,b) k y m ↔ Behind S' (k,n,b) k y m
  glue : ∀ y n y' n', Glued S k y n y' n' ↔ Glued S' k y n y' n'
  inner : ∃ E : Set Spot, E.encard ≤ N ∧ ∀ a ∉ E, a.1 = k → ∀ c, c.1 = k → ∀ i,
    (∀ t, S.flag a = some t → i = side S t → ¬ Op S t ∧ ¬ Op S (opp S t)) → (To S a i c ↔ To S' a i c)

/-- What the two scenes have in common between different pieces. -/
structure Cross : Prop where
  same : ∀ a c, a.1 ≠ c.1 → (S.flag a = S.flag c ↔ S'.flag a = S'.flag c)
  line : ∀ k y q σ w, Line S k y q σ w ↔ Line S' k y q σ w
end two

/-! Typical properties of the actual scene. -/

/-- With mass at least 1 - θ the scene has the property Q on the charts which protect Z, for large sizes. -/
def Likely (C : Case) (Z : Set ℂ) (bound : ℕ) (θ : ℝ≥0∞) (Q : Scene → Prop) : Prop :=
  ∀ᶠ j in atTop, C.stage bound j {s | s ∈ C.Protects Z ∧ ¬ Q (C.scene j s)} ≤ θ

/-- Few places of the rims near Z lie on a loop with at most δ P flags. -/
def LargeRims (Z : Set ℂ) (ε δ : ℝ) (S : Scene) : Prop :=
  ({a | S.Near Z a ∧ ∃ t, S.flag a = some t ∧ (∃ y p, Rim S a y p) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)}.encard : ℝ≥0∞) ≤
    ENNReal.ofReal (ε * S.real.scale)

/-- Flags of large loops which are near in the sphere are near on ONE loop. -/
def NearOnLoop (Z : Set ℂ) (δ β κ : ℝ) (S : Scene) : Prop :=
  ∀ t u, ¬ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale) → ¬ (S.loopSize u : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale) →
    (S.tile t ∩ pt '' Z).Nonempty → (∃ x ∈ S.tile t, ∃ y ∈ S.tile u, dist x y ≤ κ) → LoopNear S β t u

/-- The slot (y,n) of the piece k is given by two lines to two places which are near on one loop. -/
def TwoAt (S : Scene) (Z : Set ℂ) (β : ℝ) (k y : ℕ) (l l' : (ℕ × ℕ) × ℤ × ℤ) : Set ℕ :=
  {n | (∃ v, Slot S k y n v) ∧ ∃ (a a' : Spot) (p p' : ℕ) (t t' : Fl S), S.Near Z a ∧ a.1 = l.1.1 ∧ a'.1 = l'.1.1 ∧
    S.flag a = some t ∧ S.flag a' = some t' ∧ (label S t,p) ∈ rim S l.1.1 l.1.2 ∧ (label S t',p') ∈ rim S l'.1.1 l'.1.2 ∧
    (n : ℤ) = l.2.1 * p + l.2.2 ∧ (n : ℤ) = l'.2.1 * p' + l'.2.2 ∧ LoopNear S β t t'}

/-- Two different lines to one piece rarely give places which are near on one loop. -/
def LinesApart (Z : Set ℂ) (ε β : ℝ) (S : Scene) : Prop :=
  ∀ k y l l', Line S k y l.1 l.2.1 l.2.2 → Line S k y l'.1 l'.2.1 l'.2.2 → l ≠ l' →
    ((TwoAt S Z β k y l l').encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale)

/-- Short parts of a rim are small. -/
def PortMesh (Z : Set ℂ) (κ ρ : ℝ) (S : Scene) : Prop :=
  ∀ a a' y p p', a.1 = a'.1 → Rim S a y p → Rim S a' y p' → |(p : ℝ) - p'| ≤ ρ * S.real.scale → S.Near Z a →
    ∀ x ∈ S.spot a, ∀ x' ∈ S.spot a', dist x x' ≤ κ

/-- The label at a is used up in the block, and next to each of its slots, at distance at most ρ P, there is a slot with a triangle of the same piece behind it. -/
def Anchored (S : Scene) (ρ : ℝ) (a : Spot) : Prop := ∃ t, S.flag a = some t ∧ (∃ k y n, Slot S k y n (label S t)) ∧
  ∀ k y n, Slot S k y n (label S t) → ∃ m c, Behind S c k y m ∧ |(n : ℝ) - m| ≤ ρ * S.real.scale

/-- Few open places near Z are not anchored: tree parts of the disks are short. -/
def ShortTrees (Z : Set ℂ) (ε ρ : ℝ) (S : Scene) : Prop :=
  ({a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Anchored S ρ a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale)

theorem port_rim (S : Scene) {k y : ℕ} {e : ℕ × ℕ} (h : e ∈ port S k true y) : e ∈ rim S k y := by
  have h1 : port S k true y = ((S.piece k).map fun p => p.outputs[y]?.getD []).getD [] := by
    unfold port chartInterface Scene.piece blockPiece member
    cases (S.code.groups.getD S.block.val [])[k]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Option.getD_some]
      cases h : (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? <;> simp [h]
  rw [h1] at h
  unfold rim
  cases hp : S.piece k with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.map_some, Option.getD_some] at h ⊢
    have h2 := h
    split
    all_goals first
      | exact h2
      | (next e1 =>
          simp only [MosaicPiece.outputs, e1] at h2
          cases hw : p.after with
          | none => simp [hw] at h2
          | some w =>
            simp only [hw] at h2
            match y with
            | 0 => simp only [List.getElem?_cons_zero, Option.getD_some] at h2 ⊢; exact List.mem_of_mem_filter h2
            | 1 => simpa using h2
            | (n+2) => simp at h2)

theorem Open.toRim {S : Scene} {a : Spot} {y p : ℕ} (h : Open S a y p) : Rim S a y p := h.imp fun _ h => ⟨h.1, port_rim S h.2⟩

/-! Monotonicity in the number of exceptions. -/
theorem LocalRigid.mono {S S' : Scene} {N N' k : ℕ} (h : N ≤ N') (H : LocalRigid S S' N k) : LocalRigid S S' N' k :=
  { H with inner := by obtain ⟨E, h1, h2⟩ := H.inner; exact ⟨E, h1.trans (by exact_mod_cast h), h2⟩ }

theorem Facts.mono {S : Scene} {N N' : ℕ} (h : N ≤ N') (H : Facts S N) : Facts S N' :=
  { H with
    pieces := fun a t ha => (H.pieces a t ha).trans_le h
    consumers := fun k y n v hv => ⟨(H.consumers k y n v hv).1.trans_le h, (H.consumers k y n v hv).2⟩
    fibre := fun t => (H.fibre t).trans (by exact_mod_cast h)
    meet := by obtain ⟨E, h1, h2⟩ := H.meet; exact ⟨E, h1.trans (by exact_mod_cast h), h2⟩ }

theorem Cover.mono {S : Scene} {N N' : ℕ} (h : N ≤ N') (H : Cover S N) : Cover S N' :=
  { H with lines := fun k y => (H.lines k y).trans (by exact_mod_cast h) }

end CriticalFK.P2051
