import CriticalFK.I01DefsJoinedDisk
import CriticalFK.I01DefsFan

/-! Intrinsic hypothetical continuations of a full S03 disk. The same finite
fan interpreter is used in the original map and in the canonical capped disk.
Seed transport uses full disk darts and physical loop identities. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- A question to a disk: the source and finitely many target intervals, in boundary units.
These are query parameters, not new random targets. Several intervals are needed: the first target of
the pool lies in one of them, and the first target on a piece which is cut off in another one. So a question can
follow the targets of an entry in their order, also on a piece which starts at its own slot zero. -/
abbrev DiskEntry := ℝ × List (ℝ × ℝ)

/-- The place t lies in a target interval. Only intervals of positive length inside [0,1] count. -/
def DiskEntry.Asks (q : DiskEntry) (t : ℝ) : Prop :=
  ∃ w ∈ q.2, 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1 ∧ w.1 ≤ t ∧ t ≤ w.2

theorem DiskEntry.asks_one {s l r t : ℝ} (h0 : 0 ≤ l) (h : l < r) (h1 : r ≤ 1) :
    DiskEntry.Asks (s,[(l,r)]) t ↔ l ≤ t ∧ t ≤ r := by simp [DiskEntry.Asks,h0,h,h1]

def diskEntryQuery (i : ℕ) : DiskEntry :=
  let q := (Encodable.decode (α := ℚ × List (ℚ × ℚ)) i).getD (0,[(0,1)])
  (q.1,q.2.map fun w => ((w.1 : ℝ),(w.2 : ℝ)))

/-- Number of the question with source zero and the given target intervals. -/
def windowsCode (ws : List (ℚ × ℚ)) : ℕ := Encodable.encode ((0,ws) : ℚ × List (ℚ × ℚ))

@[simp] theorem diskEntryQuery_windowsCode (ws : List (ℚ × ℚ)) :
    diskEntryQuery (windowsCode ws) = (0,ws.map fun w => ((w.1 : ℝ),(w.2 : ℝ))) := by
  simp [diskEntryQuery,windowsCode]

def diskQueryCaller {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (u : Seeds) (q : DiskEntry) : FanCaller (ST1.representative J.sample.1) :=
  let c := freshCaller (J.sample,u) J.interior true
  { c with
    sourceIndex := ((cyclicSlot p q.1).map Fin.val).getD 0
    originalRim := J.interior.boundary
    eligible := J.interior.boundary.filter fun a => q.Asks ((J.interior.boundary.idxOf a : ℝ) / p)
    fresh := false }

/-- A hypothetical query explores the full original filling, with its one
private tape. Its descendants use the existing inherited/fresh-caller rule. -/
def diskQueryTree {p : ℕ} (D : S03.Disk p) (u : Seeds)
    (P unit : ℝ) (q : DiskEntry) : S12.PrimaryInput :=
  match joinedDisk D with
  | none => S12.emptyPrimary
  | some J => fun a =>
    match descendCaller (J.sample,u) (diskQueryCaller J u q) a with
    | none => .inl ()
    | some c => .inr (callerNode (J.sample,u) c (Encodable.encode a) P unit)

def diskFreshTree {p : ℕ} (D : S03.Disk p) (u : Seeds)
    (P unit : ℝ) : S12.PrimaryInput :=
  match joinedDisk D with
  | none => S12.emptyPrimary
  | some J => fun a =>
    match descendCaller (J.sample,u) (freshCaller (J.sample,u) J.interior true) a with
    | none => .inl ()
    | some c => .inr (callerNode (J.sample,u) c (Encodable.encode a) P unit)

/-- Re-identify a canonical capped-disk occurrence inside its original map.
Only occurrences of the disk are translated; cap occurrences have no image. -/
def translatedOccurrence {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (k : ℕ) : Option ℕ :=
  if h : ∃ a, sideNumber (J.interior.dart a) = k then
    some (sideNumber (D.dart h.choose)) else none

def translatedFlag {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (k : ℕ) : Option ℕ :=
  if h : ∃ a t v, J.interior.dart a = .inl t ∧ flagNumber t = k ∧
      D.dart a = .inl v then
    some (flagNumber h.choose_spec.choose_spec.choose) else none

def translatedLoop {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (k : ℕ) : Option ℕ :=
  if h : ∃ a t v, J.interior.dart a = .inl t ∧
      physicalLoopKey (ST1.representative J.sample.1) t = k ∧ D.dart a = .inl v then
    some (physicalLoopKey M h.choose_spec.choose_spec.choose) else none

/-- Boundary-set birth keys transform covariantly. Sorting happens after
transport, since the original occurrence numbering need not preserve order. Only the
keys which a disk of positive perimeter has (colour bit, 0, sorted boundary) are
transported: so two keys never get the same seeds, and the local tape is a tape of
independent uniforms (P563). Point disks read no seed. -/
def translatedBirth {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2) :
    List ℕ → Option (List ℕ)
  | color :: anchor :: boundary =>
    if color ≤ 1 ∧ anchor = 0 ∧ boundary ≠ [] ∧ boundary.Pairwise (· ≤ ·) then do
      let bs ← boundary.mapM (translatedOccurrence D J)
      pure ((if D.blue then color else 1-color) :: 0 :: bs.mergeSort (· ≤ ·))
    else none
  | _ => none

/-- Known physical coordinates are reused. Truly unused augmentation keys
come from the sixth supply, with a prefix encoding the whole disk birth key.
No complete ambient tape is inserted as a local payload. The loop of the cap has
no counterpart INSIDE the disk: its coin is private here as in the reference
law. The real direction of the entry is outside data (`callerMode`). -/
def localizedDiskSeeds {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1))
    (J : JoinedDisk D.filling.1 D.filling.2) : Seeds := fun key =>
  let fallback := augmentationSeed x.2
    [Encodable.encode D.key,key.1.val,Encodable.encode key.2.1] key.2.2
  if key.1 = 0 ∧ key.2.1 = [] then
    if key.2.2 = physicalLoopKey (ST1.representative J.sample.1) J.anchor then fallback
    else ((translatedLoop D J key.2.2).map (fun l => x.2 (0,[],l))).getD fallback
  else if key.1 = 1 ∨ key.1 = 2 then
    ((translatedBirth D J key.2.1).map (fun b => x.2 (key.1,b,key.2.2))).getD fallback
  else fallback

def embeddedDiskQuery {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1))
    (P unit : ℝ) (q : DiskEntry) : S12.PrimaryInput :=
  match joinedDisk D.filling.2 with
  | none => S12.emptyPrimary
  | some J => diskQueryTree D.filling.2 (localizedDiskSeeds x D J) P unit q

end CriticalFK.I01
