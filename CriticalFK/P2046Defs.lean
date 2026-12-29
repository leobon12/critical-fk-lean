import CriticalFK.P1856Plan
import CriticalFK.P1294Defs
import CriticalFK.P1295Defs
import CriticalFK.P564Entries

/-! P2046, notions. The triangles of one disk are found by a finite table: rows with an address a below the entry, a window for the size
of the caller a next to its parent, and one ball for each stretch of the trace of a between two listed children. The rule explores the raw filling
(`Rule`); for an entry which continues an old list of targets the hint also gives rational approximations of finitely many labels. The table and the
labels are checked in the limit with the signature alone (`Shown`, `Guided`), so everything is said at samples. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856
open P564 (entryCaller entryTape)

/-! ### Tables and what they say about a finite map -/

/-- Address below the entry, window for the perimeter in units of the perimeter of the parent, balls. -/
abbrev Row := S12.Address × (ℚ × ℚ) × List RationalBall
abbrev Table := List Row

/-- The child number k of a is in the table. -/
def Listed (h : Table) (a : S12.Address) (k : ℕ) : Prop := ∃ w Bs, (a ++ [k],w,Bs) ∈ h

section Finite
variable {k : ℕ} (x : FiniteSample k)

/-- The first step of the caller c which cuts off a disk with size in the window. -/
def stepOf (c : FanCaller (ST1.representative x.1.1)) (w : ℚ × ℚ) : Option ℕ :=
  (callerTrace x c).findIdx? fun e => decide ((w.1 : ℝ) * c.disk.filling.1 < e.child.filling.1 ∧
    (e.child.filling.1 : ℝ) < w.2 * c.disk.filling.1)

/-- The steps which cut off the listed children. -/
def cuts (h : Table) (c : FanCaller (ST1.representative x.1.1)) (a : S12.Address) : Set ℕ :=
  {l | ∃ i w Bs, (a ++ [i],w,Bs) ∈ h ∧ stepOf x c w = some l}

/-- The state of the exploration before the step number l. -/
def stateAt (c : FanCaller (ST1.representative x.1.1)) (l : ℕ) : Option (PeelState (ST1.representative x.1.1)) :=
  if l = 0 then (c.target x).map fun t => ⟨c.disk,frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
  else ((callerTrace x c)[l-1]?).map (·.after)

/-- All listed steps with number less than l leave the side s in the disk. -/
def Stays (h : Table) (c : FanCaller (ST1.representative x.1.1)) (a : S12.Address) (l : ℕ)
    (s : S03.TutteSide (ST1.representative x.1.1)) : Prop :=
  s ∈ c.disk.sides ∧ ∀ i ∈ cuts x h c a, i < l → ∀ e, (callerTrace x c)[i]? = some e → s ∈ e.after.disk.sides

/-- s lies on the ring of the step e, and s' is a rim side of the disk inside the ring; between them there are only triangles with an outer base. -/
def Mate (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1))
    (s s' : S03.TutteSide (ST1.representative x.1.1)) : Prop :=
  s' ∈ e.child.sides ∧ ∃ (i i' : Fin (facePanel x z e).length) (t u : _), s = .inl t ∧ (facePanel x z e).flag i = some u ∧
    S03.triangleOf (ST1.representative x.1.1) t = S03.triangleOf (ST1.representative x.1.1) u ∧
    (facePanel x z e).outerBase i' = false ∧ (facePanel x z e).label i' = some (sideNumber s') ∧
    ∀ l, (i ≤ l ∧ l < i') ∨ (i' < l ∧ l ≤ i) → (facePanel x z e).outerBase l = true

/-- The step e glues s to another edge of the rim: s is in none of the two parts, and it is no side of a ring triangle. -/
def Glued (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1))
    (s : S03.TutteSide (ST1.representative x.1.1)) : Prop :=
  s ∉ e.child.sides ∧ s ∉ e.after.disk.sides ∧ crossedFlag s = none ∧ s ∈ z.disk.sides

/-- The table gives the ball B to the side s of the disk of the caller c, which stands at the address a; at most n steps down.
Either s is left by all listed steps: last ball. Or s is taken off before the next listed step, or glued by it: ball of this stretch.
Or s lies in the disk which a listed step cuts off, or on its ring: look there. -/
def At (h : Table) : ℕ → FanCaller (ST1.representative x.1.1) → S12.Address →
    S03.TutteSide (ST1.representative x.1.1) → RationalBall → Prop
  | 0, _, _, _, _ => False
  | n+1, c, a, s, B => ∃ w Bs, (a,w,Bs) ∈ h ∧
      ((Bs[(cuts x h c a).ncard]? = some B ∧ ∀ l, Stays x h c a l s) ∨
      (∃ l ∈ cuts x h c a, Bs[(cuts x h c a ∩ Iio l).ncard]? = some B ∧ Stays x h c a l s ∧
        ∀ z, stateAt x c l = some z → s ∉ z.disk.sides ∨ ∃ e, (callerTrace x c)[l]? = some e ∧ Glued x z e s) ∨
      ∃ i w' Bs' l z e s', (a ++ [i],w',Bs') ∈ h ∧ stepOf x c w' = some l ∧ stateAt x c l = some z ∧ (callerTrace x c)[l]? = some e ∧
        ((s' = s ∧ s ∈ e.child.sides) ∨ Mate x z e s s') ∧ At h n (detachedCaller x c e) (a ++ [i]) s' B)

/-- The table gives the ball B to the side s of the disk of the entry c. -/
def Gives (h : Table) (c : FanCaller (ST1.representative x.1.1)) (s : S03.TutteSide (ST1.representative x.1.1)) (B : RationalBall) : Prop :=
  ∃ n, At x h n c [] s B

end Finite

/-! ### Conditions in the limit -/

/-- What is used of the signature: mode of the entry, its continuation tree, places of the callers below it. -/
abbrev Look := EntryMode × S12.PrimaryInput × (S12.Address → ℕ → Bool)

def look (e : ℕ) (σ : LocalSignature) : Look := (σ.2.1.2.1 e,σ.2.1.2.2 e,fun a => σ.2.2 (Encodable.encode (Sum.inl (e,a) : RefineCode)))

/-- A set with these places lies in the closed ball. -/
def Within (w : ℕ → Bool) (B : RationalBall) : Prop :=
  ∀ i, Disjoint (ballUnion i) (Metric.closedBall (rationalCenter B) B.2.2) → w i = false

def pathOf : Unit ⊕ S12.PrimaryNode → S12.SidePath
  | .inl _ => GMCTilings.stepPath 0 fun _ => 0
  | .inr v => P1294.nodePath v

def lifeOf : Unit ⊕ S12.PrimaryNode → ℝ≥0∞
  | .inl _ => 0
  | .inr v => P1294.nodeLife v

/-- The jump number i is before the time q. -/
def Born (w : S12.SidePath) (D : ℝ≥0∞) (i : ℕ) (q : ℝ≥0) : Prop := ∃ s, P1294.RankedJump w D i s ∧ s < q

/-- The child number i of a is born before the child number j. -/
def Before (T : S12.PrimaryInput) (a : S12.Address) (i j : ℕ) : Prop :=
  ∃ s t : ℝ≥0, s < t ∧ P1294.RankedJump (pathOf (T a)) (lifeOf (T a)) i s ∧ P1294.RankedJump (pathOf (T a)) (lifeOf (T a)) j t

/-- The table is right for the limit. The window of a listed child holds no other child of the same parent; every child which is not
listed lies in the ball of the stretch in which it is born. -/
structure Shown (h : Table) (v : Look) : Prop where
  root : ∃ w Bs, ([],w,Bs) ∈ h
  once : (h.map Prod.fst).Nodup
  nodes : ∀ r ∈ h, 0 < P1295.nodePerim (v.2.1 r.1)
  closed : ∀ a i, Listed h a i → ∃ w Bs, (a,w,Bs) ∈ h
  window : ∀ a i p q Bs, (a ++ [i],(p,q),Bs) ∈ h → 0 < p ∧ ∀ j,
    if j = i then (p : ℝ) * P1295.nodePerim (v.2.1 a) < P1295.nodePerim (v.2.1 (a ++ [j])) ∧
      P1295.nodePerim (v.2.1 (a ++ [j])) < q * P1295.nodePerim (v.2.1 a)
    else P1295.nodePerim (v.2.1 (a ++ [j])) < p * P1295.nodePerim (v.2.1 a) ∨
      (q : ℝ) * P1295.nodePerim (v.2.1 a) < P1295.nodePerim (v.2.1 (a ++ [j]))
  balls : ∀ r ∈ h, r.2.2.length = {i | Listed h r.1 i}.ncard + 1 ∧ ∀ B ∈ r.2.2, 0 < B.2.2
  inside : ∀ r ∈ h, ∀ j B, ¬ Listed h r.1 j → r.2.2[{i | Listed h r.1 i ∧ Before v.2.1 r.1 i j}.ncard]? = some B →
    Within (v.2.2 (r.1 ++ [j])) B

/-! ### Labels of an entry which continues an old list -/

/-- Fresh, the two sign bits, approximate labels, their precision. -/
abbrev Guide := (Bool × Bool × Bool) × List ℚ × ℚ

/-- The mode with the approximate labels; all later labels are off the rim. -/
def modeOf (g : Guide) : EntryMode := (g.1.1,g.1.2,fun j => .inr (((g.2.1[j]?).map fun r : ℚ => (r : ℝ)).getD 1),fun _ => .inl ())

/-- All callers from the entry down to a continue the list of the entry. -/
def Old (T : S12.PrimaryInput) (a : S12.Address) : Prop := ∀ i ≤ a.length, I01.nodeSource (T (a.take i)) = 0

def labelsOf : Unit ⊕ S12.PrimaryNode → ℕ → Unit ⊕ ℝ
  | .inl _ => fun _ => .inl ()
  | .inr v => P1294.nodeLabels v

/-- The approximate labels lead the exploration the same way until all listed children are cut off. -/
structure Guided (h : Table) (g : Guide) (v : Look) : Prop where
  sign : g.1 = if v.1.1 then (true,v.1.2.1) else (false,false,false)
  tol : 0 < g.2.2
  close : v.1.1 = false → ∀ (j : ℕ) (y : ℚ), g.2.1[j]? = some y → ∃ r : ℝ, v.1.2.2.1 j = .inr r ∧ |r - y| < g.2.2 ∧ (g.2.2 : ℝ) < r ∧ r < 1 - g.2.2
  between : v.1.1 = false → ∀ (j : ℕ) (y : ℚ), g.2.1[j]? = some y → ∃ (l l' : ℕ) (s t : ℝ), v.1.2.2.1 l = .inr s ∧ v.1.2.2.1 l' = .inr t ∧ s < y ∧ y < t
  apart : v.1.1 = false → ∀ r ∈ h, Old v.2.1 r.1 → ∀ j < g.2.1.length, ∀ l s t, v.1.2.2.1 j = .inr s → v.1.2.2.1 l = .inr t →
    |s - t| ≤ 2 * g.2.2 → onRim (labelsOf (v.2.1 r.1) j) = onRim (labelsOf (v.2.1 r.1) l)
  seen : v.1.1 = false → ∀ r ∈ h, Old v.2.1 r.1 → ∃ j < g.2.1.length, onRim (labelsOf (v.2.1 r.1) j) = true
  room : v.1.1 = false → ∀ r ∈ h, Old v.2.1 r.1 → ∀ i, Listed h r.1 i → ∃ q : ℝ≥0,
    Born (pathOf (v.2.1 r.1)) (lifeOf (v.2.1 r.1)) i q ∧ ∀ t < q, ∀ o,
      3 * (g.2.2 : ℝ) * P1295.nodePerim (v.2.1 []) ≤ pathOf (v.2.1 r.1) t o

/-- Nothing: there is no such entry. Else a table and a guide. -/
abbrev Hint := Option (Table × Guide)

def Fits (n : ℕ) : Hint → Look → Prop
  | none, v => v.2.1 [] = .inl ()
  | some (h,g), v => Shown h v ∧ Guided h g v ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1)

/-! ### The rule -/

/-- Place in the block and number of the side in the disk. -/
abbrev Slots := List ((ℕ × ℕ) × ℕ)

def grow (B : RationalBall) : RationalBall := (B.1,B.2.1,4 * B.2.2)

def ballsOf (h : Table) : List RationalBall := h.flatMap (·.2.2)

/-- The balls which the table gives to the side number n of the raw filling F with the tape u. -/
def Ruled (h : Table) (g : Guide) (F : S08.Filling) (u : Seeds) (n : ℕ) (B : RationalBall) : Prop :=
  ∃ J, joinedDisk F.2 = some J ∧ ∃ s, J.interior.sides[n]? = some s ∧
    Gives (J.sample,entryTape J u (modeOf g)) h (entryCaller J (entryTape J u (modeOf g)) (modeOf g)) s B

def ruleOf (F : Option S08.Filling) (P : Slots) (u : Seeds) : Hint → List Entry
  | none => []
  | some (h,g) => match F with
    | none => []
    | some F => P.flatMap fun q => (ballsOf h).filterMap fun B => if Ruled h g F u q.2 B then some (q.1,grow B) else none

end CriticalFK.P2046
