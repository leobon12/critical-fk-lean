import CriticalFK.P2069Plan
import CriticalFK.P2110
import CriticalFK.P1645Defs

/-! P2114: marked places have the same order (`P2069.Gap5`). The notions of the plan `P2114Plan`.
IDEA. Lengths of x and y are not comparable, but points of rings are: every height on a side and every position on a rim comes (outside of a null set) from ONE point of a ring d at the fraction c (`Here`), and the rings of x are the
rings of y (`P2067.rings_match`). The passage from a place of x to the place of y with the same ring point keeps the order (`Twinned`). A marked place is a cut in this dense ordered set.
* `Here v b l H d c`: at the caller b, at l (`none`: the rim, position H from the root; `some (s,t)`: the side s at the cut t, height H from the target) lies the point c of the ring d.
* `LReads`: the limits of the readings `P2069.Reads` in the tree, as functions of the cuts C of the clocks and rings. C is free, since the cuts of y near an exact cut come from no marks of x. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2114
open I01 P2069 P1995 P598 P2067 P1645
open P1153 (path)

/-! ## Cuts and values of a path -/

/-- The cut t is not after t'. -/
def Le (t t' : Cut) : Prop := t.1 < t'.1 ∨ t.1 = t'.1 ∧ (t.2 = true → t'.2 = true)

/-- The side s at the cut t. -/
def valAt (w : S12.SidePath) (s : F14.Side) (t : Cut) : ℝ := if t.2 then sideVal w s t.1 else Function.leftLim (sideVal w s) t.1

/-- The start of the clock. -/
def origin : Cut := (0,true)

/-- Position of the source on the rim, from the root. -/
def srcOf (p : S12.PrimaryNode) : ℝ := sourceOf p * perimOf p
/-- Position of the target on the rim, from the root: the left side follows the source (`P598.offset`). -/
def aimOf (p : S12.PrimaryNode) : ℝ := Int.fract (sourceOf p + sideOf p 0 0 / perimOf p) * perimOf p

/-- Height on the left side at the start of the position r of a rim of length L with the target T. -/
def fallLeft (L T r : ℝ) : ℝ := if r < T then T - r else T - r + L
def fallRight (L T r : ℝ) : ℝ := if T < r then r - T else r - T + L
def fall (s : F14.Side) (L T r : ℝ) : ℝ := match s with
  | .left => fallLeft L T r
  | .right => fallRight L T r

/-- Position on the rim of the disk behind a jump, of the height H on the side s of the parent; a and b are the heights of the side before and after the jump. -/
def onKid (s : F14.Side) (a b H : ℝ) : ℝ := match s with
  | .left => a - H
  | .right => H - b
/-- Position on the rim of the disk inside a ring, of the fraction c of the ring; L is its length. -/
def onRing (s : F14.Side) (L c : ℝ) : ℝ := match s with
  | .left => (1 - c) * L
  | .right => c * L

/-- The child n is born on the side s at the time τ; its sign is f, its length L. -/
def Kid (v : SurfaceInput) (b : S12.Address) (n : ℕ) (s : F14.Side) (τ : ℝ≥0) (f : Bool) (L : ℝ) : Prop :=
  BornAt v b n (ix s) τ ∧ ∃ c, nodeAt v (kid b n) = some c ∧ c.2.1 = f ∧ perimOf c = L

/-! ## Points of rings -/

/-- Where a place is in the limit: `none` on the rim, `some (s,t)` on the side s at the cut t. -/
abbrev At := Option (F14.Side × Cut)

/-- **At the caller b, at l, the place H is the point c of the ring d.** Only inner points of rings (0 < c < 1), and strict inequalities. -/
inductive Here (v : SurfaceInput) : S12.Address → At → ℝ → S12.Address → ℝ → Prop
  | blue {p c} : nodeAt v [] = some p → 0 < c → c < 1 → Here v [] none (c * perimOf p) [] c
  | red {p c} : nodeAt v [0] = some p → 0 < c → c < 1 → Here v [0] none ((1 - c) * perimOf p) [] c
  /-- the rim of the disk inside a ring is the ring -/
  | whole {b n s τ L c} : Kid v b n s τ true L → 0 < c → c < 1 → Here v (kid b n) none (onRing s L c) (kid b n) c
  | start {b p s r d c} : nodeAt v b = some p → Here v b none r d c → r ≠ aimOf p → Here v b (some (s,origin)) (fall s (perimOf p) (aimOf p) r) d c
  /-- the new slots of a ring; the slices are counted from the tip -/
  | ring {b p n s τ L c} : nodeAt v b = some p → Kid v b n s τ true L → 0 < c → c < 1 → Here v b (some (s,(τ,true))) (sideVal (path p) s τ - c * L) (kid b n) c
  | stay {b p s t t' H d c} : nodeAt v b = some p → Here v b (some (s,t)) H d c → Le t t' → (t'.1 : ℝ≥0∞) < lifeOf p → H < lowLim (path p) s t t' → Here v b (some (s,t')) H d c
  /-- the slots which a bridge cuts off -/
  | born {b p n s τ L H d c} : nodeAt v b = some p → Kid v b n s τ false L → Here v b (some (s,(τ,false))) H d c → sideVal (path p) s τ < H → H < valAt (path p) s (τ,false) →
      Here v (kid b n) none (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) H) d c

/-- d is a ring: the central loop or a positive child. -/
def IsRing (v : SurfaceInput) (d : S12.Address) : Prop := d = [] ∨ ∃ b n s τ L, d = kid b n ∧ Kid v b n s τ true L

/-! ## Three facts about one surface -/

/-- Points of different rings are different; a ring is run through once. -/
structure Apart (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  rings : ∀ d d', IsRing v d → IsRing v d' → d ≠ d' → ∀ c ∈ Ioo (0:ℝ) 1, ∀ c' ∈ Ioo (0:ℝ) 1, ringPath v D V d c ≠ ringPath v D V d' c'
  once : ∀ d, IsRing v d → InjOn (ringPath v D V d) (Ioo 0 1)

/-- The point q is the only one which lies in all sets A i with P i. -/
def Only (q : ST1.Sphere) {ι : Type} (P : ι → Prop) (A : ι → Set ST1.Sphere) : Prop := ∀ q', (∀ i, P i → q' ∈ A i) ↔ q' = q

/-- **The trunk is seen on the rings.** A bridge lands at an inner point of a ring, at the height which is left; a source which is not the root, and the target, are inner points of rings; the point of the sphere is the point of the trunk. -/
structure Land (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  jump : ∀ b p n s τ L, nodeAt v b = some p → Kid v b n s τ false L → ∃ d c, Here v b (some (s,(τ,false))) (sideVal (path p) s τ) d c ∧
    Only (ringPath v D V d c) (fun t : ℝ≥0 × ℝ≥0 => t.1 < τ ∧ τ < t.2 ∧ Alive v b t.2) fun t => trunk .marks v b t.1 t.2
  source : ∀ b p, nodeAt v b = some p → sourceOf p ≠ 0 → ∃ d c, Here v b none (srcOf p) d c ∧ Only (ringPath v D V d c) (fun t : ℝ≥0 => 0 < t ∧ Alive v b t) fun t => trunk .marks v b 0 t
  aim : ∀ b p, nodeAt v b = some p → ∃ d c, Here v b none (aimOf p) d c ∧ Only (ringPath v D V d c) (fun t : ℝ≥0 => Alive v b t) fun t => rest .marks v b t

/-- **The sides of the callers.** Almost every height comes from a ring or was there from the beginning; a side never creeps down below a level: it jumps, and the landing is a new minimum. -/
structure Sides (v : SurfaceInput) : Prop where
  arcs : ∀ b p s (t : Cut), nodeAt v b = some p → (t.1 : ℝ≥0∞) < lifeOf p → (t.2 = false → 0 < t.1) → ∀ h h' : ℝ, 0 ≤ h → h < h' → h' ≤ valAt (path p) s t →
    ∃ H ∈ Ioo h h', H < lowLim (path p) s origin t ∨ ∃ n τ L, Kid v b n s τ true L ∧ Le (τ,true) t ∧ sideVal (path p) s τ - L < H ∧ H < sideVal (path p) s τ ∧ H < lowLim (path p) s (τ,true) t
  dips : ∀ b p s (t₀ : ℝ≥0) (t : Cut), nodeAt v b = some p → (t.1 : ℝ≥0∞) < lifeOf p → Le (t₀,true) t → ∀ h : ℝ, lowLim (path p) s (t₀,true) t < h → h < sideVal (path p) s t₀ →
    ∃ n ρ L, Kid v b n s ρ false L ∧ t₀ < ρ ∧ Le (ρ,true) t ∧ sideVal (path p) s ρ < h ∧ sideVal (path p) s ρ < lowLim (path p) s (t₀,true) (ρ,false)
  pos : ∀ b p s (t : ℝ≥0), nodeAt v b = some p → (t : ℝ≥0∞) < lifeOf p → 0 < sideVal (path p) s t

/-! ## The places of x and of y -/

/-- d and d' are partners: the central loops, or positive children of partners which are born at one time. -/
def RingPair (v v' : SurfaceInput) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (d d' : S12.Address) : Prop :=
  (d = [] ∧ d' = []) ∨ ∃ b n n' s τ L L', Encodable.encode b < m ∧ d = kid b n ∧ d' = kid (φ b) n' ∧ Kid v b n s τ true L ∧ Kid v' (φ b) n' s (θ b τ) true L'

/-- The same place seen in the clock of the partner. -/
def shift (θ : ℝ≥0 ≃o ℝ≥0) : At → At := Option.map fun l => (l.1,(θ l.2.1,l.2.2))

/-- **The places of the callers of x with numbers below m are those of their partners in y, in the same order.** g changes the fractions of the rings. -/
structure Twinned (v v' : SurfaceInput) (γ γ' : S12.Address → ℝ → ST1.Sphere) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ) : Prop where
  ring : ∀ d d', RingPair v v' m φ θ d d' → RingMatch (γ d) (γ' d') (g d) ∧ ContinuousOn (g d) (Icc 0 1)
  there : ∀ b l H d c, Encodable.encode b < m → Here v b l H d c → ∃ H' d', RingPair v v' m φ θ d d' ∧ Here v' (φ b) (shift (θ b) l) H' d' (g d c)
  back : ∀ b l H' d' c', Encodable.encode b < m → Here v' (φ b) (shift (θ b) l) H' d' c' → ∃ H d c, RingPair v v' m φ θ d d' ∧ c' = g d c ∧ Here v b l H d c
  order : ∀ b l H₁ d₁ c₁ H₂ d₂ c₂ H₁' d₁' H₂' d₂', Encodable.encode b < m → Here v b l H₁ d₁ c₁ → Here v b l H₂ d₂ c₂ → RingPair v v' m φ θ d₁ d₁' → RingPair v v' m φ θ d₂ d₂' →
    Here v' (φ b) (shift (θ b) l) H₁' d₁' (g d₁ c₁) → Here v' (φ b) (shift (θ b) l) H₂' d₂' (g d₂ c₂) → (H₁ < H₂ ↔ H₁' < H₂')
  source : ∀ b p p', Encodable.encode b < m → nodeAt v b = some p → nodeAt v' (φ b) = some p' → (srcOf p = 0 ∧ srcOf p' = 0) ∨
    ∃ d d' c, RingPair v v' m φ θ d d' ∧ Here v b none (srcOf p) d c ∧ Here v' (φ b) none (srcOf p') d' (g d c)
  aim : ∀ b p p', Encodable.encode b < m → nodeAt v b = some p → nodeAt v' (φ b) = some p' →
    ∃ d d' c, RingPair v v' m φ θ d d' ∧ Here v b none (aimOf p) d c ∧ Here v' (φ b) none (aimOf p') d' (g d c)

/-! ## Limits of the readings -/

/-- Begin and end of the cut which a request names. -/
def endOf (r : MosaicRequest) (e : Bool) : MosaicTime := match r with
  | .sweep _ t t' | .chunk _ _ t t' | .central t t' => if e then t' else t
  | .terminal _ t => t
  | _ => if e then .stop else .start

/-- The numbers of the cuts which the marks give: times, and fractions of rings. -/
def cutsOf (q : MosaicRequests) (u : MosaicMarks) (i : ℕ) (e : Bool) : ℝ := ((q[i]?).map fun r => mosaicTime u (endOf r e)).getD 0

section
variable (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ)

/-- The time t of a request at the mosaic address A of the caller b is the cut c; a neutral mark is at the time C. Of the marks u only the ranks are used. -/
def TimeOf (C : ℝ) (A b : S12.Address) : MosaicTime → Cut → Prop
  | .start, c => c = origin
  | .stop, _ => False
  | .mark _ _ _, c => (c.1 : ℝ) = C ∧ c.2 = true
  | .beforeJump i, c => c.2 = false ∧ ∃ n k, JumpIs v q u i A b n k c.1
  | .afterJump i, c => c.2 = true ∧ ∃ n k, JumpIs v q u i A b n k c.1

/-- The first or last cut of the request number i. -/
def edgeOf (i : ℕ) (r : MosaicRequest) (e : Bool) : MosaicTime := match r with
  | .sweep _ t t' => if e then t' else t
  | .terminal _ t => t
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => if e then .afterJump i else .beforeJump i
  | _ => .stop

/-- **The tick is the cut c of the clock of the tree caller b**, before its end. -/
def TickIs (b : S12.Address) (t : Tick) (c : Cut) : Prop := Alive v b c.1 ∧ match t with
  | .start => c = origin
  | .first i => ∃ r, q[i]? = some r ∧ TreeName v r.address b ∧ TimeOf v q u (C i false) r.address b (edgeOf i r false) c
  | .last i => ∃ r, q[i]? = some r ∧ TreeName v r.address b ∧ TimeOf v q u (C i true) r.address b (edgeOf i r true) c

/-- The cut t of a ring is at the fraction c; a neutral mark is at the fraction x. -/
def FracOf (x : ℝ) : MosaicTime → ℝ → Prop
  | .start, c => c = 0
  | .stop, c => c = 1
  | .mark _ _ _, c => c = x ∧ 0 < c ∧ c < 1
  | _, _ => False

/-- The request i designates the child n of the tree caller b, born on the side s at the time τ. -/
def Picked (i : ℕ) (r : MosaicRequest) (b : S12.Address) (n : ℕ) (s : F14.Side) (τ : ℝ≥0) : Prop :=
  q[i]? = some r ∧ TreeName v r.address b ∧ JumpIs v q u i r.address b n (ix s) τ

/-- **Limits of the readings** `P2069.Reads`, in the unit of the scale: the place named by the spot has the number V at the tree caller b, read at l. -/
inductive LReads : Spot → S12.Address → Loc → ℝ → Prop
  | root {b p} : nodeAt v b = some p → LReads .root b .rim 0
  | full {b p} : nodeAt v b = some p → LReads .full b .rim (perimOf p)
  | source {b p} : nodeAt v b = some p → LReads .source b .rim (srcOf p)
  | target {b p} : nodeAt v b = some p → LReads .target b .rim (aimOf p)
  | loose {b p} : nodeAt v b = some p → LReads .loose b .rim (aimOf p)
  | low {b p s t₁ t₂ t₃ c₁ c₂ c₃} : nodeAt v b = some p → TickIs v q u C b t₁ c₁ → TickIs v q u C b t₂ c₂ → TickIs v q u C b t₃ c₃ → Le c₁ c₃ → Le c₃ c₂ →
      LReads (.low s t₁ t₂ t₃) b (.side s t₃) (lowLim (path p) s c₁ c₂)
  | slice {i r b p n s τ L c e} : r.isChunk = true → nodeAt v b = some p → Picked v q u i r b n s τ → Kid v b n s τ true L → FracOf (C i e) (endOf r e) c →
      LReads (.slice i e) b (.side s (.last i)) (sideVal (path p) s τ - c * L)
  | blue {i t t' e c p} : q[i]? = some (.central t t') → nodeAt v [] = some p → FracOf (C i e) (if e then t' else t) c → LReads (.blue i e) [] .rim (c * perimOf p)
  | red {i t t' e c p} : q[i]? = some (.central t t') → nodeAt v [0] = some p → FracOf (C i e) (if e then t' else t) c → LReads (.red i e) [0] .rim ((1 - c) * perimOf p)
  | inside {i r b n s τ L c e} : r.isChunk = true → Picked v q u i r b n s τ → Kid v b n s τ true L → FracOf (C i e) (endOf r e) c → LReads (.inside i e) (kid b n) .rim (onRing s L c)
  /-- on a side at the start; the target alone is at the target, and is read as the whole length -/
  | fall {s f b p y} : nodeAt v b = some p → LReads f b .rim y → y ≠ aimOf p → LReads (.fall s f) b (.side s .start) (fall s (perimOf p) (aimOf p) y)
  | aim {s b p} : nodeAt v b = some p → LReads (.fall s .target) b (.side s .start) (perimOf p)
  | stay {b p s t t' c c' f y} : nodeAt v b = some p → TickIs v q u C b t c → TickIs v q u C b t' c' → LReads f b (.side s t) y →
      (Le c c' ∧ y ≤ lowLim (path p) s c c' ∨ Le c' c ∧ y ≤ lowLim (path p) s c' c) → LReads (.stay t' f) b (.side s t') y
  | born {i r b p n s τ L f y} : nodeAt v b = some p → Picked v q u i r b n s τ → Kid v b n s τ false L → LReads f b (.side s (.first i)) y → sideVal (path p) s τ ≤ y →
      y ≤ valAt (path p) s (τ,false) → LReads (.born i f) (kid b n) .rim (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) y)
end

/-! ## Cuts of x and of y -/

/-- **The cuts C' of y are the cuts C of x**: requests of partners, times through θ, fractions through g. -/
structure CutPair (v v' : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (q' : MosaicRequests) (u' : MosaicMarks) (C' : ℕ → Bool → ℝ) (m : ℕ)
    (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ) : Prop where
  inj : ∀ b d, Encodable.encode b < m → Encodable.encode d < m → φ b = φ d → b = d
  tick : ∀ b t c', Encodable.encode b < m → TickIs v' q' u' C' (φ b) t c' → ∃ c, TickIs v q u C b t c ∧ c' = (θ b c.1,c.2)
  /-- jumps: the partner of the designated child is the designated child -/
  jump : ∀ i r' b n' s τ', Encodable.encode b < m → Picked v' q' u' i r' (φ b) n' s τ' → ∃ r n τ, Picked v q u i r b n s τ ∧ r.isChunk = r'.isChunk ∧ τ' = θ b τ ∧ φ (kid b n) = kid (φ b) n' ∧
    Encodable.encode (kid b n) < m
  slice : ∀ i r r' b n s τ e c', Encodable.encode b < m → r'.isChunk = true → Picked v q u i r b n s τ → q'[i]? = some r' → FracOf (C' i e) (endOf r' e) c' →
    ∃ c, FracOf (C i e) (endOf r e) c ∧ c' = g (kid b n) c
  central : ∀ i t₁ t₁', q'[i]? = some (.central t₁ t₁') → ∃ t t', q[i]? = some (.central t t') ∧ ∀ e c', FracOf (C' i e) (if e then t₁' else t₁) c' → ∃ c, FracOf (C i e) (if e then t' else t) c ∧ c' = g [] c

end CriticalFK.P2114
