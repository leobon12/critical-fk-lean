import CriticalFK.P965Moves
import CriticalFK.P965Signature
import CriticalFK.P551Stability
import CriticalFK.P873Stuff

/-! P965: the statements between the finite slot geometry, the limits of the integer readings and the boundary type.
A micro difference of two readings can only be harmless if it is eventually CONSTANT; so the limit statements speak about
`Sharp` differences: constant from some size on, or tending to plus or minus infinity. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P965
open I01 S08

def Sharp (y : ℕ → ℤ) : Prop := Fixed y ∨ Tendsto y atTop atTop ∨ Tendsto y atTop atBot

def Extraction {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p

/-- The clock cuts of the caller named `n`: its start, the ends of its sweeps, its stop, the two sides of a designated jump. -/
inductive IsCut (h : ℕ) (n : S12.Address) : MosaicTime → Prop
  | start : IsCut h n .start
  | sweep_first {t u} : .sweep n t u ∈ mosaicRequests h → IsCut h n t
  | sweep_last {t u} : .sweep n t u ∈ mosaicRequests h → IsCut h n u
  | stop {t} : .terminal n t ∈ mosaicRequests h → IsCut h n t
  | before {i r} : (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → IsCut h n (.beforeJump i)
  | after {i r} : (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → IsCut h n (.afterJump i)

/-- Least length of a side between two cuts, along a sequence of samples. -/
def lowAt (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime)
    (s : F14.Side) (j : ℕ) : ℤ :=
  low (X j) n (requestStep (X j) (P j) (mosaicRequests h) m n t) (requestStep (X j) (P j) (mosaicRequests h) m n u) s

/-- One caller: two least lengths of one side differ by an eventual constant or by a number which tends to infinity. -/
def LevelsSharp : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n s t u t' u', IsCut h n t → IsCut h n u → IsCut h n t' → IsCut h n u' →
        Sharp fun j => lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j -
          lowAt (fun j => p.finite j z.1) p.scale h z.2 n t' u' s j

def rimLen (x : PalmSample) (n : S12.Address) : ℤ := ((mosaicCaller x n).map fun c => (c.disk.boundary.length : ℤ)).getD 0
def sourceAt (x : PalmSample) (n : S12.Address) : ℤ := ((mosaicCaller x n).map fun c => (c.sourceIndex : ℤ)).getD 0
def targetAt (x : PalmSample) (n : S12.Address) : ℤ :=
  ((mosaicCaller x n).map fun c => (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active) : ℤ)).getD 0

/-- Inner bases of a ring which belong to outer bases with a number below `o`. -/
def innerBefore {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (o : ℕ) : ℕ :=
  ((List.finRange r.length).filter fun i => r.outerBase i = false ∧ r.baseIndex i < o).length

/-- `t` cuts the ring of the jump request number `i` of the caller `n`. -/
def RingCut (h i : ℕ) (n : S12.Address) (t : MosaicTime) : Prop :=
  (∃ ε, (mosaicRequests h)[i]? = some (.face n ε) ∧ (t = .start ∨ t = .stop)) ∨
  ∃ ε a b, (mosaicRequests h)[i]? = some (.chunk n ε a b) ∧ (t = a ∨ t = b)

/-- State and step at the designated jump number `i` of the caller `n`. -/
def jumpAt (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ)
    (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) : Prop :=
  mosaicState x n (requestStep x P (mosaicRequests h) m n (.beforeJump i)) = some z ∧
    (mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump i)]? = some e

/-- The caller `n'` is cut off from `n` at the designated jump number `i`. -/
def BornAt (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n n' : S12.Address) (i : ℕ)
    (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) : Prop :=
  jumpAt x P h m n i z e ∧ ∃ c, mosaicCaller x n = some c ∧ mosaicCaller x n' = some (detachedCaller x.2.1 c e)

/-- Marked places. `Mark … n none y`: `y j` is a position on the rim of the caller `n`. `Mark … n (some s) y`: `y j` is a
height on its side `s`, counted from the target. Positions pass from the rim to the two sides and, at a bridge, from
the side to the rim of the child. Inner and outer numbers of a ring never meet on one caller. -/
inductive Mark (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) :
    S12.Address → Option F14.Side → (ℕ → ℤ) → Prop
  | low {n s t u} : IsCut h n t → IsCut h n u → Mark X P h m n (some s) (lowAt X P h m n t u s)
  | slice {n s i t} {N : ℕ → ℕ} : RingCut h i n t →
      (∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (P j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) →
      Mark X P h m n (some s) fun j =>
        lowAt X P h m n (.beforeJump i) (.beforeJump i) s j + N j - ⌊(N j : ℝ) * mosaicTime m t⌋₊
  | source (n) : Mark X P h m n none fun j => sourceAt (X j) n
  | target (n) : Mark X P h m n none fun j => targetAt (X j) n
  | blue {a b t} : .central a b ∈ mosaicRequests h → (t = a ∨ t = b) →
      Mark X P h m [] none fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | red {a b t} : .central a b ∈ mosaicRequests h → (t = a ∨ t = b) →
      Mark X P h m [0] none fun j =>
        (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | ring {n n' i t} {y : ℕ → ℤ} : RingCut h i n t →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .face s runs ∧
        y j = (runs.sum : ℤ) - innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) →
      Mark X P h m n' none y
  | fall_left {n y} : Mark X P h m n none y →
      Mark X P h m n (some .left) fun j => (targetAt (X j) n - 1 - y j) % rimLen (X j) n
  | fall_right {n y} : Mark X P h m n none y →
      Mark X P h m n (some .right) fun j => (y j - targetAt (X j) n - 1) % rimLen (X j) n
  | born_left {n n' i y} {b : ℕ → ℕ} : Mark X P h m n (some .left) y →
      (∀ᶠ j in atTop, ∃ z e k, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .bridge .left k ∧
        b j = z.frame.left.length) → Mark X P h m n' none fun j => b j - 1 - y j
  | born_right {n n' i y} {b k : ℕ → ℕ} : Mark X P h m n (some .right) y →
      (∀ᶠ j in atTop, ∃ z e, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .bridge .right (k j) ∧
        b j = z.frame.right.length) → Mark X P h m n' none fun j => y j - (b j - k j)

/-- Two marked places on one rim, or on one side of one caller, have a sharp difference. -/
def PlacesSharp : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n s y y', Mark (fun j => p.finite j z.1) p.scale h z.2 n s y →
        Mark (fun j => p.finite j z.1) p.scale h z.2 n s y' → Sharp fun j => y j - y' j

/-- The labels at the places `f u, f (u+1), ..., f (v-1)` of a boundary. -/
def arc (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ) : List ℕ := (List.range' u (v - u)).map fun r => B[f r]?.getD 0

/-- The two interfaces of a slice of the central ring, on the rims of the two roots. -/
def CentralPlaces : Prop :=
  ∀ (x : PalmSample) (pair : EmbeddedDisk (ST1.representative x.2.1.1.1) × EmbeddedDisk (ST1.representative x.2.1.1.1)),
    embeddedCut (markedLoop x) = some pair →
    (∀ lo hi, lo ≤ hi → hi ≤ palmBlue x →
      ((centralPanel x).interface lo hi true).map Prod.fst = arc pair.1.boundary id lo hi ∧
      ((centralPanel x).interface lo hi false).map Prod.fst =
        arc pair.2.boundary (fun r => (palmRed x - r) % palmRed x) (innerBefore (centralPanel x) lo) (innerBefore (centralPanel x) hi)) ∧
    (0 < palmBlue x → innerBefore (centralPanel x) (palmBlue x) = palmRed x)

/-- The two interfaces of a slice of the ring of a step, on the rim of the inside and on the boundary of the survivor. The
label `ρ` of the base glued to the active slot is on neither boundary. A right ring is read backwards. -/
def FacePlaces : Prop :=
  ∀ (x : PalmSample) (n : S12.Address) (i : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) (e) (s : F14.Side) (runs : List ℕ),
    mosaicState x n i = some z → (mosaicTrace x n)[i]? = some e → e.step = .face s runs →
    (∃ ρ, ρ ∉ e.after.disk.boundary ∧ ∀ lo hi, lo ≤ hi → hi ≤ runs.length →
      ((facePanel x.2.1 z e).interface lo hi true).map Prod.fst =
        (if s = .left then List.range' lo (hi - lo) else List.range' (runs.length - hi) (hi - lo)).map
          (fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) ∧
      ((facePanel x.2.1 z e).interface lo hi false).map Prod.fst =
        if s = .left then arc e.child.boundary (fun r => (runs.sum - r) % runs.sum)
            (innerBefore (facePanel x.2.1 z e) lo) (innerBefore (facePanel x.2.1 z e) hi)
          else arc e.child.boundary (fun r => (runs.sum - r) % runs.sum)
            (runs.sum - innerBefore (facePanel x.2.1 z e) hi) (runs.sum - innerBefore (facePanel x.2.1 z e) lo)) ∧
    innerBefore (facePanel x.2.1 z e) runs.length = runs.sum ∧
    (2 ≤ runs.length → e.after.frame.active =
      e.after.disk.boundary[if s = .left then 0 else runs.length - 2]?.getD 0)

/-- Orientation and signature of the transport from the port `s` to the port `t`. -/
def transportRead (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (s t : BoundaryPort) : Bool × List (ℕ × ℤ) :=
  let rev := transportReversed (chartInterface x P h m s) (chartInterface x P h m t)
  (rev, transportSignature (chartInterface x P h m s) (chartInterface x P h m t) rev)

/-- The transports from the interfaces created by the pieces of one kind to all consuming interfaces settle. -/
def TransportsFixed (kind : MosaicRequest → Bool) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ i r k i' k', (mosaicRequests h)[i]? = some r → kind r = true →
        Fixed fun j => transportRead (p.finite j z.1) (p.scale j) h z.2 (i, true, k) (i', false, k')

/-- The boundaries which `portSignature` reads. -/
def portLabels (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : List (List ℕ) :=
  (chartPorts h true ++ chartPorts h false).map fun q => (chartInterface x P h m q).map Prod.fst

/-- The place of every end among the named labels of every interface settles. -/
def EndsFixed : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ r q last, Fixed fun j => place (portLabels (p.finite j z.1) (p.scale j) h z.2) r q last

end CriticalFK.P965
