import CriticalFK.ST4Finite
import CriticalFK.I01DefsSegments
import CriticalFK.S19DefsCircuits
import CriticalFK.S19DefsAnalysis

/-! Balanced recursion in the original sphere, with its original uniformization.
The same recursive code is used for every descendant; directions are not redrawn
when the recursion enters a child. The two root tapes are disjoint. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

abbrev EmbeddedCode {n : ℕ+} (M : ST1.Decorated n) := F14.DiskCode × EmbeddedDisk M

/-- Full detached fillings in chronological order, then the stopped survivor. -/
def balancedFillings {n : ℕ+} {M : ST1.Decorated n} (p : ℕ) :
    ℕ → F14.DiskCode → EmbeddedDisk M → List (EmbeddedCode M)
  | 0, c, T => [(c,T)]
  | fuel+1, c, T =>
    if F14.InBand p c.perimeter ∧ c ≠ .point then
      match embeddedSplit c T with
      | none => [(c,T)]
      | some q =>
        let children := match c with
          | .bridge a b => if a.perimeter ≤ b.perimeter then (q.1,q.2) else (q.2,q.1)
          | _ => q
        (c.detached,children.1) :: balancedFillings p fuel c.retained children.2
    else [(c,T)]

def balancedChildren {n : ℕ+} {M : ST1.Decorated n} (z : EmbeddedCode M) :
    List (EmbeddedCode M) :=
  (balancedFillings z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2).filter
    (fun q => 0 < q.1.perimeter)

/-- Finite preorder, including the last survivor at each recursive stop.
The fuel is a bound on code nodes, not a probabilistic cutoff. -/
def balancedNodes {n : ℕ+} {M : ST1.Decorated n} :
    ℕ → EmbeddedCode M → List (EmbeddedCode M)
  | 0, _ => []
  | fuel+1, z => z :: (balancedChildren z).flatMap (balancedNodes fuel)

/-- Both perimeters of the loop of `t` lie between `B/(m+1)` and `(m+1) B`; `t` has bit false. -/
def CentralFlag {n : ℕ} (c : ST1.F (ST4.size n)) (m : ℕ) (t : ST1.Flag (ST4.size n)) : Prop :=
  let M := ST1.representative c
  let L := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t
  t.2 = false ∧
    S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) (n+1) (S03.bluePerimeter M L) ∧
    S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) (n+1) (S03.redPerimeter M L)

def centralFlags {n : ℕ} (c : ST1.F (ST4.size n)) (m : ℕ) : List (ST1.Flag (ST4.size n)) :=
  (Finset.univ.filter (CentralFlag c m)).toList

/-- The start of the recursion, Lemma 10.7 and Corollary 5.19 (pp. 176, 85): a uniform link of the central
loops, that is of the loops in the first nonempty window; the root link if there is none. The loop through
the root itself is typically microscopic (`P526.root_escapes`). The key `(3,[],1)` is read nowhere else. -/
def centralStart {n : ℕ} (x : FiniteSample n) : ST1.Flag (ST4.size n) :=
  if h : ∃ m, centralFlags x.1.1 m ≠ [] then
    let l := centralFlags x.1.1 (Nat.find h)
    l.getD ⌊x.2 (3,[],1) * l.length⌋₊ (ST1.root _,false)
  else (ST1.root _,false)

def rootBalancedCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  let m := markedLoop ⟨n, x, centralStart x⟩
  match embeddedCut m with
  | none => []
  | some q => [
      (diskCode q.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),q.1),
      (diskCode q.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),q.2)]

def sphereBalancedCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  (rootBalancedCodes x).flatMap fun z =>
    (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

def originalDrawsAdvance {n : ℕ} (s : ST1.Sample (ST4.size n))
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative s.1))
    (w : PolygonalCode) : Prop :=
  let place := ST4.uniformization (ST1.representative s.1).1 s.2
  w.Valid s ∧ polygonalPoint s (place T.tip) w 0 = place T.tip ∧
    polygonalPoint s (place T.tip) w 1 = place U.tip ∧
    range (fun t : unitInterval => polygonalPoint s (place T.tip) w t) ⊆
      place '' advanceRegion c T

def originalAdvanceCode {n : ℕ} (s : ST1.Sample (ST4.size n))
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative s.1)) : PolygonalCode :=
  if h : ∃ l, ∃ w : PolygonalCode, w.length = l ∧ originalDrawsAdvance s c T U w then
    let l := Nat.find h
    if he : ∃ k, ∃ w : PolygonalCode, Encodable.decode k = some w ∧
        w.length = l ∧ originalDrawsAdvance s c T U w then
      (Encodable.decode (α := PolygonalCode) (Nat.find he)).getD []
    else []
  else []

/-- Chronological drawing in the original triangulation, normalized by T(p).
No new cap uniformization is used for this sphere reader. -/
def originalTrunkPoint {n : ℕ} (s : ST1.Sample (ST4.size n))
    (z : EmbeddedCode (ST1.representative s.1)) (t : ℝ) : ST1.Sphere :=
  let states := embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2
  let u := max 0 (min ((states.length-1 : ℕ) : ℝ) (F14.segmentBudget z.1.perimeter*t))
  let i := min ⌊u⌋₊ (states.length-2)
  let T := states[i]?.getD z.2
  let U := states[i+1]?.getD T
  let place := ST4.uniformization (ST1.representative s.1).1 s.2
  polygonalPoint s (place T.tip)
    (originalAdvanceCode s ((F14.DiskCode.retained^[i]) z.1) T U) (u-i)

def originalTrunk {n : ℕ} (s : ST1.Sample (ST4.size n))
    (z : EmbeddedCode (ST1.representative s.1)) : S19.Trunk where
  curve := if h : Continuous (originalTrunkPoint s z) then ⟨_,h⟩
    else ContinuousMap.const _ (originalTrunkPoint s z 0)
  lifetime := (S19.balancedSegment z.1).word.length / (F14.segmentBudget z.1.perimeter : ℝ)
  band := ⌊Real.log (perimeterUnit n / z.1.perimeter)⌋₊

def sphereTrunks {n : ℕ} (x : FiniteSample n) : List S19.Trunk :=
  (sphereBalancedCodes x).map (originalTrunk x.1)

/-- Adapter to the owner's reader. Its seed argument is sampled once under
seedsLaw, not universally asserted to have typical probabilistic behavior. -/
def trunkReader (u : Seeds) (n : ℕ) : S19.TrunkReader n where
  trunks s := sphereTrunks (s,u)
  blue s i t := siteDart n (blueRepresentative s ((sphereTrunks (s,u))[i].curve t))

/-- Exact sample event for the owner's approximation predicate. -/
def trunkApproximation (n : ℕ) (ε : ℝ) (K M : ℕ) : Set (FiniteSample n) :=
  {x | x.1 ∈ S19.ApproximationEvent (trunkReader x.2 n) (b n) ε K M}

theorem trunkReader_trunks (u : Seeds) (n : ℕ) (s : ST1.Sample (ST4.size n)) :
    (trunkReader u n).trunks s = sphereTrunks (s,u) := rfl

end CriticalFK.I01
