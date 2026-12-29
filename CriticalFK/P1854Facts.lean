import CriticalFK.P1854Defs
import CriticalFK.P1853Disk
import CriticalFK.P1853Ends
import CriticalFK.P650Plan

/-! P1854: what holds almost surely for scene and tapes, and what the exploration read from them has to satisfy. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open S44 (levelLaw)
open S48 (Rim)
open S04 (boundaryLabel)

/-! ### One disk -/

/-- **From the time t on the branch b' is the branch b**, seen through the charts f of b and f' of b'; lengths and times are multiplied by r. -/
structure Follows {X : Type} (r : ℝ) (f f' : ℂ → X) (t : ℝ≥0) (b b' : S07.CriticalBranch) : Prop where
  life : (S07.branchPath b').1 = t + ENNReal.ofReal r * (S07.branchPath b).1
  sides : ∀ a u, S07.sidePath (S07.branchPath b') a (t + Real.toNNReal r * u) = r * S07.sidePath (S07.branchPath b) a u
  trunk : ∀ u a, S07.IsJump (S07.branchPath b) (u,a) →
    f' (b'.exploration.geometry.trunk (t + Real.toNNReal r * u)) = f (b.exploration.geometry.trunk u)
  parts : ∀ u a c, S07.IsJump (S07.branchPath b) (u,a) → S07.jumpComponent b u a = some c →
    ∃ c', S07.jumpComponent b' (t + Real.toNNReal r * u) a = some c' ∧ c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧
      c'.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧ f' '' (c'.chart '' Metric.ball 0 1) = f '' (c.chart '' Metric.ball 0 1)

/-- The disk of length 1 scaled to the length r. -/
def scaled (r : ℝ) (d : S05.D) : S05.D := (S08.scaleDisk (r ^ 2) d.1,d.2)

/-- A sample of P650: one step with its pieces, and the order of the jumps by size. -/
structure StepFacts (w : P650.Smp) : Prop where
  step : S48.StepGeometry (P650.step w)
  regular : S07.CornerRegular (P650.path w)
  target : S07.sidePath (P650.path w) .left 0 = w.1.2.1
  fits : ∀ n c, P650.pc w n = some c → P650.Fits w n c ∧ P650.KidOK w n
  hang : ∀ n j c, S07.jumpEnumeration (P650.path w) n = some j → P650.pc w n = some c → c.image 0 = (P650.br w).exploration.geometry.trunk j.1
  sizes : ∀ i, ∃ j, S07.jumpEnumeration (P650.path w) (S48.bySize (P650.path w) i) = some j ∧
    {l | S07.IsJump (P650.path w) l ∧ |S07.sideJump (P650.path w) j.2 j.1| < |S07.sideJump (P650.path w) l.2 l.1|}.encard = i ∧
    ∀ l, S07.IsJump (P650.path w) l → |S07.sideJump (P650.path w) l.2 l.1| = |S07.sideJump (P650.path w) j.2 j.1| → l = j

/-- A target at the position p in the disk d with the field h: the exploration is good, also in the disk scaled to the length r, and there it is the
same exploration in other units. -/
structure RayFacts (d : S05.D) (h : Fld dWin) (p r : ℝ) : Prop where
  disk : P1863.GoodDisk (scaled r d).1
  good : P231.GoodNode 0 (S07.freshMarked (scaled r d) p) h
  units : Follows r id id 0 (ray d h p) (ray (scaled r d) h p)
  /-- The lengths of the sides start at the position of the target. -/
  begins : S07.sidePath (S07.branchPath (ray d h p)) .left 0 = p ∧ S07.sidePath (S07.branchPath (ray d h p)) .right 0 = 1 - p

/-- **A second target at the position p**, which stays on the piece of a negative jump: before the jump the two explorations have the same increments, after
it the one towards p is the exploration in the piece, from the closing point to the place of p on the rim of the piece. -/
def ForkFacts (w : P650.Smp) (p : ℝ) : Prop :=
  ∀ n j, S07.jumpEnumeration (P650.path w) n = some j → S07.sideJump (P650.path w) j.2 j.1 < 0 →
    let R := (Rim.whole []).pass (P650.path w) j.1 j.2 [0]
    R.birth = [] → p ∈ Ioo R.lo R.hi →
      Follows |S07.sideJump (P650.path w) j.2 j.1| (P650.cht w n) id j.1 (ray (P650.dsk w n) (P650.fld w n) (R.own p)) (ray w.1.1 w.1.2.2 p) ∧
      ∀ a, ∀ t < j.1, S07.sidePath (S07.branchPath (ray w.1.1 w.1.2.2 p)) a t - S07.sidePath (S07.branchPath (ray w.1.1 w.1.2.2 p)) a 0 =
        S07.sidePath (P650.path w) a t - S07.sidePath (P650.path w) a 0

/-- **All addresses of both sides.** -/
structure NodesAt (S : Scene) (τ : Tapes) : Prop where
  step : ∀ A, StepFacts (smpAt S τ A)
  ray : ∀ A j, (giftAt S τ A).Left (τ A.1).1 j →
    RayFacts ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j) (lenAt S τ A)
  fork : ∀ A j, (giftAt S τ A).Left (τ A.1).1 j → j ≠ (giftAt S τ A).first (τ A.1).1 → ForkFacts (smpAt S τ A) ((giftAt S τ A).place (τ A.1).1 j)
  unit : ∀ b a j, (τ b).1 a j ∈ Ioo (0 : ℝ) 1
  distinct : ∀ b a, Function.Injective ((τ b).1 a)
  dense : ∀ b a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, (τ b).1 a (n+1) ∈ Ioo u v

/-! ### The laws along a tape -/

/-- The strict past of an address, as far as the disk and its field do not depend on it: rim, length, sign; all marks; the spare variables which are not used yet. -/
def rest (ζ : Seed) (a : List ℕ) : ((P908.Coord × ℝ × Bool) × P660.Marks) × Spares :=
  (((P908.toCoord (gift ζ.1 ζ.2 a).rim,(gift ζ.1 ζ.2 a).size,(gift ζ.1 ζ.2 a).plus),ζ.2.1),
    fun b => if b.length < a.length then fun _ => (((0,0,0),1),(0,0)) else ζ.2.2 b)
/-- What the chart of the disk shows: the disk, and the values of the map on a dense sequence of the disk. -/
def shown (ζ : Seed) (a : List ℕ) : (S05.D × (ℕ → ℂ)) × (P908.Coord × ℝ × Bool) :=
  (((gift ζ.1 ζ.2 a).disk,fun i => (gift ζ.1 ζ.2 a).view (P650.dpt i)),
    (P908.toCoord (gift ζ.1 ζ.2 a).rim,(gift ζ.1 ζ.2 a).size,(gift ζ.1 ζ.2 a).plus))

/-- **The laws at one address.** `free`: disk and field are a critical disk and a free field, independent of the rest. `fresh`: the field is independent of the
disk together with its place. `next`: the sample at the address, together with a target which is left and not the first one, has no singular part. -/
structure ChainAt (a : List ℕ) : Prop where
  free : AEMeasurable (fun ζ : Seed => (((gift ζ.1 ζ.2 a).disk,(gift ζ.1 ζ.2 a).field),rest ζ a)) seedLaw ∧
    seedLaw.map (fun ζ => (((gift ζ.1 ζ.2 a).disk,(gift ζ.1 ζ.2 a).field),rest ζ a)) = germLaw.prod (seedLaw.map fun ζ => rest ζ a)
  fresh : AEMeasurable (fun ζ : Seed => ((gift ζ.1 ζ.2 a).field,shown ζ a)) seedLaw ∧
    seedLaw.map (fun ζ => ((gift ζ.1 ζ.2 a).field,shown ζ a)) = (levelLaw 0).prod (seedLaw.map fun ζ => shown ζ a)
  sample : AEMeasurable (fun ζ : Seed => (smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).size)) seedLaw ∧
    seedLaw.map (fun ζ => (smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).size)) ≪ P650.law.prod (seedLaw.map fun ζ => (gift ζ.1 ζ.2 a).size)
  next : ∀ j, (seedLaw.restrict {ζ | (gift ζ.1 ζ.2 a).Left ζ.2.1 j ∧ j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1}).map
      (fun ζ => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size)) ≪
    (P650.law.prod unif).prod (seedLaw.map fun ζ => (gift ζ.1 ζ.2 a).size)

/-! ### The scene -/

/-- `K13.fieldPair` for the marked sphere with its height. -/
def fieldOf (e : K13.Sphered) : Measure (K13.Sphered × S10.AuxiliaryField) := K13.fieldPair (fun _ => .inl (),(e,fun _ _ => false))
/-- The point of the central loop from which all lengths count. -/
def rootPoint (S : Scene) (b : Bool) : Sph := S.side b (S11.closedRetraction (S.germ b).1.2)

/-- What holds for almost every scene. -/
structure Shape (S : Scene) : Prop where
  len : 0 < S.len
  disk : ∀ b, (S.germ b).1.2 ∈ S04.boundaryCircle ∧ S04.CircleLength (S.germ b).1.1.2.2 1
  weld : ∀ t, S.side false (S11.closedRetraction (boundaryLabel (S.germ false).1.1.2.2 (S.germ false).1.2 t)) =
    S.side true (S11.closedRetraction (boundaryLabel (S.germ true).1.1.2.2 (S.germ true).1.2 (-t)))
  central : ∃ w, S11.comparisonWalls S.field S.wall = some w ∧ S10.WallParity false w ∧
    w.loop.trace = K13.frame S.face.1.1 '' S.face.1.2.1.trace
  roots : ∀ b, K13.IsRoot S.bare (!b) (rootOf S b)
  cells : ∀ τ b, Cell S τ (b,[]) (rootOf S b)

/-- **The law of a scene.** `field`: J' is drawn like the added field, given E.1. `disks`: length and root disks are those of the pair of fans. `free`: the fields in
the root disks are free, independent of the disks and their places. `turned`: the common root of the two disks is uniform on the central loop, given all else. -/
structure IsScene (Λ : Measure Scene) : Prop where
  prob : IsProbabilityMeasure Λ
  field : Λ.map (fun S => (S.face,S.field)) = (Λ.map Scene.face).bind fieldOf
  sphere : Λ.map Scene.face ≪ I01.pairContinuumClass
  disks : Λ.map (fun S => (S.len,fun b => (S.germ b).1)) = S48.mixedLength.prod (Measure.pi fun _ => S05.K 2 1)
  free : Λ.map (fun S => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2)) =
    (Λ.map fun S => (S.len,(fun b => (S.germ b).1),S.side)).prod (Measure.pi fun _ => levelLaw 0)
  turned : (Λ.prod unif).map (fun p => (p.1.turn p.2,p.2)) = Λ.prod unif
  shape : ∀ᵐ S ∂Λ, Shape S

/-! ### The callers -/

/-- Direction bit of an address: the coin at the two roots, else the loop was found on the right side. -/
def upAt (S : Scene) (τ : Tapes) (A : Adr) : Bool :=
  match A.2.getLast? with
  | none => coin S
  | some i => match S07.jumpEnumeration (P650.path (smpAt S τ (A.1,A.2.dropLast))) (S48.bySize (P650.path (smpAt S τ (A.1,A.2.dropLast))) i) with
    | none => false
    | some j => decide (0 < S07.sideJump (P650.path (smpAt S τ (A.1,A.2.dropLast))) j.2 j.1 ∧ j.2 = .right)

/-- **The births of the pair of fans are the callers of J'.** -/
structure CallersAt (S : Scene) (τ : Tapes) : Prop where
  named : ∀ A, BornAt S τ A → ∃ n, Named S τ A n
  once : ∀ A B n, BornAt S τ A → BornAt S τ B → Named S τ A n → Named S τ B n → A = B
  onto : ∀ n, K13.Met S.bare n → ∃ A, BornAt S τ A ∧ Cell S τ A n
  root : ∀ b, Named S τ (b,[]) (rootOf S b)
  up : ∀ b a i n, BornAt S τ (b,a ++ [i]) → Named S τ (b,a ++ [i]) n → (giftAt S τ (b,a ++ [i])).plus = true →
    (K13.caller S.bare n).interiorSide = upAt S τ (b,a ++ [i])

/-! ### Charts which do not show the marks -/

/-- The first address whose domain is the caller n. -/
def firstCell (S : Scene) (τ : Tapes) (n : ℕ) : Option Adr :=
  if h : ∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n then some (Nat.find_spec h).choose else none
/-- The chart of the caller n, taken from the tape τ. -/
def pick (S : Scene) (τ : Tapes) (n : ℕ) : S11.QuantumChart :=
  match firstCell S τ n with
  | some A => chartAt S τ A
  | none => ⟨(0,0,0),ContinuousMap.const _ pole⟩
def baseOf (S : Scene) (τ : Tapes) : K13.Base := (S.field,S.real,S.wall,pick S τ)
/-- Source and targets at the fractions x of the rim, counted from the point 1. -/
def endsOf (ν : Measure ℂ) (x : ℕ → ℝ) : S11.CallerEndpoints :=
  if P1853.GoodRim ν then (boundaryLabel ν 1 (x 0),fun j => boundaryLabel ν 1 (x (j+1))) else (0,fun _ => 0)
/-- Numbers for the ends of all callers. -/
abbrev Numbers := ℕ → ℕ → ℝ
def numbersLaw : Measure Numbers := Measure.infinitePi fun _ => Measure.infinitePi fun _ => unif
def dataOf (S : Scene) (τ : Tapes) (x : Numbers) (ρ : Sph) : K13.Data := ((baseOf S τ,fun n => endsOf (pick S τ n).disk.2.2 (x n)),ρ)
/-- Where the closing point of the birth A lies on the rim of the chart of its caller: length from the point 1. The chart comes from another scene and tape. -/
def touchLabel (S : Scene) (τ : Tapes) (S' : Scene) (τ' : Tapes) (A : Adr) : ℝ :=
  match number S τ A with
  | none => 0
  | some n => S04.lengthTurn (pick S' τ' n).disk.2.2 1 ((pick S' τ' n).inverse (emb S τ A (giftAt S τ A).disk.2))

/-- **Charts, numbers and lengths are random variables, and the charts are those of critical disks with a free field.** -/
structure ChartLaws (Λ : Measure Scene) : Prop where
  picks : ∀ n, AEMeasurable (fun p : Scene × Tapes => pick p.1 p.2 n) (Λ.prod tapesLaw)
  birth : ∀ n, K13.BirthMarginal ((Λ.prod tapesLaw).map fun p => (K13.alone (K13.withBase (baseOf p.1 p.2))).1) n
  root : AEMeasurable (fun d : K13.Base => K13.rootCaller (K13.withBase d) true) ((Λ.prod tapesLaw).map fun p => baseOf p.1 p.2)
  numbers : ∀ A, AEMeasurable (fun p : Scene × Tapes => number p.1 p.2 A) (Λ.prod tapesLaw)
  touch : ∀ A, AEMeasurable (fun q : ((Scene × Tapes) × ℝ) × Tapes => touchLabel q.1.1.1 q.1.1.2 (q.1.1.1.turn q.1.2) q.2 A)
    (((Λ.prod tapesLaw).prod unif).prod tapesLaw)
  nodes : ∀ᵐ q ∂(Λ.prod tapesLaw).prod numbersLaw, let D := dataOf q.1.1 q.1.2 q.2 pole
    ∀ n k, K13.Met D.1 n → P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
      (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (K13.alone D.1).1 0 n)

/-- **The exploration data D fit the scene and its tapes**: every birth is the caller of its number, with the same rim, source and targets. -/
structure DataFits (S : Scene) (τ : Tapes) (D : K13.Data) : Prop where
  field : D.1.1.1 = S.field
  real : D.1.1.2.1 = S.real
  wall : D.1.1.2.2.1 = S.wall
  valid : ∀ n, K13.Met D.1 n → S11.ValidQuantumChart K13.depth (K13.alone D.1).1 0 n
  reads : ∀ n, K13.Met D.1 n → (K13.quantum D.1 n).Pulls 0 (K13.caller D.1 n).node.field (S11.unitScalar K13.depth (K13.alone D.1).1 0 n)
  nodes : ∀ n k, K13.Met D.1 n → P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
    (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (K13.alone D.1).1 0 n)
  rims : ∀ A n, BornAt S τ A → Named S τ A n →
    P1853.Rims (diskAt S τ A).2.2 (K13.rim D.1 n) (emb S τ A) (K13.quantum D.1 n).embed
  areas : ∀ A n, BornAt S τ A → Named S τ A n → ∀ B B' : Set ℂ, B ⊆ Metric.ball 0 1 → B' ⊆ Metric.ball 0 1 →
    emb S τ A '' B = (K13.quantum D.1 n).embed '' B' → ((diskAt S τ A).2.1 : Measure ℂ) B = ((K13.quantum D.1 n).disk.2.1 : Measure ℂ) B'
  source : ∀ A n, BornAt S τ A → Named S τ A n → K13.source D.1 n ∈ S04.boundaryCircle ∧
    (K13.quantum D.1 n).embed (K13.source D.1 n) = emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 ((τ A.1).1 A.2 0))
  target : ∀ A n j, BornAt S τ A → Named S τ A n → K13.target D.1 n j ∈ S04.boundaryCircle ∧
    (K13.quantum D.1 n).embed (K13.target D.1 n j) =
      emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 ((τ A.1).1 A.2 0 + (τ A.1).1 A.2 (j+1)))
  root : ∀ b, D.2 = rootPoint S b

/-- **The state of the address A in the exploration D**: V is its visit. -/
structure State (S : Scene) (τ : Tapes) (D : K13.Data) (A : Adr) (V : K13.Visit) : Prop where
  caller : Named S τ (A.1,(giftAt S τ A).rim.birth) V.caller
  goal : V.goal = (giftAt S τ A).first (τ A.1).1
  fresh : V.fresh = true ↔ BornAt S τ A
  positive : V.positive = (giftAt S τ A).plus
  up : V.up = upAt S τ A
  inside : V.part ⊆ Metric.ball 0 1
  part : (K13.quantum D.1 V.caller).embed '' V.part = emb S τ A '' Metric.ball 0 1
  area : ((K13.quantum D.1 V.caller).disk.2.1 : Measure ℂ) V.part =
    ENNReal.ofReal (lenAt S τ A ^ 2) * ((giftAt S τ A).disk.1.2.1 : Measure ℂ) (Metric.ball 0 1)
  follows : Follows (lenAt S τ A) (emb S τ A) (K13.quantum D.1 V.caller).embed V.start (P650.br (smpAt S τ A)) (V.branch D.1)
  spot : ∀ i, V.spot D.1 i = if (giftAt S τ A).Left (τ A.1).1 i then some (lenAt S τ A * (giftAt S τ A).place (τ A.1).1 i) else none
  source : V.sourceNumber D.1 = if BornAt S τ A then (τ A.1).1 A.2 0 else 0

/-! ### Fans and sphere -/

section
open I01 S48 P1637
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The tapes of the two fans. -/
def tapesOf (ζ : Z → Seed) (q : Core Z) : Tapes := fun b => (ζ (q.2.2 b)).2

/-- The scene S is read from the pair q of fans and the embedded part E. -/
structure Reading (Φ : FanSpace T Z) (ζ : Z → Seed) (q : Core Z) (E : EmbeddedPart) (S : Scene) : Prop where
  coin : q.1 = P1854.coin S
  len : q.2.1 = S.len
  germ : ∀ b, (ζ (q.2.2 b)).1 = S.germ b
  face : E.1 = S.face
  glued : ∃ e, Welded Φ q.2 e ∧ Fits Φ q.2 e E ∧
    ∀ (b : Bool) (z : S07.ClosedDisk), S.side b z = K13.frame E.1.1.1 (S08.closureExtension (e b) (z : ℂ))

/-- Pairs of fans with embedding (drawn by K) and scene on one sample space. The scene does not know the tapes. -/
structure IsReading {Y : Type} [MeasurableSpace Y] (Φ : FanSpace T Z) (ζ : Z → Seed) (K : Kernel (Core Z) EmbeddedPart) (μ : Measure Y)
    (q : Y → Core Z) (E : Y → EmbeddedPart) (S : Y → Scene) : Prop where
  core : Measurable q
  part : Measurable E
  scene : Measurable S
  law : μ.map (fun y => (q y,E y)) = coreLaw Φ ⊗ₘ K
  isScene : IsScene (μ.map S)
  free : μ.map (fun y => (S y,tapesOf ζ (q y))) = (μ.map S).prod tapesLaw
  reads : ∀ᵐ y ∂μ, Reading Φ ζ (q y) (E y) (S y)
end

end CriticalFK.P1854
