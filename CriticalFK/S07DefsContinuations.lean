import CriticalFK.S07DefsSigned
import CriticalFK.S07DefsTiling

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Available launches: original parent, a previous parent, a cut child, or
an observed post state. The protocol will enforce strictly earlier indices. -/
inductive LaunchSite
  | root | same (n : ℕ) | child (n k : ℕ) | post (n : ℕ) (t : ℝ≥0)

instance : MeasurableSpace LaunchSite := MeasurableSpace.comap
  (fun s => match s with
    | .root => (0, 0, 0, (0 : ℝ≥0))
    | .same n => (1, n, 0, 0)
    | .child n k => (2, n, k, 0)
    | .post n t => (3, n, 0, t)) inferInstance

abbrev AbstractHistory (n : ℕ) :=
  Fin n → S05.MarkedD × CornerPath × (ℕ → Option S05.D)
abbrev LaunchProtocol := (n : ℕ) → AbstractHistory n → ℝ → LaunchSite × ℝ

/-- No argument carries an unrevealed auxiliary GFF. Dependence on observed
Liouville data and length records is explicit, and fresh U is independent. -/
def AdmissibleProtocol (R : LaunchProtocol) : Prop :=
  ∀ n, Measurable (Function.uncurry (R n)) ∧
    ∀ h u, 0 < u → u < 1 →
      0 < (R n h u).2 ∧ (R n h u).2 < 1 ∧
      match (R n h u).1 with
      | .root => True
      | .same m => m < n
      | .child m k => ∃ hm : m < n, ((h ⟨m, hm⟩).2.2 k).isSome
      | .post m t => ∃ hm : m < n, (t : ℝ≥0∞) < ((h ⟨m, hm⟩).2.1).1

structure LaunchState where
  branch : CriticalBranch
  auxiliary : Fld dWin
  constant : ℝ
  intoAncestor : ℂ → ℂ

instance : MeasurableSpace LaunchState := MeasurableSpace.comap
  (fun s => (s.branch, s.auxiliary, s.constant, s.intoAncestor)) inferInstance

abbrev LaunchFamily := ℕ → LaunchState

def abstractHistory (F : LaunchFamily) (n : ℕ) : AbstractHistory n := fun i =>
  let b := (F i.val).branch
  ((b.parent.disk, b.parent.target), branchPath b,
    fun k => (b.exploration.offspring k).map S05.PinchDisk.disk)

def initialLaunch (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) : LaunchState :=
  ⟨branchInField d c J, J, c, id⟩

def freshMarked (d : S05.D) (u : ℝ) : S05.MarkedD :=
  (d, S04.boundaryLabel d.1.2.2 d.2 u)

/-- At positive births the inherited constant is read from the revealed local
set of the SAME J; at negative births it remains the parent's constant. -/
def inheritedConstant (s : LaunchState) (c : S05.PinchDisk S05.D) : ℝ :=
  if c.positive then
    let d := (s.branch.parent.disk, s.branch.parent.target)
    let A := (signedExploration s.constant d.1.2 d.2 s.auxiliary).revealed
      (s.branch.exploration.geometry.complete c.time)
    A.label (S10.cellIndexAt dWin A (c.chart 0))
  else s.constant

def childLaunch (s : LaunchState) (c : S05.PinchDisk S05.D) (u : ℝ) : LaunchState :=
  let J := pullAdd dWin c.chart (fun _ => 0) s.auxiliary
  let level := inheritedConstant s c
  ⟨branchInField (freshMarked c.disk u) level J, J, level, s.intoAncestor ∘ c.chart⟩

def postLaunch (s : LaunchState) (c : S05.Component S05.D) (u : ℝ) : LaunchState :=
  let J := pullAdd dWin c.chart (fun _ => 0) s.auxiliary
  ⟨branchInField (freshMarked c.disk u) s.constant J, J, s.constant,
    s.intoAncestor ∘ c.chart⟩

/-- These are construction equations only. No probability, target consistency,
GFF Markov law, geometric simplicity or disk factorization is assumed. -/
def LaunchEquations (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (F : LaunchFamily) : Prop :=
  ∀ n, let request := R n (abstractHistory F n) (U n)
    match request.1 with
    | .root => F n = initialLaunch (freshMarked d.1 request.2) c J
    | .same m => F n = { initialLaunch
        (freshMarked (F m).branch.parent.disk request.2) (F m).constant (F m).auxiliary
        with intoAncestor := (F m).intoAncestor }
    | .child m k => ∃ ch, (F m).branch.exploration.offspring k = some ch ∧
        F n = childLaunch (F m) ch request.2
    | .post m t => ∃ post, (F m).branch.exploration.remaining t = some post ∧
        F n = postLaunch (F m) post request.2

def launchFamily (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) : LaunchFamily :=
  if h : ∃ F, LaunchEquations d c J U R F then h.choose
  else fun _ => initialLaunch d c J

def freshUniforms : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1))

def continuationLaw (z : ℝ × ℝ) (c : ℝ) (R : LaunchProtocol) : Measure LaunchFamily :=
  ((signedInputLaw z c).prod freshUniforms).map
    (fun w => launchFamily w.1.1 c w.1.2 w.2 R)

/-- Target is still in the transmitted open boundary arc, witnessed by a
radial collar in the actual current target component. -/
def Unseparated (b : CriticalBranch) (y : ℂ) (t : ℝ≥0) : Prop :=
  ∃ post, b.exploration.remaining t = some post ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, r ∈ Ioo (max 0 (1 - ε)) 1 →
      (r : ℂ) * y ∈ post.chart '' IGBlueprint.D

/-- Common-source branches may have different initial side splits: the paths
agree in INCREMENTS, not in their absolute target-dependent labels. -/
def CompatibleBranches (b d : CriticalBranch) : Prop :=
  b.parent.source = d.parent.source → b.parent.disk = d.parent.disk →
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime → Unseparated b d.parent.target H →
    (∀ t ≤ H, b.exploration.geometry.trunk t = d.exploration.geometry.trunk t ∧
      b.exploration.lengths.val t - b.exploration.lengths.val 0 =
        d.exploration.lengths.val t - d.exploration.lengths.val 0) ∧
    (∀ t ≤ H, ∀ a, ∀ ch, jumpComponent b t a = some ch →
      ∃ dh, jumpComponent d t a = some dh ∧ ch.positive = dh.positive ∧
        ch.perimeter = dh.perimeter ∧ ∀ q ∈ Icc 0 ch.perimeter, ch.image q = dh.image q)

example (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) :
    (initialLaunch d c J).auxiliary = J := rfl
example (d : S05.D) (u : ℝ) : (freshMarked d u).1 = d := rfl

/-! ## The law after the separation of two targets (texts of P166, P228) -/

/-- Length paths of finitely many branches from the source of one marked disk, towards
the targets at relative boundary lengths `u i`, in one field. -/
def familyPaths {m : ℕ} (d : S05.D) (c : ℝ) (J : Fld dWin) (u : Fin m → ℝ) :
    Fin m → CornerPath :=
  fun i => branchPath (branchInField (freshMarked d (u i)) c J)

/-- Their law for a fresh disk of boundary length `s` and a fresh field. -/
def familyLaw {m : ℕ} (s c : ℝ) (u : Fin m → ℝ) : Measure (Fin m → CornerPath) :=
  ((S05.K 2 s).prod (gffLaw dWin (fun _ => c))).map (fun w => familyPaths w.1 c w.2 u)

/-- The same family in the disk which is cut off at the jump `j`, in the SAME field. -/
def childPaths {m : ℕ} (c : ℝ) (w : S05.MarkedD × Fld dWin) (j : ℝ≥0 × S07.Side)
    (u : Fin m → ℝ) : Fin m → CornerPath :=
  match jumpComponent (branchInField w.1 c w.2) j.1 j.2 with
  | none => fun _ => (0, ⟨fun _ => (0, 0), continuous_const.isCadlag⟩)
  | some ch => fun i => branchPath (childLaunch (initialLaunch w.1 c w.2) ch (u i)).branch

/-- Relative position, in the disk cut off at a negative jump of side `a` from `hi` to
`lo`, of the parent boundary point at height `u`, `lo < u < hi`. -/
def cutLabel (a : S07.Side) (hi lo u : ℝ) : ℝ :=
  match a with | .left => (hi - u) / (hi - lo) | .right => (u - lo) / (hi - lo)

/-- Position from the source of the boundary point at height `u` of side `a`. -/
def sideLabel (z : ℝ × ℝ) (a : S07.Side) (u : ℝ) : ℝ :=
  match a with | .left => (z.1 - u) / (z.1 + z.2) | .right => (z.1 + u) / (z.1 + z.2)

/-- New clause of `S07.CountableContinuation z c` (P5.7, pp. 63-64: "continue in the
resulting components with the signed exploration Markov law").
(i) Given the length path of a branch, the families of branches in the disks which are
cut off at finitely many negative jumps are independent, each with the law of a family
in a fresh disk with a fresh field of the same constant. Jumps and relative targets are
read from the length path only.
(ii) A branch whose target is cut off by the reference branch at a negative jump is, after
that jump, the branch of the cut disk in the same field; before it the increments agree. -/
def ForkContinuation (z : ℝ × ℝ) (c : ℝ) : Prop :=
  (∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
      (lab : CornerPath → ι → Fin m → ℝ), Measurable pick → Measurable lab →
    (∀ v, Function.Injective (pick v)) → (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
    ∀ A : Set CornerPath, MeasurableSet A →
    (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) →
    let path := fun w : S05.MarkedD × Fld dWin => branchPath (branchInField w.1 c w.2)
    let μ := (signedInputLaw z c).restrict (path ⁻¹' A)
    let children := fun w (i : ι) => childPaths c w (pick (path w) i) (lab (path w) i)
    AEMeasurable (fun w => (path w, children w)) μ ∧
    μ.map (fun w => (path w, children w)) = ((cornerLaw z).restrict A).bind fun v =>
      (Measure.pi fun i =>
        familyLaw |sideJump v (pick v i).2 (pick v i).1| c (lab v i)).map (Prod.mk v)) ∧
  ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
    let v := branchPath (branchInField w.1 c w.2)
    let v' := branchPath (branchInField (freshMarked w.1.1 (sideLabel z a u)) c w.2)
    ∀ t : ℝ≥0, IsJump v (t, a) → sidePath v a t < u → u < sideLeft v a t →
      (∀ r < t, u < sidePath v a r) →
      let child := childPaths (m := 1) c w (t, a)
        (fun _ => cutLabel a (sideLeft v a t) (sidePath v a t) u) 0
      v'.1 = t + child.1 ∧
      (∀ r < t, v'.2.val r - v'.2.val 0 = v.2.val r - v.2.val 0) ∧
      ∀ r, t ≤ r → v'.2.val r = child.2.val (r - t)

/-- R1. Second half of target invariance: once b is separated from the target of d, no
later child of b, nor the child which is cut at the separation, is a child of d. To be
added to `S07.CompatibleBranches` as a last clause. -/
def NoCommonChildAfter (b d : CriticalBranch) : Prop :=
  b.parent.source = d.parent.source → b.parent.disk = d.parent.disk →
    ∀ n ch, b.exploration.offspring n = some ch → ¬ Unseparated b d.parent.target ch.time →
      ∀ m f, d.exploration.offspring m = some f →
        f.chart '' IGBlueprint.D ≠ ch.chart '' IGBlueprint.D

/-- R2. `S07.CountableContinuation`, second clause, for a list of labels with any law
independent of the input. Dirac laws give the present text. -/
def CompatibleLists (z : ℝ × ℝ) (c : ℝ) : Prop :=
  ∀ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ → (∀ᵐ u ∂μ, ∀ n, 0 < u n ∧ u n < 1) →
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let b := branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2
      let d := branchInField (freshMarked w.2.1.1 (w.1 j)) c w.2.2
      CompatibleBranches b d ∧ NoCommonChildAfter b d

end CriticalFK.S07
