import CriticalFK.P657Root
import CriticalFK.P659SideSeeds

/-! P657: interfaces separating geometry, conditional laws, and replay. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P657
open I01 S48

abbrev Window := Option (ℕ × ℕ)
abbrev Word := S08.SideLengths × List F14.Step
abbrev Record := S08.SideLengths × List F14.Step × ℝ × (ℕ → ℕ)
abbrev Windows := Window → Word → ℕ → Window

def ValidWindow (k : ℕ) (w : Window) : Prop :=
  ∀ p, w = some p → p.1 < p.2 ∧ p.2 ≤ k ∧ 2 ≤ p.2

def perimeterAt (q : Record) (i : ℕ) : ℕ :=
  if i < q.2.1.length then ((S08.childPerimeters q.1 q.2.1)[i]?).getD 0 else 0

def fillings (w : Window) (x : FanInput) (i : ℕ) : S08.Filling :=
  match joinedDisk x.1.2 with
  | none => ⟨0,S03.pointDisk⟩
  | some J =>
    (((callerTrace (seeded J x.2) (startCaller J x.2 w))[i]?).map
      (fun ev => ev.child.filling)).getD ⟨0,S03.pointDisk⟩

def FillingFactorization (k : ℕ) (w : Window) : Prop :=
  Measurable (fillings w) ∧
  (fanLaw k).map (fun x => (rootRecord w x,fillings w x)) =
    ((fanLaw k).map (rootRecord w)).bind (fun q =>
      (Measure.infinitePi fun i => P480.crit (perimeterAt q i)).map (Prod.mk q))

/-- The interval is expressed in the detached disk's own rooted boundary order.
Fresh roots have `none`; inherited roots retain a nonempty interval. -/
def WindowGeometry (win : Windows) : Prop :=
  ∀ (D : S08.Filling), 2 ≤ D.1 → ∀ (u : Seeds) w, ValidWindow D.1 w →
    ∀ J, joinedDisk D.2 = some J → ∀ i ev,
      (callerTrace (seeded J u) (startCaller J u w))[i]? = some ev →
      0 < ev.child.filling.1 →
      let c := detachedCaller (seeded J u) (startCaller J u w) ev
      let v := win w ((rootRecord w (D,u)).1,(rootRecord w (D,u)).2.1) i
      (c.fresh = true ↔ v = none) ∧
      (c.fresh = false → ∃ lo hi, v = some (lo,hi) ∧
        lo < hi ∧ hi ≤ ev.child.filling.1 ∧ c.sourceIndex = 0 ∧
        c.eligible.Perm ((ev.child.boundary.take hi).drop lo))

/-- Every finite slot occurs infinitely often on every birth list. -/
def DenseSeeds (u : Seeds) : Prop :=
  ∀ key p (i : Fin p), {j | cyclicSlot p (targetSeed u key j) = some i}.Infinite

/-- A local seed comparison. Only the initial eligible sublists are equated;
all other birth keys use the original source and target numbers.
No peeling word, child correspondence, or descendant run is assumed. -/
def SeedMatch {k l : ℕ} (x : FiniteSample k) (y : FiniteSample l)
    (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) (φ : ℕ → ℕ) : Prop :=
  DenseSeeds x.2 ∧ DenseSeeds y.2 ∧
  P656.CallerValid c ∧ P656.CallerValid d ∧
  P659.Located c.disk ∧ P659.Located d.disk ∧
  c.eligible ≠ [] ∧ d.eligible ≠ [] ∧
  (∀ t ∈ c.eligible, t ∈ c.originalRim) ∧
  (∀ t ∈ d.eligible, t ∈ d.originalRim) ∧
  ∃ (S : P659.Across x y) (twist : Bool),
    (∀ t, S.names.symm t = φ t) ∧
    P659.DiskRel S.rel c.disk d.disk ∧ d.disk.blue = (twist ^^ c.disk.blue) ∧
    c.sourceIndex = d.sourceIndex ∧ c.fresh = d.fresh ∧
    c.eligible.Perm (d.eligible.map φ) ∧
    (∀ m, entry x c m = (entry y d m).map φ) ∧
    (c.fresh = true → sourceSeed x.2 c.disk.key = sourceSeed y.2 d.disk.key) ∧
    ∀ E F, P659.DiskRel S.rel E F → F.blue = (twist ^^ E.blue) →
      0 < E.filling.1 → E.key ≠ c.disk.key →
      sourceSeed x.2 E.key = sourceSeed y.2 F.key ∧
        ∀ j, targetSeed x.2 E.key j = targetSeed y.2 F.key j

/-- Positive children, indexed by their actual position in the trace. -/
def TraceChild {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) :=
  {e : ℕ × PeelEvent (ST1.representative J.sample.1) //
    (callerTrace (seeded J u) (startCaller J u w))[e.1]? = some e.2 ∧
      0 < e.2.child.filling.1}

/-- Caps and disjoint physical seed coordinates for the detached pieces.
The root source and target coordinates are excluded from every child image. -/
def CapGeometry : Prop :=
  ∀ (D : S08.Filling), 2 ≤ D.1 → ∀ u w, ValidWindow D.1 w →
    ∀ J, joinedDisk D.2 = some J →
    ∃ A : (e : TraceChild J u w) → P659.SideData e.val.2.child,
      (∀ e, joinedDisk e.val.2.child.filling.2 = some (A e).cap) ∧
      (∀ e f q r v,
        P659.localKeys (A e).loopsMap (A e).births q = some v →
        P659.localKeys (A f).loopsMap (A f).births r = some v → e = f ∧ q = r) ∧
      (∀ e q (c : Fin 6) j, c = 1 ∨ c = 2 →
        P659.localKeys (A e).loopsMap (A e).births q ≠ some (c,J.interior.key,j))

def BranchSeedMatch (win : Windows) (w : Window)
    (v : FanInput × (ℕ → FanInput)) : Prop :=
  ∃ J, joinedDisk v.1.1.2 = some J ∧
    ∀ i ev, (callerTrace (seeded J v.1.2) (startCaller J v.1.2 w))[i]? = some ev →
      0 < ev.child.filling.1 →
      ∃ J', joinedDisk (v.2 i).1.2 = some J' ∧ ∃ φ : ℕ → ℕ,
        SeedMatch (seeded J v.1.2) (seeded J' (v.2 i).2)
          (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev)
          (startCaller J' (v.2 i).2
            (win w ((rootRecord w v.1).1,(rootRecord w v.1).2.1) i)) φ

def thin {n r : ℕ} (tag : Fin (n+1) → Fin (r+1))
    (u : ℕ → Fin (n+1)) (b : Fin (r+1)) (m : ℕ) : Fin (n+1) :=
  u (Nat.nth (fun j => tag (u j) = b) m)

/-- The partition tags and all within-class sublists are independent. -/
def SharedListLaw : Prop :=
  ∀ n r (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1)),
    IsProbabilityMeasure μ → (∀ b, μ {a | tag a = b} ≠ 0) →
    Measurable (thin tag) ∧
    (Measure.infinitePi fun _ : ℕ => μ).map
      (fun u => ((fun j => tag (u j)),thin tag u)) =
    ((Measure.infinitePi fun _ : ℕ => μ).map (fun u j => tag (u j))).prod
      (Measure.infinitePi fun b => Measure.infinitePi fun _ : ℕ =>
        ProbabilityTheory.cond μ {a | tag a = b})

end CriticalFK.P657
