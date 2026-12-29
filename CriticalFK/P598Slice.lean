import CriticalFK.P598Tree
import CriticalFK.P598Reduce
import CriticalFK.P227Condition

/-! One surface as an exploration of Section 6, and private pools which know its local sources.
A slice is one copy of the data of `S11.ComparisonSample`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P598
open I01

/-- (signed field, Liouville field, number of the root ring, chart of every caller), and the source with the
target list of every caller. -/
abbrev Slice := (S10.AuxiliaryField × PlaneField × ℕ × (ℕ → S11.QuantumChart)) × (ℕ → S11.CallerEndpoints)

/-- The experiment of Section 6 whose copies are the given slices. -/
def gather (σ : ℕ → Slice) : S11.ComparisonSample :=
  (⟨fun s => (σ s).1.1,fun s => (σ s).1.2.1,fun s => (σ s).1.2.2.1,fun s => (σ s).1.2.2.2⟩,fun s => (σ s).2)

def alone (σ : Slice) : S11.ComparisonSample := gather fun _ => σ

/-- Graph depth of the walls, by its formula. -/
def depth : S11.DepthReader := fun S root j =>
  ⨅ x : {x : Sph // x ∈ S11.wallTrace S root}, ⨅ y : {y : Sph // y ∈ S11.wallTrace S j},
    S11.localWallDistance S univ (root,x.val) (j,y.val)

theorem depth_spec : S11.IsGraphDepth depth := fun _ _ _ => rfl

def present (σ : Slice) (n : ℕ) : Prop := S11.Present depth (alone σ).1 0 n
def caller (σ : Slice) (n : ℕ) : S11.UnroutedCaller := S11.slotCaller depth (alone σ).1 0 n
def branchOf (σ : Slice) (n j : ℕ) : S07.CriticalBranch :=
  S11.fullBranch depth (alone σ) 0 n (((alone σ).2 0 n).2 j)

/-- The real field of the input in the chart g. -/
def realField (g : ReadChart) (v : SurfaceInput) : PlaneField :=
  shift (ST2.localField 2 (gaugeTarget g v.2.1.1.1).1.1) v.2.1.2

/-- The caller a of the tree is the branch from the source of the caller n of σ to its target number j, from
the time t₀ on. b, c: units of length and time; o: which direction of a loop means "up"; m: whether the two
conventions for left and right differ. -/
def Follows (g : ReadChart) (b c : ℝ≥0) (o m : Bool) (v : SurfaceInput) (σ : Slice) (a : S12.Address)
    (p : S12.PrimaryNode) (n j : ℕ) (t₀ : ℝ≥0) : Prop :=
  let B := branchOf σ n j
  let Q := (alone σ).1.quantum 0 n
  present σ n ∧
  (sourceOf p ≠ 0 → t₀ = 0 ∧ core g v a = closure (S11.callerRegion (alone σ) 0 n)) ∧
  (p.2.1 = true → (caller σ n).kind = 0 ∧ p.2.2.1 = xor o (caller σ n).interiorSide) ∧
  t₀ + c * lifeOf p = B.exploration.lifetime ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf p →
    sideOf p 0 t = b * S07.sidePath (S07.branchPath B) (if m then .right else .left) (t₀ + c * t) ∧
    sideOf p 1 t = b * S07.sidePath (S07.branchPath B) (if m then .left else .right) (t₀ + c * t)) ∧
  (∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < lifeOf p →
    trunk g v a s t = (fun r => Q.embed (B.exploration.geometry.trunk r)) '' Icc (t₀ + c * s) (t₀ + c * t)) ∧
  ∀ i z, offset p i = some z → ((alone σ).2 0 n).2 i = B.parent.prime (xor m (decide (0 ≤ z))) (|z| / b)

/-- σ is the exploration which the input v shows. -/
def Realizes (g : ReadChart) (b c : ℝ≥0) (o m : Bool) (v : SurfaceInput) (σ : Slice) : Prop :=
  σ.1.2.1 = realField g v ∧
  (∃ w, S11.comparisonWalls σ.1.1 σ.1.2.2.1 = some w ∧ S10.WallParity false w ∧
    w.loop.trace = gaugeMap g v.2.1.1.1 '' v.2.1.1.2.1.trace) ∧
  (∀ n, present σ n → S11.ValidQuantumChart depth (alone σ).1 0 n) ∧
  ∀ a p, nodeAt v a = some p → 0 < perimOf p → ∃ n j t₀, Follows g b c o m v σ a p n j t₀

/-- q draws the exploration of the input: the signed field has the law of the added field given state and loops;
given the fields and charts all sources and targets are independent, by boundary length. -/
def IsRealization (g : ReadChart) (Λ : Measure SurfaceInput) (q : Kernel SurfaceInput Slice) : Prop :=
  IsMarkovKernel q ∧
  (Λ ⊗ₘ q).map (fun r => (r.1.2.1.1.1,r.2.1.1)) =
    (Λ ⊗ₘ P599.fieldKernel g).map (fun r => (r.1.2.1.1.1,r.2.1)) ∧
  Λ.bind q = ((Λ.bind q).map Prod.fst).bind (fun d =>
    (Measure.infinitePi fun n => S11.callerEndpointLaw (alone (d,fun _ => (0,fun _ => 0))).1 0 n).map (Prod.mk d)) ∧
  ∃ (b c : ℝ≥0) (o m : Bool), 0 < b ∧ 0 < c ∧ ∀ᵐ v ∂Λ, ∀ᵐ σ ∂q v, Realizes g b c o m v σ

/-! Pools which see the exploration. -/

section Pools
variable {Ω : Type} [MeasurableSpace Ω]

/-- Input with added field, and its exploration. The added field J is independent of the signs of the tree. -/
def jointInput (g : ReadChart) (x : RawSurfaceData Ω) (q : Kernel SurfaceInput Slice) :
    Measure (FieldInput × Slice) := fieldInputLaw g x ⊗ₘ q.comap Prod.fst measurable_fst

/-- Private pools drawn from input and exploration. -/
def IsJointPools (g : ReadChart) (x : RawSurfaceData Ω) (q : Kernel SurfaceInput Slice) {P : Type}
    [MeasurableSpace P] (π : Measure P) (κ : Kernel (FieldInput × Slice) P) : Prop :=
  IsMarkovKernel κ ∧ (jointInput g x q ⊗ₘ κ).map (fun r => (inputFields g r.1.1,r.2)) =
    ((fieldInputLaw g x).map (inputFields g)).prod π

/-- The pool as a function of the input alone: forget the exploration. -/
def averaged (q : Kernel SurfaceInput Slice) {P : Type} [MeasurableSpace P]
    (κ : Kernel (FieldInput × Slice) P) : Kernel FieldInput P :=
  κ ∘ₖ (Kernel.id ×ₖ q.comap Prod.fst measurable_fst)

/-- Number k among the targets of caller n which lie in V. -/
def localTarget (σ : Slice) (n : ℕ) (V : Window) (k : ℕ) : Option Sph :=
  if h : ∃ i, S11.targetPoint (alone σ) 0 n i ∈ onSphere V ∧
      ((List.range i).filter fun l => decide (S11.targetPoint (alone σ) 0 n l ∈ onSphere V)).length = k
  then some (S11.targetPoint (alone σ) 0 n h.choose) else none

/-- Two explorations with the same data in V, seen from the larger window O: same signed field on O; same root ring
if it lies in O; callers inside O have the same source and the same target list; every caller which crosses O near
V has a partner with the same pattern, the same source if it is in V, and the same ordered list of targets in V. -/
def SameLocal (V O : Window) (σ τ : Slice) : Prop :=
  S10.localField O σ.1.1 = S10.localField O τ.1.1 ∧
  (S11.wallTrace (S11.comparisonWalls σ.1.1) σ.1.2.2.1 ⊆ onSphere O →
    S11.wallTrace (S11.comparisonWalls σ.1.1) σ.1.2.2.1 = S11.wallTrace (S11.comparisonWalls τ.1.1) τ.1.2.2.1) ∧
  (∀ n m, present σ n → present τ m → S11.InternalCaller (caller σ n) (points O) →
    S11.SameCaller (caller σ n) (caller τ m) →
      S11.sourcePoint (alone σ) 0 n = S11.sourcePoint (alone τ) 0 m ∧
      ∀ i, S11.targetPoint (alone σ) 0 n i = S11.targetPoint (alone τ) 0 m i) ∧
  ∀ n, present σ n → S11.CrossingCaller (caller σ n) (points V) (points O) →
    ∃ m, present τ m ∧ S11.CrossingCaller (caller τ m) (points V) (points O) ∧
      S11.restrictCaller (caller σ n) V [] = S11.restrictCaller (caller τ m) V [] ∧
      (S11.sourcePoint (alone σ) 0 n ∈ onSphere V ∨ S11.sourcePoint (alone τ) 0 m ∈ onSphere V →
        S11.sourcePoint (alone σ) 0 n = S11.sourcePoint (alone τ) 0 m) ∧
      ∀ k, localTarget σ n V k = localTarget τ m V k

instance slice_standard : StandardBorelSpace Slice := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have h4 : StandardBorelSpace (S10.AuxiliaryField × PlaneField × ℕ × (ℕ → S11.QuantumChart)) := inferInstance
  have h5 : StandardBorelSpace (ℕ → S11.CallerEndpoints) := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ h4 h5

instance slice_nonempty : Nonempty Slice :=
  ⟨((Classical.arbitrary _,Classical.arbitrary _,0,fun _ => ⟨Classical.arbitrary _,ContinuousMap.const _ (pt 0)⟩),
    fun _ => (0,fun _ => 0))⟩

/-- V stays inside O with a compact margin. -/
def Inside (V O : Window) : Prop := IsCompact (closure (points V)) ∧ closure (points V) ⊆ points O

/-- What the pool knows: given both fields on U and the pool, the copies of the exploration fall into finitely many
classes with the same data in V, seen from O, for all V inside O inside U. -/
def Knows (g : ReadChart) (x : RawSurfaceData Ω) (q : Kernel SurfaceInput Slice) (U : Window)
    (κ : Kernel (FieldInput × Slice) Seeds) : Prop :=
  ∀ [IsFiniteMeasure (jointInput g x q ⊗ₘ κ)],
  let a : (FieldInput × Slice) × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData g U r.1.1,r.2)
  ∀ᵐ l ∂(jointInput g x q ⊗ₘ κ).map a, ∀ᵐ ω ∂copies (exterior (jointInput g x q ⊗ₘ κ) a l),
    ∀ V O : Window, Inside V O → Inside O U →
      ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → SameLocal V O (ω s).2 (ω t).2

end Pools

end CriticalFK.P598
