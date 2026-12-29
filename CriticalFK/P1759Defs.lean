import CriticalFK.P1602Ring
import CriticalFK.P1166Measurable

/-! P1759: the pools of `P1602.SamplePools` from two recipes which know ONE ring only: `IsDirectionPool` (directions of the loops)
and `IsEndpointPool` (sources and targets). Given the exploration the pools of disjoint rings are independent, so the pool of
several shells is a product.

WHY THE TIMES IN A POOL ARE FRESH. A caller has targets outside the ring too. If the pool showed the times of the targets among
ALL targets of the caller, it would show how many remote targets lie between two targets in the ring; for two explorations which
agree near the ring only, these infinitely many numbers differ and the two pool laws are singular. So the pool shows only the ORDER of the
targets in the ring; its times are drawn again, at the rate of the length in the ring. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1759
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11 CriticalFK.P1602

/-! Places. -/

/-- The prototype ring, a shell, or any window at its place (for `P598.Gap5`). -/
inductive Spot
  | proto
  | shell (c : GridCode)
  | patch (U : Window)

def Spot.win : Spot → Window
  | .proto => protoWindow
  | .shell c => shellWindow c
  | .patch U => U

/-- Points of U with norm below k+1 and distance more than 1/(k+1) from the complement of U. -/
def inner (U : Window) (k : ℕ) : Window :=
  ⟨{z : ℂ | ‖z‖ < k + 1 ∧ 1 / ((k : ℝ) + 1) < Metric.infDist z (U : Set ℂ)ᶜ},
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))⟩

/-- Level k of a spot. The levels of a shell are the images of those of the prototype ring. -/
def level : Spot → ℕ → Window
  | .proto, k => inner protoWindow k
  | .shell c, k => ⟨(fun w : ℂ => (w - shellShift c) / ((ringAt c).radius : ℂ)) ⁻¹' (inner protoWindow k : Set ℂ),
      (inner protoWindow k).isOpen.preimage (by fun_prop)⟩
  | .patch U, k => inner U k

/-! Explorations without endpoints. -/

/-- Signed field, real field, number of the central ring, charts. -/
abbrev Base := S10.AuxiliaryField × PlaneField × ℕ × (ℕ → S11.QuantumChart)

/-- Fields and central loop of the input, and the exploration without sources and targets. -/
abbrev Frame := RootView × Base

def frameOf (w : Full) : Frame := (rootView w.1,w.2.1)

/-- The exploration with idle endpoints: for readings which do not look at them. -/
def idle (b : Base) : P598.Slice := (b,fun _ => (0,fun _ => 0))

def isPresent (b : Base) (n : ℕ) : Prop := P598.present (idle b) n
def callerOf (b : Base) (n : ℕ) : UnroutedCaller := P598.caller (idle b) n
def rootTrace (b : Base) : Set Sph := wallTrace (comparisonWalls b.1) b.2.2.1

/-- Boundary length of caller n in V. -/
def rimLength (b : Base) (n : ℕ) (V : Window) : Measure Sph := localBoundaryMeasure (P598.alone (idle b)) 0 n V

/-- Rim or one of the first two layers of the caller meets V, and the caller does. -/
def Touches (b : Base) (n : ℕ) (V : Window) : Prop :=
  let C := callerOf b n
  ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩ points V).Nonempty ∧
    (points C.node.domain ∩ points V).Nonempty

/-- What the pool lies on: both fields in the window. -/
def frameData (U : Window) (u : Frame) : S15.LocalPair U := S16.localFields U u.1.1

/-! Products of kernels. -/

theorem pi_measurable {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype I] (D : I → Kernel A B)
    [∀ i, IsMarkovKernel (D i)] : Measurable fun a => Measure.pi fun i => D i a := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := Set.pi univ '' Set.pi univ fun _ : I => {s | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (D i).measurable_coe (hs i (mem_univ i))

/-- Independent draws from finitely many kernels. -/
def piKernel {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype I] (D : I → Kernel A B)
    [∀ i, IsMarkovKernel (D i)] : Kernel A (I → B) := ⟨fun a => Measure.pi fun i => D i a,pi_measurable D⟩

instance {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype I] (D : I → Kernel A B)
    [∀ i, IsMarkovKernel (D i)] : IsMarkovKernel (piKernel D) :=
  ⟨fun a => by change IsProbabilityMeasure (Measure.pi fun i => D i a); infer_instance⟩

/-! What pools show. -/

instance loop_standard : StandardBorelSpace ST3.Loop := P1166.loop_standardBorel

instance frame_standard : StandardBorelSpace Frame := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have h4 : StandardBorelSpace Base := inferInstance
  have h5 : StandardBorelSpace RootView := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ h5 h4

instance loop_nonempty : Nonempty ST3.Loop := ⟨S10.defaultWall.loop⟩

instance frame_nonempty : Nonempty Frame :=
  ⟨((Classical.arbitrary _,Classical.arbitrary _),(Classical.arbitrary P598.Slice).1)⟩

section Law
variable (μ : Measure Frame)

/-- Copies of the exploration, given both fields in U and a pool κ, have the property R almost surely. -/
def OnCopies (U : Window) {P : Type} [MeasurableSpace P] (κ : Kernel Frame P) (R : (ℕ → Frame) → Prop) : Prop :=
  ∀ [IsFiniteMeasure (μ ⊗ₘ κ)],
  let a : Frame × P → S15.LocalPair U × P := fun r => (frameData U r.1,r.2)
  ∀ᵐ l ∂(μ ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (μ ⊗ₘ κ) a l), R ω

/-- Finitely many classes for the relation R. -/
def Classes {A : Type} (R : A → A → Prop) (ω : ℕ → A) : Prop :=
  ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → R (ω s) (ω t)

/-- Equal directions of the loops (parity false) inside U. -/
def SameDirections (U : Window) (u u' : Frame) : Prop :=
  ∀ W W', S10.Occurs (S10.walls false u.2.1) W → S10.Occurs (S10.walls false u'.2.1) W' →
    W.loop.trace = W'.loop.trace → W.loop.trace ⊆ onSphere U → W.left = W'.left

/-- The pool leaves finitely many signed fields on every smaller window, and finitely many central loops inside U. -/
def FrameKnown (U : Window) {P : Type} [MeasurableSpace P] (κ : Kernel Frame P) : Prop :=
  OnCopies μ U κ fun ω =>
    (∀ O : Window, P598.Inside O U → Classes (fun u u' => S10.localField O u.2.1 = S10.localField O u'.2.1) ω) ∧
    Classes (fun u u' => u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2) ω

/-- u' near the prototype ring is u near the shell c. -/
def FrameAlike (c : GridCode) (i : ℕ) (u u' : Frame) : Prop :=
  RootAlike c i u.1 u'.1 ∧ SameWalls c (comparisonWalls u.2.1) (comparisonWalls u'.2.1)

/-- Disjoint spots. -/
def Apart {I : Type} (p : I → Spot) : Prop :=
  Pairwise fun i j => Disjoint ((p i).win : Set ℂ) ((p j).win : Set ℂ)

/-- Recipe for the directions of the loops in one spot. -/
structure IsDirectionPool (D : Spot → Kernel Frame Seeds) [∀ a, IsMarkovKernel (D a)] : Prop where
  fresh : ∀ (I : Type) [Fintype I] (p : I → Spot), Apart p →
    (μ ⊗ₘ piKernel fun i => D (p i)).map (fun r => (r.1.1,r.2)) = (μ.map Prod.fst).prod (Measure.pi fun _ => seedsLaw)
  moved : ∃ G : Set Frame, (∀ᵐ u ∂μ, u ∈ G) ∧ ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ u ∈ G, ∀ u' ∈ G, FrameAlike c i u u' → D (.shell c) u ≪ D .proto u'
  shows : ∀ a : Spot, LeavesRoom a.win → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel Frame P)
    [IsMarkovKernel κ], OnCopies μ a.win (κ ×ₖ D a) fun ω => ∀ s t, SameDirections a.win (ω s) (ω t)

end Law

/-- `P598.Knows` for pools with values in any space. -/
def KnowsIn (Λ : Measure Full) (U : Window) {P : Type} [MeasurableSpace P] (κ : Kernel Full P) : Prop :=
  ∀ [IsFiniteMeasure (Λ ⊗ₘ κ)],
  let a : Full × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(Λ ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (Λ ⊗ₘ κ) a l),
    ∀ V O : Window, P598.Inside V O → P598.Inside O U → Classes (fun w w' => P598.SameLocal V O w.2 w'.2) ω

theorem frameOf_measurable : Measurable frameOf :=
  ((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).prodMk
    ((P589.Colours.gaugeLoop_measurable .marks).comp (by fun_prop : Measurable fun v : FieldInput => v.1.2.1.1))).comp
      measurable_fst |>.prodMk measurable_snd.fst

/-- Recipe for sources and targets in one spot. -/
structure IsEndpointPool (Λ : Measure Full) (E : Spot → Kernel Full Seeds) [∀ a, IsMarkovKernel (E a)] : Prop where
  fresh : ∀ (I : Type) [Fintype I] (p : I → Spot), Apart p →
    (Λ ⊗ₘ piKernel fun i => E (p i)).map (fun r => (frameOf r.1,r.2)) = (Λ.map frameOf).prod (Measure.pi fun _ => seedsLaw)
  moved : ∃ G : Set Full, (∀ᵐ w ∂Λ, w ∈ G) ∧ ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ w ∈ G, ∀ w' ∈ G, SliceAlike c i w w' → E (.shell c) w ≪ E .proto w'
  shows : ∀ a : Spot, LeavesRoom a.win → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel Frame P)
    [IsMarkovKernel κ], FrameKnown (Λ.map frameOf) a.win κ →
      KnowsIn Λ a.win ((κ.comap frameOf frameOf_measurable) ×ₖ E a)

/-! Callers of copies. -/

/-- Caller n of b and caller m of b' look the same in V; if one of them lies inside V, they are equal. -/
def Partner (V : Window) (b b' : Base) (n m : ℕ) : Prop :=
  restrictCaller (callerOf b n) V [] = restrictCaller (callerOf b' m) V [] ∧ rimLength b n V = rimLength b' m V ∧
  (InternalCaller (callerOf b n) (points V) ∨ InternalCaller (callerOf b' m) (points V) →
    SameCaller (callerOf b n) (callerOf b' m))

/-- Same signed field, same central ring if it lies in V, and every caller which touches V has a partner with property H. -/
def AgreeIn (V : Window) (H : Base → Base → ℕ → ℕ → Prop) (b b' : Base) : Prop :=
  S10.localField V b.1 = S10.localField V b'.1 ∧
  (rootTrace b ⊆ onSphere V → rootTrace b = rootTrace b') ∧
  ∀ n, isPresent b n → Touches b n V → ∃ m, isPresent b' m ∧ Partner V b b' n m ∧ H b b' n m

/-- Finitely many large callers near V. `Metric.ediam` is infinite for an unbounded caller. -/
def LargeFinite (V : Window) (b : Base) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → {n | isPresent b n ∧ Touches b n V ∧ ε ≤ Metric.ediam (points (callerOf b n).node.domain)}.Finite

/-- Callers of explorations which are alike correspond, and their boundary lengths in the ring have the ratio r. -/
def CallersMatch (c : GridCode) (r : ℝ≥0) (H : ℕ → ℕ → Prop) (b b' : Base) : Prop :=
  (∀ n, isPresent b n → ∃ m, isPresent b' m ∧ MovedCaller c (callerOf b n) (callerOf b' m)) ∧
  (∀ m, isPresent b' m → ∃ n, isPresent b n ∧ MovedCaller c (callerOf b n) (callerOf b' m)) ∧
  ∀ n m, isPresent b n → isPresent b' m → MovedCaller c (callerOf b n) (callerOf b' m) → H n m ∧
    ∀ k, (rimLength b' m (level .proto k)).map (shellSphere c) = r • rimLength b n (level (.shell c) k)

/-- Names of the callers at every level of a spot: different for different callers with rim there, the same in finitely many
classes of copies, and the same for a shell and the prototype. -/
structure IsNaming (μ : Measure Frame) (N : Spot → ℕ → Base → ℕ → ℕ) : Prop where
  measurable : ∀ a k n, AEMeasurable (fun b => N a k b n) (μ.map Prod.snd)
  apart : ∀ a k, ∀ᵐ u ∂μ, ∀ n m, isPresent u.2 n → isPresent u.2 m → n ≠ m → rimLength u.2 n (level a k) ≠ 0 →
    rimLength u.2 m (level a k) ≠ 0 → N a k u.2 n ≠ N a k u.2 m
  agree : ∀ a : Spot, LeavesRoom a.win → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel Frame P)
    [IsMarkovKernel κ], FrameKnown μ a.win κ → OnCopies μ a.win κ fun ω =>
      ∀ K, Classes (fun u u' => AgreeIn (level a K) (fun b b' n m => ∀ k ≤ K, N a k b n = N a k b' m) u.2 u'.2) ω
  moved : ∃ (G : Set Frame) (r : GridCode → ℝ≥0), (∀ᵐ u ∂μ, u ∈ G) ∧ (∀ c, 0 < r c) ∧
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i → ∀ u ∈ G, ∀ u' ∈ G, FrameAlike c i u u' →
      CallersMatch c (r c) (fun n m => ∀ k, N (.shell c) k u.2 n = N .proto k u'.2 m) u.2 u'.2

/-! The pieces, for one law. -/

/-- Direction of the n-th loop of the added field J in the signed field J', against its direction in J. -/
def agrees (u : Frame) (n : ℕ) : Prop :=
  ∃ W W', S10.walls false u.1.1.2 n = some W ∧ S10.Occurs (S10.walls false u.2.1) W' ∧ W'.loop.trace = W.loop.trace ∧
    W'.left = W.left

/-- The directions as bits; an empty slot gets the bit of a fresh list. -/
def bits (r : Frame × (ℕ → Bool)) (n : ℕ) : Bool :=
  if (S10.walls false r.1.1.1.2 n).isSome then decide (agrees r.1 n) else r.2 n

def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => (PMF.uniformOfFintype Bool).toMeasure

/-- J and J' have the same loops, and given both fields and the central loop the directions are independent fair coins. -/
def FairDirections (μ : Measure Frame) : Prop :=
  (∀ᵐ u ∂μ, (∀ W, S10.Occurs (S10.walls false u.1.1.2) W → ∃ W', S10.Occurs (S10.walls false u.2.1) W' ∧
      W'.loop.trace = W.loop.trace) ∧
    ∀ W', S10.Occurs (S10.walls false u.2.1) W' → ∃ W, S10.Occurs (S10.walls false u.1.1.2) W ∧
      W'.loop.trace = W.loop.trace) ∧
  AEMeasurable (fun r : Frame × (ℕ → Bool) => (r.1.1,bits r)) (μ.prod coins) ∧
  (μ.prod coins).map (fun r => (r.1.1,bits r)) = (μ.map Prod.fst).prod coins

/-- A pool which shows the directions of the loops in U leaves finitely many signed fields on every smaller window. U is connected: between two components the difference of the heights is a sum of fresh coins, which no pool shows. -/
def SignedLocal (μ : Measure Frame) : Prop :=
  ∀ U : Window, LeavesRoom U → IsPreconnected (U : Set ℂ) → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel Frame P)
    [IsMarkovKernel κ], OnCopies μ U κ (fun ω => ∀ s t, SameDirections U (ω s) (ω t)) →
      OnCopies μ U κ fun ω => ∀ O : Window, P598.Inside O U →
        Classes (fun u u' => S10.localField O u.2.1 = S10.localField O u'.2.1) ω

/-- Finitely many patterns of callers in copies; few large callers; domain, kind and side determine the caller. -/
def LocalPatterns (μ : Measure Frame) : Prop :=
  (∀ᵐ u ∂μ, (∀ V : Window, Bornology.IsBounded (V : Set ℂ) → LargeFinite V u.2) ∧
    ∀ n m, isPresent u.2 n → isPresent u.2 m → (callerOf u.2 n).node.domain = (callerOf u.2 m).node.domain →
      (callerOf u.2 n).kind = (callerOf u.2 m).kind → (callerOf u.2 n).interiorSide = (callerOf u.2 m).interiorSide → n = m) ∧
  ∀ U : Window, LeavesRoom U → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel Frame P)
    [IsMarkovKernel κ], FrameKnown μ U κ → OnCopies μ U κ fun ω => ∀ V : Window, P598.Inside V U →
      Classes (fun u u' => AgreeIn V (fun _ _ _ _ => True) u.2 u'.2) ω

/-- Two explorations which are alike have corresponding callers. -/
def ShellCallers (μ : Measure Frame) : Prop :=
  ∃ (G : Set Frame) (r : GridCode → ℝ≥0), (∀ᵐ u ∂μ, u ∈ G) ∧ (∀ c, 0 < r c) ∧
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i → ∀ u ∈ G, ∀ u' ∈ G, FrameAlike c i u u' →
      CallersMatch c (r c) (fun _ _ => True) u.2 u'.2

def DirectionPoolExists (μ : Measure Frame) : Prop :=
  ∃ (D : Spot → Kernel Frame Seeds) (_ : ∀ a, IsMarkovKernel (D a)), IsDirectionPool μ D

def EndpointPoolExists (Λ : Measure Full) : Prop :=
  ∃ (E : Spot → Kernel Full Seeds) (_ : ∀ a, IsMarkovKernel (E a)), IsEndpointPool Λ E

/-- Φ holds for the law of input and exploration, for every surface of random size and every realization. -/
def ForLaws (Φ : Measure Full → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ q : Kernel SurfaceInput P598.Slice, P598.IsRealization .marks (I01.inputLaw x) q → Φ (P598.jointInput .marks x q)

end CriticalFK.P1759
