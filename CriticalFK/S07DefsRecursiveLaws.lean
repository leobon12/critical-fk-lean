import CriticalFK.S07DefsRecursion
import CriticalFK.S06DefsEstimates

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

def treeBranch (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (v : Node) : CriticalBranch :=
  match treeStates c w.1 v with
  | some s => s.branch
  | none => emptyBranch S05.D (parentComponent (geometricMarks 0 0))

/-- The actual (rational-probe) index of the component cut off at the jump with
label `k` of the enumeration of the length path of `b`. -/
def cutIndex (b : CriticalBranch) (k : ℕ) : Option ℕ :=
  match jumpEnumeration (branchPath b) k with
  | none => none
  | some j =>
    if h : ∃ n ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = toBool j.2
    then some (Nat.find h) else none

/-- The actual node reached by a list of jump labels, first label first. -/
def jumpNode (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) : Option Node :=
  a.foldl (fun o k => o.bind fun v => (cutIndex (treeBranch c w v) k).map fun n => v ++ [n])
    (some [])

def jumpBranch (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) : CriticalBranch :=
  match jumpNode c w a with
  | some v => treeBranch c w v
  | none => emptyBranch S05.D (parentComponent (geometricMarks 0 0))

/-- The length of the node, read from the length path of its parent. -/
def nodeLength (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) : ℝ :=
  match a.getLast? with
  | none => s
  | some k => jumpSize (branchPath (jumpBranch c w a.dropLast)) k

/-- Length paths of the strict ancestors. -/
@[instance_reducible]
def ancestorJumpPast (c : ℝ) (a : List ℕ) :
    MeasurableSpace (RecursiveInput × ST3.LoopCollection) :=
  MeasurableSpace.comap (fun w =>
    fun k : Fin a.length => branchPath (jumpBranch c w (a.take k.val))) inferInstance

/-- On every event of the ancestor length past on which the node exists: the
branch is a measurable readout; its disk has the recorded length; its length path
is the corner path from a fresh uniform split of that length; its cut disks are
matched with the jumps; and its cut and remaining disks have the marked kernels.
A node is addressed by the JUMP labels of the length paths of its ancestors, never by
the rational probes of the embedding, whose presence is no function of the lengths. `s` is the length of the root disk. -/
def TreeMarkedLaw (s : ℝ) (Q : Measure (RecursiveInput × ST3.LoopCollection))
    (c : ℝ) : Prop :=
  ∀ a A, MeasurableSet[ancestorJumpPast c a] A →
    (∀ᵐ w ∂Q.restrict A, (jumpNode c w a).isSome) →
    AEMeasurable (fun w => jumpBranch c w a) (Q.restrict A) ∧
    (∀ᵐ w ∂Q.restrict A,
      ((jumpBranch c w a).parent.disk.1.2.2 univ).toReal = nodeLength s c w a ∧
      MatchedJumps (jumpBranch c w a)) ∧
    (Q.restrict A).map (fun w => branchPath (jumpBranch c w a)) =
      (Q.restrict A).bind (fun w => uniformSplitLaw (nodeLength s c w a)) ∧
    FullMarkedLaw (Q.restrict A) (fun w => jumpBranch c w a) ∧
    MarkedPastLaw (Q.restrict A) (fun w => jumpBranch c w a)

/-- The charge mismatch is ξ₀(Q₀−2); no critical metric is used. -/
def ProxyChange (parent child : S04.DiskState) (F : ℂ → ℂ) : Prop :=
  ∀ p : S06.InteriorPath IGBlueprint.D,
    S06.length (S06.unitProxy 2 parent.1) (F ∘ p.val) 0 1 =
      S06.weightedLength (S06.unitProxy 2 child.1)
        (fun z => ENNReal.ofReal (Real.rpow ‖deriv F z‖ (S06.xi0 * (S06.Q0 - 2)))) p.val

/-- The parent-to-jump and parent-to-post comparisons, p. 65: for every cut disk and for
the remaining disk just after each cut. The proxy is a chosen version, right almost surely
for each law of the field, so it may be read at countably many domains of one branch only,
not at the remaining disks of all times; for a FIXED time see `PostProxy` in P5_7b. -/
def BranchProxy (b : CriticalBranch) : Prop :=
  ∀ n ch, b.exploration.offspring n = some ch →
    ProxyChange b.parent.disk.1 ch.disk.1 ch.chart ∧
    ∀ post, b.exploration.remaining ch.time = some post →
      ProxyChange b.parent.disk.1 post.disk.1 post.chart

def PostProxy (b : CriticalBranch) (t : ℝ≥0) : Prop :=
  ∀ post, b.exploration.remaining t = some post →
    ProxyChange b.parent.disk.1 post.disk.1 post.chart

def RecursiveProxy (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : Prop :=
  ∀ v s, treeStates c w.1 v = some s →
    ProxyChange w.1.1.1 s.branch.parent.disk.1 s.intoAncestor

/-- All schedules use the same J; the existence and measurable-selection
clauses are separate from the raw equations and allow no exceptional choices.
Measurability is almost sure for the law of the input: the readout of an exceptional
geometry takes infima over uncountably many times. The last clause says on the samples
that parent and signed exploration are the prescribed critical cut; hence everything
which holds almost surely for `cutSampleLaw 2 z` holds for the branch in the field. -/
def CountableContinuation (z : ℝ × ℝ) (c : ℝ) : Prop :=
  (∀ R, AdmissibleProtocol R →
    AEMeasurable (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
      launchFamily w.1.1 c w.1.2 w.2 R) ((signedInputLaw z c).prod freshUniforms) ∧
    ∀ᵐ w ∂(signedInputLaw z c).prod freshUniforms,
      LaunchEquations w.1.1 c w.1.2 w.2 R (launchFamily w.1.1 c w.1.2 w.2 R)) ∧
  CompatibleLists z c ∧
  AEMeasurable (signedSample c) (signedInputLaw z c) ∧
  (signedInputLaw z c).map (signedSample c) = cutLaw z ∧
  (signedInputLaw z c).map (fun w => branchInField w.1 c w.2) = (cutLaw z).map (cutReadout 2) ∧
  ForkContinuation z c

/-- The pull-back of almost-sure properties of the critical cut to the common field. -/
theorem CountableContinuation.ae_branchInField {z : ℝ × ℝ} {c : ℝ}
    (h : CountableContinuation z c) {R : CriticalBranch → Prop}
    (hR : ∀ᵐ p ∂cutLaw z, R (cutReadout 2 p)) :
    ∀ᵐ w ∂signedInputLaw z c, R (branchInField w.1 c w.2) := by
  rw [← h.2.2.2.1] at hR
  exact ae_of_ae_map h.2.2.1 hR

example (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) :
    jumpBranch c w [] = treeBranch c w [] := rfl
example (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : nodeLength s c w [] = s := rfl

theorem CountableContinuation.fixed_list {z : ℝ × ℝ} {c : ℝ} [SFinite (signedInputLaw z c)] (h : CountableContinuation z c) (u : ℕ → ℝ)
    (hu : ∀ n, 0 < u n ∧ u n < 1) : ∀ᵐ w ∂signedInputLaw z c, ∀ i j,
      CompatibleBranches (branchInField (freshMarked w.1.1 (u i)) c w.2)
        (branchInField (freshMarked w.1.1 (u j)) c w.2) := by
  have h1 := h.2.1 (Measure.dirac u) inferInstance ((ae_dirac_iff (by measurability)).2 hu)
  rw [Measure.dirac_prod] at h1
  filter_upwards [ae_of_ae_map (by fun_prop) h1] with w hw i j using (hw i j).1

def nodeSample (st : LaunchState) : CutSample :=
  signedSample st.constant ((st.branch.parent.disk, st.branch.parent.target), st.auxiliary)

def NodeGeometry (Q : Measure (RecursiveInput × ST3.LoopCollection)) (c : ℝ) : Prop :=
  ∀ R : S05.Geometry → Prop, (∀ᵐ g ∂S44.critLaw, R g) →
    ∀ᵐ w ∂Q, ∀ v st, treeStates c w.1 v = some st → R (nodeSample st).2

def NodeField (Q : Measure (RecursiveInput × ST3.LoopCollection)) (c : ℝ) : Prop :=
  ∀ a A, MeasurableSet[ancestorJumpPast c a] A →
    (∀ᵐ w ∂Q.restrict A, (jumpNode c w a).isSome) →
    MoT.Anc.LocGFF dWin
      ((Q.restrict A).map fun w => S05.unitField 2 (jumpBranch c w a).parent.disk.1)

def LoopsSurvive (Q : Measure (RecursiveInput × ST3.LoopCollection)) (c : ℝ) : Prop :=
  ∀ᵐ w ∂Q, ∀ v st, treeStates c w.1 v = some st → ∀ i : ST3.Occurrence w.2,
    (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' (st.intoAncestor '' IGBlueprint.D) →
    ∃ j ch, st.branch.exploration.offspring j = some ch ∧
      ((ch.positive = true ∧
          OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) =
            (ST3.occurrenceLoop i).trace) ∨
        (ST3.occurrenceLoop i).trace ⊆
          OnePoint.some '' ((st.intoAncestor ∘ ch.chart) '' IGBlueprint.D))

end CriticalFK.S07
