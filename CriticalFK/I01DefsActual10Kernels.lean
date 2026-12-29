import CriticalFK.I01DefsActual10Helpers

/-! Histories of the helper prescriptions under the ORIGINAL law, for fixed
main addresses and one fixed offspring disk, p.182 and p.188. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- A finite list of complete fillings as one state of the S19 pool. -/
def fillingState (l : List S08.Filling) : S19.FillingState :=
  ⟨l.map Sigma.fst, fun i => cast (by simp) (l[i.val]'(by simpa using i.isLt)).2⟩

/-- All polygons which are unexplored before prescription `k`, in a fixed order. -/
def unusedPolygons {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (u k : ℕ) : List S08.Filling :=
  (helperPolygons z t u k).keys.filterMap (helperPolygons z t u k).polygon

/-- The prior of prescription `k` in child `u`: the main word with its rings, the
fillings of all OTHER children, and the words of the earlier runs in this child. No
filling of an earlier run and no unexplored polygon is in it. -/
def helperHistory {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (u k : ℕ) : S20.HelperHistory where
  mainWord := z.trace.steps.map Prod.fst
  retainedMainBlocks := [⟨0, (z.trace.steps.eraseIdx u).map fun x => ⟨x.1,x.2,[],[],[],[]⟩⟩]
  queriedSeams := []
  earlierWords := (List.range k).filterMap fun i =>
    (scheduledRun z t u i).map fun q => q.trace.steps.map Prod.fst
  skeletons := []
  originalSeeds := (List.range (2*d)).map fun i => (seedSlot z t u i).getD 0
  unusedPerimeters := (unusedPolygons z t u k).map Sigma.fst
  available := (scheduledRun z t u k).isSome
  startingPerimeter := ((scheduledRun z t u k).map fun q => q.filling.1).getD 0

/-- The run, continued by its tape to the full budget of its starting polygon. -/
def helperAugmentedWord {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (u k : ℕ) : List S08.RawMove :=
  match scheduledRun z t u k with
  | none => []
  | some q => (List.range (F14.segmentBudget q.filling.1)).map (q.increment (runTape z d u k).tail)

/-- Original law at perimeter `p`, fixed addresses `t`, fixed child `u`. -/
def helperKernels (d p : ℕ) (t : Fin d → ℤ) (u : ℕ) : S20.HelperKernelExperiment d where
  historyLaw k := (helperLaw d p).map fun z => helperHistory z t u k
  unusedJoint k := (helperLaw d p).map fun z =>
    (helperHistory z t u k, fillingState (unusedPolygons z t u k))
  augmentedWordJoint k := (helperLaw d p).map fun z =>
    (helperHistory z t u k, helperAugmentedWord z t u k)

theorem fillingState_perimeters (l : List S08.Filling) :
    (fillingState l).1 = l.map Sigma.fst := rfl

end CriticalFK.I01
