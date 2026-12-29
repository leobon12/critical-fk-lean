import CriticalFK.P587Skeleton
import CriticalFK.P397Laws

/-! A single offspring disk, with the same finite private tapes as the actual
experiment. This separates the adaptive exploration from the main disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P573
open I01

abbrev LocalSample := S08.Filling × List RunTape
instance : MeasurableSpace LocalSample := ⊤
instance : DiscreteMeasurableSpace LocalSample := ⟨fun _ => trivial⟩

def localLength (J : S08.Filling) : ℕ :=
  (Finset.range (P587.weight J + 1)).sup F14.segmentBudget

def localTapes (d : ℕ) (J : S08.Filling) : Measure LocalSample :=
  (Measure.pi fun _ : Fin (2*d) =>
    (Measure.pi fun _ : Fin (S03.diskLoops J.2) => coinLaw).prod
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (localLength J))).map fun w =>
        (J, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩)

def localLaw (d q : ℕ) : Measure LocalSample :=
  (S03.criticalDisk q).bind fun D => localTapes d ⟨q,D⟩

instance localTapes_probability (d : ℕ) (J : S08.Filling) :
    IsProbabilityMeasure (localTapes d J) := by
  have : IsProbabilityMeasure
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (localLength J)) := by
    unfold S08.rawWordLaw
    infer_instance
  exact P397.map_probability (measurable_of_countable _).aemeasurable

instance local_probability (d q : ℕ) : IsProbabilityMeasure (localLaw d q) :=
  P397.bind_probability _ _ fun _ => localTapes_probability _ _

def localTape (x : LocalSample) (k : ℕ) : RunTape := x.2[k]?.getD ⟨[],[]⟩

def localPolygons (x : LocalSample) (seed : ℕ → Option ℕ) (k : ℕ) : PolygonState :=
  polygonsBefore x.1 seed (fun i => (localTape x i).coins) k

def localRun (x : LocalSample) (seed : ℕ → Option ℕ) (k : ℕ) : Option HelperRun :=
  helperRun x.1 seed (fun i => (localTape x i).coins) k

def localUnused (x : LocalSample) (seed : ℕ → Option ℕ) (k : ℕ) : S19.FillingState :=
  fillingState ((localPolygons x seed k).keys.filterMap (localPolygons x seed k).polygon)

def localHistory (x : LocalSample) (seed : ℕ → Option ℕ) (k : ℕ) : S20.HelperHistory where
  mainWord := []
  retainedMainBlocks := []
  queriedSeams := []
  earlierWords := (List.range k).filterMap fun i =>
    (localRun x seed i).map fun r => r.trace.steps.map Prod.fst
  skeletons := []
  originalSeeds := []
  unusedPerimeters := (localUnused x seed k).1
  available := (localRun x seed k).isSome
  startingPerimeter := ((localRun x seed k).map fun r => r.filling.1).getD 0

def localAugmented (x : LocalSample) (seed : ℕ → Option ℕ) (k : ℕ) : List S08.RawMove :=
  match localRun x seed k with
  | none => []
  | some r => (List.range (F14.segmentBudget r.filling.1)).map
      (r.increment (localTape x k).tail)

/-- The invariant tests every atom of the complete list of unopened fillings. -/
def LocalFresh (d q : ℕ) (seed : ℕ → Option ℕ) (k : ℕ) : Prop :=
  ∀ (h : S20.HelperHistory) (F : S19.FillingState),
    localLaw d q {x | localHistory x seed k = h ∧ localUnused x seed k = F} =
      localLaw d q {x | localHistory x seed k = h} *
        S19.freshFillingState h.unusedPerimeters {F}

def balancedWordLaw (q : ℕ) : Measure (List S08.RawMove) :=
  (finiteBalancedLaw q).map fun z =>
    List.ofFn fun i : Fin (F14.segmentBudget q) => z.increment i

def outerSeed {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) (u : ℕ) : ℕ → Option ℕ :=
  seedSlot (⟨z,[]⟩ : HelperSample) t u

def outerPerimeter (z : FiniteBalancedSample) (u : ℕ) : ℕ :=
  ((balancedTrace z.code).fillingAt u).1

/-- Restore the main word, other children and prescribed seed labels. The local
history already contains exactly the earlier words and current polygon sizes. -/
def decorateHistory {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) (u : ℕ)
    (h : S20.HelperHistory) : S20.HelperHistory :=
  { h with
    mainWord := (balancedTrace z.code).steps.map Prod.fst
    retainedMainBlocks := [⟨0, ((balancedTrace z.code).steps.eraseIdx u).map
      fun x => ⟨x.1,x.2,[],[],[],[]⟩⟩]
    originalSeeds := (List.range (2*d)).map fun i => (outerSeed z t u i).getD 0 }

theorem history_probability (hP : I01.HelperProbability) (d p : ℕ) (t : Fin d → ℤ)
    (u : ℕ) (k : Fin (2*d)) : IsProbabilityMeasure ((helperKernels d p t u).historyLaw k) := by
  let _ := (hP d p).1
  exact P397.map_probability (measurable_of_countable _).aemeasurable

theorem balancedWord_domination (hR : I01.MainRawDomination) :
    ∃ (C : ℝ≥0∞) (q₀ : ℕ), C < ∞ ∧ ∀ q ≥ q₀,
      balancedWordLaw q ≤ C •
        (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget q)).map List.ofFn := by
  obtain ⟨q₀,C,hC,h⟩ := hR
  refine ⟨C,q₀,hC,fun q hq => ?_⟩
  have hm := Measure.map_mono (h q hq) (measurable_of_countable List.ofFn)
  rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at hm
  exact hm

end CriticalFK.P573
