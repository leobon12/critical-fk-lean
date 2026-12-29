import CriticalFK.S14DefsKernels

/-! Full-input profile laws and the evaluated countable vector.
No chart library is an argument of `vector`: its removal cannot be bypassed
by conditioning on a library. All constructors are total. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.S14

structure ProfileExperiment (X L A : Type) (V : A → Type)
    [MeasurableSpace X] [MeasurableSpace L] [∀ a, MeasurableSpace (V a)] where
  joint : Measure (X × ((a : A) → V a))
  localData : X → L
  /-- Sigma algebra of the actual full embedded input and actual sources,
  excluding the added private pool seeds. Its relationship to the ambient
  sigma algebra and neutrality of the conditional vector are theorem targets. -/
  fullInputSigma : MeasurableSpace X

namespace ProfileExperiment
variable {X L A : Type} {V : A → Type}
  [MeasurableSpace X] [MeasurableSpace L] [∀ a, MeasurableSpace (V a)]
  [∀ a, StandardBorelSpace (V a)] [∀ a, Nonempty (V a)]

def inputLaw (D : ProfileExperiment X L A V) : Measure X := D.joint.map Prod.fst
def localLaw (D : ProfileExperiment X L A V) : Measure L := D.inputLaw.map D.localData

/-- Fixed reference version. The fallback is explicit and irrelevant only
after the probability/measurability obligations have been proved. -/
def fullKernel (D : ProfileExperiment X L A V) (a : A) : Kernel X (V a) :=
  if h : IsFiniteMeasure D.joint then
    letI := h
    condDistrib (fun z => z.2 a) Prod.fst D.joint
  else Kernel.const X (Measure.dirac (Classical.choice (inferInstance : Nonempty (V a))))

instance fullKernel_markov (D : ProfileExperiment X L A V) (a : A) :
    IsMarkovKernel (D.fullKernel a) := by
  unfold fullKernel
  split_ifs with h
  · letI := h
    infer_instance
  · infer_instance

def vector (D : ProfileExperiment X L A V) (x : X) : KernelVector A V :=
  kernelVector D.fullKernel x

/-- The vector space standard-Borel theorem is a SEPARATE named obligation.
It is not quietly assumed as a function-space instance. -/
def conditionalVector (D : ProfileExperiment X L A V) : Kernel L (KernelVector A V) :=
  if h : IsFiniteMeasure D.inputLaw ∧ StandardBorelSpace (KernelVector A V) then
    letI := h.1
    letI := h.2
    condDistrib D.vector D.localData D.inputLaw
  else Kernel.const L (Measure.dirac (defaultKernelVector : KernelVector A V))

instance conditionalVector_markov (D : ProfileExperiment X L A V) :
    IsMarkovKernel D.conditionalVector := by
  unfold conditionalVector
  split_ifs with h
  · letI := h.1
    letI := h.2
    infer_instance
  · infer_instance

theorem fullKernel_of_finite (D : ProfileExperiment X L A V)
    [IsFiniteMeasure D.joint] (a : A) :
    D.fullKernel a = condDistrib (fun z => z.2 a) Prod.fst D.joint := by
  simp [fullKernel, (inferInstance : IsFiniteMeasure D.joint)]

theorem vector_mass (D : ProfileExperiment X L A V) (x : X) (a : A) :
    ((D.vector x a : ProbabilityMeasure (V a)) : Measure (V a)) univ = 1 :=
  measure_univ

end ProfileExperiment

def singletonProfileExperiment : ProfileExperiment Unit Unit Unit (fun _ => Unit) :=
  ⟨Measure.dirac ((), fun _ => ()), fun _ => (), inferInstance⟩

example : singletonProfileExperiment.joint univ = 1 := by
  simp [singletonProfileExperiment]

end CriticalFK.S14
