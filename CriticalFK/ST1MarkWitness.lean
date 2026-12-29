import CriticalFK.ST1Uniformization
import CriticalFK.ST1Witnesses

noncomputable section
namespace CriticalFK.ST1

/-- Incidence gluings preserve the three barycentric coordinates. This map is
useful for proving that the three differently colored corners stay distinct. -/
def barycentricProjection {n : ℕ+} (σ : Rotation n) : FlagSphere σ → Triangle :=
  Quotient.lift Prod.snd (by
    intro x y h
    induction h with
    | rel x y h => rcases h with ⟨i, _, rfl⟩; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih')

theorem triangleCorner_injective : Function.Injective triangleCorner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [triangleCorner] at h

/-- A concrete distinct triple, valid on every flag sphere; these deterministic
marks are witnesses only. The random model still samples iid Euclidean area. -/
def cornerMarks {n : ℕ+} (σ : Rotation n) : MarkTriple σ :=
  ⟨fun i => flagInclusion σ (root n, false) (triangleCorner i), by
    intro i j h
    apply triangleCorner_injective
    exact congrArg (barycentricProjection σ) h⟩

def oneBridgeMarks : MarkTriple oneBridge := cornerMarks oneBridge
def oneLoopMarks : MarkTriple oneLoop := cornerMarks oneLoop

#print axioms barycentricProjection
#print axioms cornerMarks
#print axioms oneBridgeMarks
#print axioms oneLoopMarks

end CriticalFK.ST1
