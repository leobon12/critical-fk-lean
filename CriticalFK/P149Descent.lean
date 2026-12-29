import CriticalFK.P149RegularSource
import CriticalFK.P37ClosedDescent
import CriticalFK.P37SphereModels

/-! Closed-carrier descent and the application of the proved sphere-map
criterion. The geometric hypotheses of these deterministic helpers remain
explicit; they are not hypotheses of a claimed L5.5d proof. -/

noncomputable section
open Set Topology
namespace CriticalFK.P149
open S07

/-- A continuous carrier map constant on quotient fibers has a unique
continuous extension to the quotient. Closedness and surjectivity of the
carrier are proved here from the stated tangent/Moore clauses. -/
theorem descend_skeleton {v : CornerPath} {A : AuxiliaryModel v}
    (hT : TangentConfiguration v A) (hM : MooreDecomposition v A)
    (e : AuxiliaryQuotient v A ≃ₜ AuxiliarySphere)
    (g : auxiliarySkeleton v A → AuxiliarySphere) (hg : Continuous g)
    (hconst : ∀ x y : auxiliarySkeleton v A,
      (auxiliarySetoid v A).r x.val y.val → g x = g y) :
    ∃! f : AuxiliaryQuotient v A → AuxiliarySphere,
      Continuous f ∧ ∀ x : auxiliarySkeleton v A,
        f (auxiliaryProjection v A x.val) = g x := by
  letI : T2Space (AuxiliaryQuotient v A) := e.symm.t2Space
  exact P37.closed_carrier_descent (auxiliaryProjection v A)
    (auxiliaryProjection_continuous v A) (auxiliarySkeleton v A)
    (auxiliarySkeleton_isClosed hT) (auxiliarySkeleton_surjects hM) g hg
    (fun x y hxy => hconst x y (Quotient.exact hxy))

/-- The countable closed-cover obligation in the regular-fiber criterion is
discharged by the auxiliary model. Density, GLOBAL singleton regular fibers,
and totally disconnected boundary sections are the remaining inputs. -/
theorem physical_homeomorphism_of_regular_data {v : CornerPath} {A : AuxiliaryModel v}
    (hM : MooreDecomposition v A)
    (e : AuxiliaryQuotient v A ≃ₜ AuxiliarySphere)
    (f : AuxiliaryQuotient v A → AuxiliarySphere) (hf : Continuous f)
    (hdense : Dense (regularImage v A))
    (hreg : ∀ x ∈ regularImage v A, P37.SingletonRegularAt f x)
    (hzero : ∀ y n, IsTotallyDisconnected (boundaryImage v A n ∩ f ⁻¹' {y})) :
    ∃ F : AuxiliaryQuotient v A ≃ₜ AuxiliarySphere, ⇑F = f := by
  letI : T2Space (AuxiliaryQuotient v A) := e.symm.t2Space
  exact P37.SphereModel.homeomorphism_transfer
    (P37.SphereModel.onePoint.symm.trans e.symm) P37.SphereModel.onePoint.symm
    f hf (regularImage v A) hdense hreg (boundaryImage v A)
    (boundaryImage_isClosed v A) (nonregular_covered hM) hzero

end CriticalFK.P149
