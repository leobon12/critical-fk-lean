import CriticalFK.S07StatementsPolarity
import CriticalFK.P37SphereModels
import MoT.Pf.S01_T1
import Mathlib.Topology.Homeomorph.Quotient

/-! Moore's theorem transported to the auxiliary sphere used in §5.1.
The geometric decomposition hypotheses are explicit inputs to this helper.
Source: Moore, Theorem 22, p. 425; sphere formulation DMS, Proposition 1.8.
The imported theorem is proved in `MoT.Pf.S01_T1`. -/

noncomputable section
open Set Topology
namespace CriticalFK.P144
open S07

theorem quotient_sphere_of_moore {v : CornerPath} {A : AuxiliaryModel v}
    (h : MooreDecomposition v A) :
    Nonempty (AuxiliaryQuotient v A ≃ₜ AuxiliarySphere) := by
  let e : P37.Sphere ≃ₜ AuxiliarySphere := P37.SphereModel.onePoint.symm
  let r : Setoid P37.Sphere := (auxiliarySetoid v A).comap e
  have hc : IsClosed {p : P37.Sphere × P37.Sphere | r p.1 p.2} :=
    h.1.preimage (e.continuous.prodMap e.continuous)
  have he (x : P37.Sphere) : {y | r x y} = e ⁻¹' {y | (auxiliarySetoid v A).r (e x) y} := rfl
  have hconn (x : P37.Sphere) : IsConnected {y | r x y} := by
    rw [he, ← e.image_symm]
    exact (h.2 (e x)).2.1.image _ e.symm.continuous.continuousOn
  have hp (x : P37.Sphere) : {y | r x y} ≠ univ := by
    intro hx
    apply (h.2 (e x)).2.2.1
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    exact show z ∈ {y | r x y} from hx ▸ mem_univ z
  have hn (x : P37.Sphere) : IsConnected {y | r x y}ᶜ := by
    rw [he, ← preimage_compl, ← e.image_symm]
    exact (h.2 (e x)).2.2.2.1.image _ e.symm.continuous.continuousOn
  obtain ⟨f⟩ := (MoT.Pf.S01_T1.prop_1_1 r hc hconn hp).2 hn
  let q : Quotient r ≃ₜ AuxiliaryQuotient v A :=
    Homeomorph.Quotient.congr e (fun _ _ => Iff.rfl)
  exact ⟨(q.symm.trans f).trans e⟩

end CriticalFK.P144
