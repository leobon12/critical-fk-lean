import CriticalFK.K13OneLaw
import CriticalFK.K13Scale
import CriticalFK.K13Sample
import CriticalFK.K13Users
import CriticalFK.K13Roots

/-! PLAN of K13: what is open about the clause `HasExploration`, and what follows from it. `Gap1` to `Gap3` are new. `Gap4` is a theorem (`K13P598.lean`); `Gap5` to `Gap8`
there are the new texts of `P598.Gap5` to `P598.Gap8`. The other users keep their old tasks (`K13Users.lean`). -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.K13
open I01

/-- Two surfaces with the clause have the same conditional law of tree and places given the marked sphere (`SameKernel` in `K13Tests.lean`; idea, sizes and doubts there).
Pieces: (i) for a Möbius map m of the disk the data with the chart `embed ∘ m`, disk, sources and targets moved by m give the same visits up to m, almost surely
(P157.move_ae, S44.R_coupling, P185, `S07.jumpComponent`); (ii) so the function F of `determines_countable` reads the classes of the charts only; (iii) given the marked sphere the
law of (J', classes of charts, places of the ends and of ρ on the sphere) is explicit: `field`, `fresh`; (iv) compose. -/
def Gap1 : Prop := SameKernel

/-- A surface with the clause exists. Start with
`exploration_of_sample`: it is enough to define J', charts, sources, targets and ρ as random variables on the space of the pair of fans and the weld, with the clauses there. -/
def Gap2 : Prop := RealizedExists

/-- The clause gives `P1761.Explored` (`Explored_of` in `K13Users.lean`; idea in four steps there). -/
def Gap3 : Prop := Explored_of

/-- The fields show the colours of the disks. The numbers 4 to 8 are in `K13P598.lean`. -/
def Gap9 : Prop := ColourRead

/-- One law of the tree for all surfaces with the clause: the repaired half of `P701.Gap2`. -/
theorem oneTreeLaw_plan (g1 : CriticalFK.K13.Gap1) : CriticalFK.K13.OneTreeLaw := oneTreeLaw_of g1

/-- `P1621.CommonTree` for the surfaces with the clause. When the clause stands in `IsSurface`, this is `P1621.CommonTree` word for word. -/
theorem commonTree_plan (g1 : CriticalFK.K13.Gap1) : ∃ q : Kernel MarkedTarget S12.PrimaryInput, IsMarkovKernel q ∧
    ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → HasExploration (inputLaw x) →
      P1621.HasTreeLaw q x := by
  obtain ⟨Θ,i,h⟩ := oneTreeLaw_of g1
  refine ⟨Θ.map Prod.fst,Kernel.IsMarkovKernel.map Θ measurable_fst,fun κ Ω _ x hx hE => ?_⟩
  have := surface_finite hx
  have hi := (surface_input hx).2
  have h1 := congrArg (Measure.map (Prod.map id Prod.fst)) (h κ Ω x hx hE)
  have h2 : Measurable (viewOf .marks) := P1602.viewOf_measurable .marks
  have h3 : Measurable (Prod.map id Prod.fst : MarkedTarget × S12.PrimaryInput × Placements → MarkedTarget × S12.PrimaryInput) :=
    measurable_id.prodMap measurable_fst
  have e1 : (inputLaw x).map seen = x.primary.law.map fun ω => markedTarget (x.sphere ω) (x.height ω) := by
    unfold inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable seen_measurable.aemeasurable hi]
    exact congrArg (fun f => x.primary.law.map f) (funext fun ω => P1602.viewOf_marks _)
  have e2 : ((inputLaw x).map (viewOf .marks)).map (Prod.map id Prod.fst) = x.primary.law.map (P701.treeView x) := by
    unfold inputLaw
    rw [Measure.map_map h3 h2, AEMeasurable.map_map_of_aemeasurable (h3.comp h2).aemeasurable hi]
    refine congrArg (fun f => x.primary.law.map f) (funext fun ω => ?_)
    exact Prod.ext (P1602.viewOf_marks _) rfl
  rw [P1621.HasTreeLaw, ← e1, ← e2, h1, Measure.compProd_map measurable_fst]

/-- The clause which `P1761.GermZeroOne_repaired` (proved in P1761 from named steps) asks for. -/
theorem fromExplored_plan (g3 : CriticalFK.K13.Gap3) (g9 : CriticalFK.K13.Gap9) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    (hE : HasExploration (inputLaw x)) : P1761.FromExplored (inputLaw x) := fromExplored_of g3 g9 hx hE

end CriticalFK.K13
#print axioms CriticalFK.K13.commonTree_plan
#print axioms CriticalFK.K13.fromExplored_plan
