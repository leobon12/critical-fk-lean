import CriticalFK.P203PlanData
import CriticalFK.P203Campbell

/-! Assembly at an arbitrary qualifying law. The epsilon selector is used
only through its existence specification, also when extra properties are
required of the selected law. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

theorem preliminary43_of_geometry {p : Bool} {Q : Measure WallSample}
    (hQ : SphereGeometry p Q)
    (hL : ∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    (hG : SideGaussian (wallCampbell Q))
    (hC : ∀ᵐ x ∂wallCampbell Q, ∀ s,
      pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole})
    (hM : SigmaFinite ((wallCampbell Q).map Prod.snd)) :
    PreliminaryCoupling43 p Q := by
  let : IsProbabilityMeasure Q := hQ.probability
  exact ⟨hQ.probability, hQ.field,
    hQ.valid.mono (fun _ hv => ⟨hv, valid_enumerates_unmarked hv⟩),
    measurable_unmarked_sample, hQ.cle,
    wallCampbell_sigmaFinite hQ.valid, hL, hG, hC, hM⟩

theorem kernels43 {p : Bool} {Q : Measure WallSample}
    (h : PreliminaryCoupling43 p Q) : KernelPrescription Q := by
  let := P206.wall_standardBorel
  let : IsProbabilityMeasure Q := h.1
  let K := condDistrib (Prod.snd : WallSample → WallSystem) Prod.fst Q
  have hK : IsMarkovKernel K := inferInstance
  have he : auxiliaryLaw.compProd K = Q := by
    rw [← h.2.1]
    change (Q.map Prod.fst).compProd (condDistrib Prod.snd Prod.fst Q) = Q
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_id
  refine ⟨⟨K, hK, he⟩, ?_⟩
  let L : Kernel AuxiliaryField S10.Wall := Kernel.sum (fun n =>
    (K.restrict (measurableSet_wallSlot n)).map (fun S => selectedWall S n))
  refine ⟨L, inferInstance, ?_⟩
  have he' : auxiliaryLaw.compProd K = Q.map id := by
    rw [Measure.map_id]
    exact he
  change auxiliaryLaw.compProd (Kernel.sum (fun n =>
    (K.restrict (measurableSet_wallSlot n)).map (fun S => selectedWall S n))) = _
  rw [P204.counted_readout _ _ _ id measurable_id he'
    _ measurableSet_wallSlot _ measurable_selectedWall]
  rw [wallCampbell,
    Measure.map_sum (measurable_fst.fst.prodMk measurable_snd).aemeasurable]
  congr 1
  funext n
  have hm : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
  rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hm]
  rfl

def selected43 (p : Bool) (extra : Measure WallSample → Prop) : Measure WallSample :=
  Classical.epsilon fun Q => PreliminaryCoupling43 p Q ∧ extra Q

/-- The future FairWalls choice is an instance with `extra = FairWalls`.
No assumption about which witness epsilon chooses occurs in this theorem. -/
theorem selected43_spec (p : Bool) (extra : Measure WallSample → Prop)
    (h : ∃ Q, PreliminaryCoupling43 p Q ∧ extra Q) :
    PreliminaryCoupling43 p (selected43 p extra) ∧ extra (selected43 p extra) :=
  Classical.epsilon_spec h

theorem selected43_full (h : U6_1b43) (p : Bool) (extra : Measure WallSample → Prop)
    (he : ∃ Q, PreliminaryCoupling43 p Q ∧ extra Q) :
    PreliminaryCoupling43 p (selected43 p extra) ∧ extra (selected43 p extra) ∧
      KernelPrescription (selected43 p extra) ∧ Reconstructs (selected43 p extra) := by
  have hs := selected43_spec p extra he
  exact ⟨hs.1, hs.2, h.2 p _ hs.1⟩

end CriticalFK.P203
