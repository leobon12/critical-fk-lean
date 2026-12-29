import CriticalFK.P51ChaosReaders
import CriticalFK.P51RestrictedLaw
import CriticalFK.P51ReferenceArea
import CriticalFK.P51JointLaws

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

/-- Sampling on separated compact patches, with a single retained joint
observation. Only fixed deterministic null sets are used for each local area. -/
theorem separated_sampling_ac (A : AreaReader) (q : ℝ)
    {X : Type} [MeasurableSpace X] (P : Measure X)
    {h : X → CylinderField} (hh : Measurable h)
    {M : X → Measure ℂ} (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1)
    (H : FiniteSlabAC (P.map h)) {k m : ℕ} (hk : 1 ≤ k)
    (U : Fin k → Set ℂ) (D : Fin k → Window) (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hs : SeparatedPatches U D V)
    (hρ : ∀ j, (∫ z : ℂ, ρ j z) = 1)
    (he : ∀ i, ∀ᵐ x ∂P, (M x).restrict (U i) =
      (A.read deletedPlane (chargedCylinder q (h x))).restrict (U i)) :
    (((P.bind (sampleKernel k M)).map (fun x => (jointPin V ρ (h x.1), x.2))).restrict
      {x | ∀ i, x.2 i ∈ U i}) ≪
      (observationReference V ρ).prod
        (Measure.pi (fun i => cylinderLebesgue.restrict (U i))) := by
  by_cases hne : ∀ i, (points (D i)).Nonempty
  · have hD (i) : D i ≤ deletedPlane := subset_closure.trans (hs.1 i).2.2.2.1
    have hV (j) : V j ≤ deletedPlane := subset_closure.trans (hs.2.2.1 j).2
    have hU (i) : MeasurableSet (U i) := (hs.1 i).1.measurableSet
    obtain ⟨R, Q, hpR, hpQ, hlQ, hR, hj⟩ :=
      separated_pinned_law hk hs hne ρ hρ H
    letI := hpR
    letI := hpQ
    let f : X → ∀ j, Fld (V j) := fun x => jointPin V ρ (h x)
    let g : X → ∀ i, Fld (D i) := fun x i =>
      pin (unitTest (D i)) (restrictField (D i) (h x))
    have hf : Measurable f := (P50.measurable_jointPin V ρ hV).comp hh
    have hg : Measurable g := measurable_pi_iff.mpr fun i =>
      (P50.measurable_pin_restrict (hD i) (unitTest (D i))).comp hh
    let N : Fin k → (∀ i, Fld (D i)) → Measure ℂ :=
      fun i z => normalizedRestriction (A.read (D i) (z i)) (U i)
    have hN (i) : Measurable (N i) :=
      (measurable_normalizedRestriction (A.measurable (D i)) (hU i)).comp (measurable_pi_apply i)
    have hN1 (i) (z : ∀ i, Fld (D i)) : N i z univ ≤ 1 :=
      normalizedRestriction_le_one _ _
    have hd : ∀ᵐ x ∂P, ∀ i, (M x).restrict (U i) ≪ N i (g x) := by
      filter_upwards [ae_all_iff.mpr he] with x hx i
      rw [hx i]
      exact (A.local_domination q (hD i) (hU i) (hs.1 i).2.1 (h x)).trans
        (restrict_ac_normalizedRestriction _
          ((A.localMeasure (D i) (g x i)).2 (U i) (hs.1 i).1 (hs.1 i).2.1))
    have hsamp := restricted_sample_ac P hf hg hm h1 k U hU N hN hN1 hd
    have hjm : Measurable (fun y : CylinderField => (jointPin V ρ y,
        fun i => pin (unitTest (D i)) (restrictField (D i) y))) :=
      (P50.measurable_jointPin V ρ hV).prodMk
        (measurable_pi_iff.mpr fun i => P50.measurable_pin_restrict (hD i) (unitTest (D i)))
    rw [Measure.map_map hjm hh] at hj
    haveI (i : Fin k) : IsFiniteMeasure (cylinderLebesgue.restrict (U i)) :=
      cylinderLebesgue_compact (hs.1 i).1 ((hs.1 i).2.1.trans (hD i))
    have hc := independent_observation_samples_ac Q R hj
      (fun i => A.read (D i)) (fun i => A.measurable (D i)) U hU cylinderLebesgue
      (fun i N hNm hNU h0 => A.null (D i) (Q i) (hpQ i) (hlQ i)
        (U i) (hs.1 i).1 (hs.1 i).2.1 N hNm hNU
        (cylinderLebesgue_null hNm (hNU.trans ((hs.1 i).2.1.trans (hD i))) h0))
    exact (hsamp.trans hc).trans (hR.prod Measure.AbsolutelyContinuous.rfl)
  · push_neg at hne
    obtain ⟨i, hi⟩ := hne
    have hUi : U i = ∅ := subset_empty_iff.mp (hi ▸ (hs.1 i).2.1)
    have hevent : {x : (∀ j, Fld (V j)) × (Fin k → ℂ) | ∀ i, x.2 i ∈ U i} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa only [hUi, mem_empty_iff_false] using hx i
    rw [hevent, Measure.restrict_empty]
    exact Measure.AbsolutelyContinuous.zero _

end CriticalFK.P51
