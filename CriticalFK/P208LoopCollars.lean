import CriticalFK.P208CarpetLoops

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202 P209

/-- Inclusion in both planar collars is inclusion in their intersection;
the point at infinity is excluded by either inclusion. -/
theorem onSphere_inter (H C : Window) : onSphere (H ⊓ C) = onSphere H ∩ onSphere C := by
  ext x
  constructor
  · rintro ⟨z, ⟨hzH, hzC⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, ⟨z, hzC, rfl⟩⟩
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    obtain ⟨w, hw, he⟩ := hx
    have he' : w = z := OnePoint.coe_injective he
    exact ⟨z, ⟨hz, he' ▸ hw⟩, rfl⟩

/-- One local count and its countably many compact-collar versions.
These equalities are under the original auxiliary law, before either
wall or a child carpet is observed. -/
theorem loop_window_local_collars (hl : S10.L6_2) (q : Bool) (H : Window)
    {E : Set Wall} (hE : MeasurableSet E)
    (hin : ∀ W ∈ E, W.loop.trace ⊆ onSphere H) :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hE J = K (localField H J)) ∧
      ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (LocalAuxiliaryField (H ⊓ oc F)) Wall,
        ∀ᵐ J ∂auxiliaryLaw,
          (K (localField H J)).restrict {W : Wall | W.loop.trace ⊆ onSphere (oc F)} =
            L (localField (H ⊓ oc F) J) := by
  obtain ⟨K, hK⟩ := loop_window_local hl q H hE hin
  refine ⟨K, hK, ?_⟩
  intro F
  let D : Set Wall := {W | W.loop.trace ⊆ onSphere (oc F)}
  have hD : MeasurableSet D := measurableSet_inside (oc F)
  obtain ⟨L, hL⟩ := loop_window_local hl q (H ⊓ oc F) (hD.inter hE) (by
    intro W hW
    rw [onSphere_inter]
    exact subset_inter (hin W hW.2) hW.1)
  refine ⟨L, ?_⟩
  filter_upwards [hK, hL] with J hj hl
  rw [← hj, Kernel.restrict_apply, Measure.restrict_restrict hD]
  exact hl

/-- Finite expected count gives finite conditional intensity under the
uncounted source law as well. -/
theorem finite_kernel_mass_ae {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Z) [IsSFiniteKernel K]
    [IsFiniteMeasure (μ.compProd K)] : ∀ᵐ x ∂μ, K x univ < ∞ := by
  apply ae_lt_top (K.measurable_coe .univ)
  have he : ∫⁻ x, K x univ ∂μ = (μ.compProd K) univ := by
    rw [Measure.compProd_apply .univ]
    rfl
  rw [he]
  exact measure_ne_top _ _

/-- Read an uncapped local loop intensity from a real field in a larger
domain. -/
def realLocalCount {H U : Window} (hHU : H ≤ U)
    (K : Kernel (LocalAuxiliaryField H) Wall) : Kernel (Fld U) Wall :=
  K.comap (fun T => reduceField commonPeriod (restrictField H T))
    ((Lib.N22_1Fin.measurable_reduceField commonPeriod).comp (P201.res_meas hHU))

/-- The local identities hold under the Gaussian law in almost every
counted parent side, simultaneously for every rational collar. No
conditional independence of two observed wall systems is assumed. -/
theorem side_loop_count_collars (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)]
    (H : Window) {D : Set Wall} (hD : MeasurableSet D)
    (hin : ∀ W ∈ D, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hD))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hD J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s),
        (∀ᵐ T ∂gffLaw (sideWindow W s) (fun _ => W.datum s),
          realLocalCount hHU K T univ < ∞) ∧
        ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (Fld (H ⊓ oc F)) Wall,
          ∀ᵐ T ∂gffLaw (sideWindow W s) (fun _ => W.datum s),
            ((realLocalCount hHU K).restrict (measurableSet_inside (oc F))) T =
              L (restrictField (H ⊓ oc F) T) := by
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  obtain ⟨K, hK, hcoll⟩ := loop_window_local_collars hl q H hD hin
  choose L hL using hcoll
  have hg : ∀ᵐ J ∂auxiliaryLaw, K (localField H J) univ < ∞ ∧
      ∀ F : Finset (ℕ × ℕ),
        (K (localField H J)).restrict {W : Wall | W.loop.trace ⊆ onSphere (oc F)} =
          L F (localField (H ⊓ oc F) J) := by
    filter_upwards [hK, finite_kernel_mass_ae auxiliaryLaw ((loopIntensity q).restrict hD),
      ae_all_iff.2 hL] with J hj hf hc
    exact ⟨hj ▸ hf, hc⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_wall_field_of hb p hfin hg,
    ae_all_iff.2 (fun s => side_law hb p hE hfin s)] with W hw hs
  intro s hHU
  have hr : Measurable (restrictField (U := ⊤) (sideWindow W s)) := P201.res_meas le_top
  constructor
  · rw [← (hs s).2]
    apply ae_map_of hr
    filter_upwards [hw] with T hT
    change K (reduceField commonPeriod (restrictField H
      (restrictField (sideWindow W s) T))) univ < ∞
    rw [← localField_reduce_restrict H (sideWindow W s) hHU T]
    exact hT.1
  · intro F
    refine ⟨(L F).comap (reduceField commonPeriod)
      (Lib.N22_1Fin.measurable_reduceField commonPeriod), ?_⟩
    rw [← (hs s).2]
    apply ae_map_of hr
    filter_upwards [hw] with T hT
    change (K (reduceField commonPeriod (restrictField H
      (restrictField (sideWindow W s) T)))).restrict _ =
      L F (reduceField commonPeriod (restrictField (H ⊓ oc F)
        (restrictField (sideWindow W s) T)))
    rw [← localField_reduce_restrict H (sideWindow W s) hHU T,
      ← localField_reduce_restrict (H ⊓ oc F) (sideWindow W s)
        (inf_le_left.trans hHU) T]
    exact hT.2 F

end CriticalFK.P208
