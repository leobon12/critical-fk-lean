import CriticalFK.P885Weight
import CriticalFK.P885Exact
import CriticalFK.P597Plan
import CriticalFK.P511Topology
import CriticalFK.P967Disks
import CriticalFK.P529
import ParameterizedWalk.Coupling.ContinuousConvergence

/-! P885: Gap4 of the plan P597. The weighted limit, and the change of units. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P885
open I01 P597

/-- **Gap4 of the plan P597.** -/
theorem Gap4_of : CriticalFK.P597.Gap4 := by
  intro d hd w hw _ hold hfin hexact hjoint htail
  obtain ⟨hr, hP, hP', hratio, hF, -, -, hnew⟩ := hd
  have hb (Q : ℝ) : IsProbabilityMeasure (referenceBlockLaw d.c d.b Q) := P529.D7_14_actual_of d.c d.b Q
  have hs := P551.blockSeeds_probability
  have ha (Q : ℝ) : IsProbabilityMeasure (augmentedReferenceLaw d.c d.b Q) := by
    unfold augmentedReferenceLaw; infer_instance
  have hread (j : ℕ) (Q : ℝ) := P967.readout_borel.1 d.c d.b Q _ (hF j d.c d.b)
  have hre (j : ℕ) : IsProbabilityMeasure (d.reunit j) :=
    (Measure.isProbabilityMeasure_map_iff (hread j (d.P j)).aemeasurable).2 (ha _)
  -- the limit of the new law in the old units
  obtain ⟨hρ, hweak⟩ := weak_of_tails (μ := d.lift) (R := d.old) (w := fun z => w z.1)
    (hw.comp measurable_fst) (hexact.mono fun j hj => (hj ▸ hre j :)) hfin hjoint htail
  set ρ := d.old.withDensity fun z => ENNReal.ofReal (w z.1) with hρd
  have hold' : ParameterizedWalk.WeakTendsto atTop d.reunit ρ := fun f =>
    (hweak.2.2 f).congr' (hexact.mono fun j hj => by
      change _ = ∫ x, f x ∂d.reunit j
      rw [hj]; rfl)
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, lintegral_map hw.ennreal_ofReal measurable_fst]
    have h := hρ.measure_univ
    rwa [hρd, withDensity_apply _ .univ, Measure.restrict_univ] at h
  -- the change of units
  obtain ⟨f1, f2, f3⟩ := factors hr hP hP' hratio
  have hc := conv_unitPair (durations d.c d.b) f1 f2 f3 (inv_pos.2 hr) (inv_pos.2 hr)
    (inv_pos.2 (sq_pos_of_pos hr))
  have hmap := ParameterizedWalk.weakTendsto_map_of_continuous_convergence hold'
    (S := fun _ => univ) (fun n => by rw [compl_univ, measure_empty])
    (fun n => measurable_unitPair (durations d.c d.b) (d.P n / d.P' n)
      (clockFactor (d.P n) (d.P' n)) (areaFactor (d.P n) (d.P' n)))
    (measurable_unitPair (durations d.c d.b) d.r⁻¹ d.r⁻¹ (d.r ^ 2)⁻¹) (N := ∅) measure_empty
    fun y _ u hu yk _ hyk => (hc y).comp (hu.prodMk hyk)
  have he : (fun z : Pair => (convertParameter d.r z.1,convertPayload d.r z.2)) =
      unitPair (durations d.c d.b) d.r⁻¹ d.r⁻¹ (d.r ^ 2)⁻¹ :=
    funext fun z => (unitPair_limit _ hr z).symm
  rw [he]
  have := hnew.2.1
  have : IsFiniteMeasure (ρ.map (unitPair (durations d.c d.b) d.r⁻¹ d.r⁻¹ (d.r ^ 2)⁻¹)) :=
    inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique (hnew.2.2 f) ((hmap f).congr' ?_)
  filter_upwards [hP.eventually_gt_atTop 1, hP'.eventually_gt_atTop 1] with j a b
  have e : (d.reunit j).map (unitPair (durations d.c d.b) (d.P j / d.P' j)
      (clockFactor (d.P j) (d.P' j)) (areaFactor (d.P j) (d.P' j))) =
      referencePairLaw d.c d.b (d.P' j) (d.F j d.c d.b) := by
    rw [ReferenceProblem.reunit, Measure.map_map (measurable_unitPair _ _ _ _) (hread j _),
      referencePairLaw]
    exact congrArg (fun g => Measure.map g _) (funext fun z => (pair_exact a b z.1 z.2 _).symm)
  rw [e]

end CriticalFK.P885
