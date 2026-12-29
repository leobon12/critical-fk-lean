import CriticalFK.P534Mosaic
import CriticalFK.P1703
import CriticalFK.P534Freed

/-! P534: **measurable charts for exact sizes** (after `P1703.Gap6_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 P557 P1637 P1641 P1703

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {n : ℕ → ℕ}

/-- `P1637.Charted` for exact sizes. -/
structure UnitCharted (n : ℕ → ℕ) (x : RawSurfaceData Ω) : Prop extends UnitBare n x where
  charts : HasMeasurableCharts x.primary
  positive : ∀ᵐ ω ∂x.primary.law, ∀ j, S09.PositivePlacement (x.finiteMarked j ω).1 (x.primary.placement ω j)
  chartMarks : FreeMarksGiven x.primary.law (chartsRead x) (embeddedPart x)

theorem unit_prob (h : UnitBare n x) : IsProbabilityMeasure x.primary.law := h.primary.2.2.2.1.1

theorem unit_maps (h : UnitBare n x) : Measurable (mapsRead x) :=
  h.primary.2.2.2.1.2.1.prodMk (measurable_pi_iff.2 fun j => (h.primary.2.2.1 j).1)

theorem unit_past (h : UnitBare n x) : Measurable (neutralPast x) :=
  h.primary.2.2.2.1.2.1.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (h.primary.2.2.1 j).1)

theorem unit_not_dirac (h : UnitBare n x) (a : S12.PrimaryInput × (ℕ → UnmarkedSample)) :
    x.primary.law.map (neutralPast x) ≠ Measure.dirac a := by
  let F : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ := fun v => P589.unmarkedSeed (v.2 0)
  have hF : Measurable F := P589.unmarkedSeed_measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
  intro he
  have h1 := congrArg (fun μ => μ (F ⁻¹' {F a})) he
  rw [Measure.map_apply (unit_past h) (hF (measurableSet_singleton _)),
    Measure.dirac_apply' _ (hF (measurableSet_singleton _))] at h1
  obtain ⟨hm,hl⟩ := h.primary.2.2.1 0
  have hP : 0 < x.primary.scale 0 := by rw [h.primary.2.1]; exact unitScale_pos _
  have h2 : x.primary.law ((neutralPast x) ⁻¹' (F ⁻¹' {F a})) = 0 := by
    have h3 := P1164.exact_ac_pair (n 0) hP (P589.pair_level_null (x.primary.scale 0) (F a))
    rw [← hl, Measure.map_apply hm (P589.palmSeed_measurable (measurableSet_singleton _))] at h3
    exact h3
  simp [h2] at h1

/-- E is measurable up to a null set. -/
theorem unit_embedded (h : UnitBare n x) : AEMeasurable (embeddedPart x) x.primary.law := by
  have := unit_prob h
  obtain ⟨q,hq,he⟩ := h.neutral
  exact measurable_snd.comp_aemeasurable (P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    (unit_past h) (unit_not_dirac h) (q.comap Prod.fst measurable_fst) he)
end

/-- **The placements may be chosen as random variables, all of them positive.** -/
theorem unit_charts (h9 : CriticalFK.S08.P5_9) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : RawSurfaceData Ω} {n : ℕ → ℕ}
    (hx : UnitBare n x) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'), UnitCharted n y ∧
      ∀ g, Freed P1704.meanMarks n x g → Freed P1704.meanMarks n y g := by
  obtain ⟨⟨L,hL,hL1,-⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  have hpr := unit_prob hx
  have hreads : ∀ᵐ ω ∂x.primary.law, Reads L x ω := by
    have h1 := ae_restrict_of_ae (s := {z : S09.SphereMarked | z.2.2 = false}) (P192.marked_of_sample hL1)
    exact ae_of_ae_map hx.sphere.aemeasurable (hx.small.ae_le h1)
  have hE := unit_embedded hx
  have hr : AEMeasurable (readOf x) x.primary.law :=
    (unit_maps hx).aemeasurable.prodMk (erase_measurable.comp_aemeasurable hE)
  obtain ⟨G,hG,hsel⟩ : ∃ G : Reading → ChartSeq, Measurable G ∧ ∀ᵐ q ∂x.primary.law.map (hr.mk _),
      (∃ y, Fit x.primary.scale L (recOf (q,y))) → Fit x.primary.scale L (recOf (q,G q)) := by
    let _ := upgradeStandardBorel Reading
    let _ := upgradeStandardBorel ChartSeq
    exact IGBlueprint.Lib.N29_12Fin.exists_selection (fit_ana x.primary.scale hL _ inferInstance inferInstance) _
  -- the new charts, as a function of the reading
  let K : Reading → ChartSeq := fun q => fixSeq (q,G q)
  have hK : Measurable K := fixSeq_measurable.comp (measurable_id.prodMk hG)
  let c : Ω → ChartSeq := fun ω => K (hr.mk _ ω)
  have hc : Measurable c := hK.comp hr.measurable_mk
  have hcr : ∀ᵐ ω ∂x.primary.law, c ω = K (readOf x ω) := hr.ae_eq_mk.mono fun ω h => congrArg K h.symm
  have hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j := (unit_scale_top hx.primary).eventually_ge_atTop 1
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := hx.primary
  have hfit : ∀ᵐ ω ∂x.primary.law, Fit x.primary.scale L (recOf (readOf x ω,c ω)) := by
    filter_upwards [ae_of_ae_map hr.measurable_mk.aemeasurable hsel, hr.ae_eq_mk, hcr, p7, p9, cauchy_iff.1 p12, hx.spatial, hreads]
      with ω a1 a2 a3 a4 a5 a6 a7 a8
    rw [← a2] at a1
    rw [a3]
    exact fit_fix (z := (readOf x ω,G (readOf x ω))) (a1 ⟨_,fit_old hP a4.1 a5.1 a5.2.1 a5.2.2.1 a6 a7 a8⟩)
  have hprim : IsUnitPrimaryExtraction n (withCharts x c).primary := by
    refine ⟨p0,p1,p2,p3,p4,p5,new_joint p6,?_,p8,?_,p10,p11,cauchy_iff.2 (hfit.mono fun ω h => new_cauchy h.1)⟩
    · filter_upwards [hfit] with ω h
      exact ⟨new_cells h.1,(P1671.mesh_iff (recOf (readOf x ω,c ω)).1).2 h.1.mesh⟩
    · filter_upwards [hfit, p9] with ω h h'
      exact ⟨new_sweep h.1,new_end h.1,new_ring h.1,new_balance h'.2.2.2⟩
  have hpair : Measurable fun q : Reading => fun j => pairOf (homeo (K q j)) :=
    measurable_pi_iff.2 fun j => pairOf_homeo_measurable.comp ((measurable_pi_apply j).comp hK)
  refine ⟨Ω,inferInstance,inferInstance,withCharts x c,⟨⟨hprim,hx.past,hx.sources,hx.sphere,hx.height,hx.flat,hx.small,hx.large,
    hx.neutral,hx.explored,hx.marks,?_,hx.whole⟩,fun j => ?_,?_,?_⟩,fun g hg => ⟨hg.1,hg.2,hg.3,hg.4,hg.5,hg.6⟩⟩
  · filter_upwards [hfit, hx.spatial, hreads] with ω a1 a2 a3 using new_spatial a1 a2 a3
  · have h := pairOf_homeo_measurable.comp ((measurable_pi_apply j).comp hc)
    simp only [coordinate_new]
    exact ⟨h.fst,h.snd⟩
  · filter_upwards [hcr] with ω h j
    have h1 := fit_positive (readOf x ω,G (readOf x ω)) j
    change S09.PositivePlacement (P1671.sampleOf (x.primary.finite j ω,c ω j)) (place (x.primary.finite j ω,c ω j))
    rw [h]; exact h1
  · let Ψ : Reading → S12.PrimaryInput × (ℕ → PalmSample × P1599.MapPair) := fun q =>
      (q.1.1,fun j => (q.1.2 j,pairOf (homeo (K q j))))
    have hΨ : Measurable Ψ := measurable_fst.fst.prodMk (measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp measurable_fst.snd).prodMk ((measurable_pi_apply j).comp hpair))
    refine freeMarks_congr ?_ (Eventually.of_forall fun _ => rfl)
      (free_push (unit_maps hx).aemeasurable hE hx.marks hΨ)
    filter_upwards [hcr] with ω h
    refine Prod.ext rfl (funext fun j => Prod.ext rfl ?_)
    change pairOf (homeo (K (readOf x ω) j)) = pairOf (primaryCoordinate (withCharts x c).primary ω j)
    rw [coordinate_new, h]


end CriticalFK.P534
#print axioms CriticalFK.P534.unit_charts
