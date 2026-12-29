import CriticalFK.P1703

/-! P2062: `P1703.Gap6_of` with the new extraction named: only the placements are new. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2062
open I01 P557 P1637 P1641 P1703

/-- **Measurable positive placements** for the same maps, limit and sphere (the proof of `P1703.Gap6_of`). -/
theorem charts_with (h9 : CriticalFK.S08.P5_9) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : RawSurfaceData Ω} (hx : Bare x) :
    ∃ c, Charted (withCharts x c) := by
  obtain ⟨⟨L,hL,hL1,-⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  have hpr := bare_prob hx
  have hreads : ∀ᵐ ω ∂x.primary.law, Reads L x ω := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := S09.sphereMarkedLaw.restrict {z | z.2.2 = false})
      (ν := gaussianReal 0 1)).ae (ae_restrict_of_ae (P192.marked_of_sample hL1))
    exact ae_of_ae_map (hx.sphere.prodMk hx.height).aemeasurable (hx.small.ae_le h1)
  have hE := embedded_ae hx
  have hr : AEMeasurable (readOf x) x.primary.law :=
    (maps_measurable hx).aemeasurable.prodMk (erase_measurable.comp_aemeasurable hE)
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
  have hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j := hx.primary.1.eventually_ge_atTop 1
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := hx.primary
  have hfit : ∀ᵐ ω ∂x.primary.law, Fit x.primary.scale L (recOf (readOf x ω,c ω)) := by
    filter_upwards [ae_of_ae_map hr.measurable_mk.aemeasurable hsel, hr.ae_eq_mk, hcr, p7, p9, cauchy_iff.1 p12, hx.spatial, hreads]
      with ω a1 a2 a3 a4 a5 a6 a7 a8
    rw [← a2] at a1
    rw [a3]
    exact fit_fix (z := (readOf x ω,G (readOf x ω))) (a1 ⟨_,fit_old hP a4.1 a5.1 a5.2.1 a5.2.2.1 a6 a7 a8⟩)
  have hprim : IsPrimaryExtraction (withCharts x c).primary := by
    refine ⟨p1,p2,p3,p4,p5,new_joint p6,?_,p8,?_,p10,p11,cauchy_iff.2 (hfit.mono fun ω h => new_cauchy h.1)⟩
    · filter_upwards [hfit] with ω h
      exact ⟨new_cells h.1,(P1671.mesh_iff (recOf (readOf x ω,c ω)).1).2 h.1.mesh⟩
    · filter_upwards [hfit, p9] with ω h h'
      exact ⟨new_sweep h.1,new_end h.1,new_ring h.1,new_balance h'.2.2.2⟩
  have hpair : Measurable fun q : Reading => fun j => pairOf (homeo (K q j)) :=
    measurable_pi_iff.2 fun j => pairOf_homeo_measurable.comp ((measurable_pi_apply j).comp hK)
  refine ⟨c,⟨⟨hprim,hx.past,hx.sources,hx.sphere,hx.height,hx.small,hx.large,
    hx.neutral,hx.explored,hx.marks,?_⟩,fun j => ?_,?_,?_⟩⟩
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
      (free_push (maps_measurable hx).aemeasurable hE hx.marks hΨ)
    filter_upwards [hcr] with ω h
    refine Prod.ext rfl (funext fun j => Prod.ext rfl ?_)
    change pairOf (homeo (K (readOf x ω) j)) = pairOf (primaryCoordinate (withCharts x c).primary ω j)
    rw [coordinate_new, h]

end CriticalFK.P2062
#print axioms CriticalFK.P2062.charts_with
