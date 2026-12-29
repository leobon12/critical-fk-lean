import CriticalFK.P589FieldsCore
import CriticalFK.P38NearIdentity

/-! Borel inversion and the jointly continuous action on loop collections. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P589
open I01

abbrev HomeoCode := {f : C(ST1.Sphere, ST1.Sphere) //
  ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (⟨h, h.continuous⟩ : C(_, _)) = f}

def HomeoCode.homeo (f : HomeoCode) : ST1.Sphere ≃ₜ ST1.Sphere := f.property.choose

theorem HomeoCode.homeo_eq (f : HomeoCode) :
    (⟨f.homeo, f.homeo.continuous⟩ : C(_, _)) = f.val := f.property.choose_spec

theorem HomeoCode.homeo_apply (f : HomeoCode) (z : ST1.Sphere) :
    f.homeo z = f.val z := congrArg (fun h : C(_, _) => h z) f.homeo_eq

def homeoCode (h : ST1.Sphere ≃ₜ ST1.Sphere) : HomeoCode :=
  ⟨⟨h, h.continuous⟩, h, rfl⟩

@[simp] theorem homeoCode_homeo (h : ST1.Sphere ≃ₜ ST1.Sphere) :
    (homeoCode h).homeo = h := by
  ext z
  exact (homeoCode h).homeo_apply z

theorem inverse_eval_continuous (z : ST1.Sphere) :
    Continuous (fun f : HomeoCode => f.homeo.symm z) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.homeo.symm.continuous) ε hε
  refine ⟨δ, hδ, fun g hg => ?_⟩
  have he : dist (f.homeo (g.homeo.symm z)) z < δ := by
    calc
      dist (f.homeo (g.homeo.symm z)) z =
          dist (f.val (g.homeo.symm z)) (g.val (g.homeo.symm z)) := by
        rw [← f.homeo_apply, ← g.homeo_apply, g.homeo.apply_symm_apply]
      _ ≤ dist f.val g.val := ContinuousMap.dist_apply_le_dist _
      _ < δ := by
        change dist g.val f.val < δ at hg
        simpa only [dist_comm] using hg
  simpa only [f.homeo.symm_apply_apply] using hd he

theorem measurable_inverse {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ST1.Sphere ≃ₜ ST1.Sphere)
    (hf : Measurable (fun ω => (⟨f ω, (f ω).continuous⟩ : C(_, _)))) :
    Measurable (fun ω => (⟨(f ω).symm, (f ω).symm.continuous⟩ : C(_, _))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have hc : Measurable (fun ω => homeoCode (f ω)) := hf.subtype_mk
  simpa only [Function.comp_def, homeoCode_homeo, ContinuousMap.coe_mk] using
    (inverse_eval_continuous z).measurable.comp hc

theorem mapCollection_change_le (f g : HomeoCode) (Γ : ST3.LoopCollection) :
    dist (ST3.mapCollection f.homeo Γ) (ST3.mapCollection g.homeo Γ) ≤
      dist f.val g.val := by
  have hh : f.homeo.trans (f.homeo.symm.trans g.homeo) = g.homeo := by
    ext z
    simp
  have he := P38.mapCollection_trans f.homeo (f.homeo.symm.trans g.homeo) Γ
  rw [hh] at he
  rw [he]
  apply P38.mapCollection_dist_le _ dist_nonneg
  intro z
  change dist z (g.homeo (f.homeo.symm z)) ≤ _
  simpa only [← HomeoCode.homeo_apply, Homeomorph.apply_symm_apply] using
    (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) (f.homeo.symm z))

theorem mapCollection_joint_continuous :
    Continuous (fun x : HomeoCode × ST3.LoopCollection =>
      ST3.mapCollection x.1.homeo x.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f, Γ⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    (ST3.mapCollection_continuous f.homeo).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨g, Δ⟩ hg
  have hg' : dist g.val f.val < ε / 2 :=
    (le_max_left _ _).trans_lt (hg.trans_le (min_le_right _ _))
  have hΔ : dist Δ Γ < δ :=
    (le_max_right _ _).trans_lt (hg.trans_le (min_le_left _ _))
  calc
    dist (ST3.mapCollection g.homeo Δ) (ST3.mapCollection f.homeo Γ) ≤
        dist (ST3.mapCollection g.homeo Δ) (ST3.mapCollection f.homeo Δ) +
        dist (ST3.mapCollection f.homeo Δ) (ST3.mapCollection f.homeo Γ) := dist_triangle _ _ _
    _ ≤ dist g.val f.val +
        dist (ST3.mapCollection f.homeo Δ) (ST3.mapCollection f.homeo Γ) :=
      add_le_add (mapCollection_change_le g f Δ) le_rfl
    _ < ε := by linarith [hd hΔ]

theorem gaugeTarget_measurable (g : ReadChart) : Measurable (gaugeTarget g) := by
  unfold I01.gaugeTarget
  letI := ST3.collection_secondCountable
  by_cases hg : g = .marks
  · have hn : Measurable (fun s : S09.SphereSample =>
        (homeoCode (S16.prescribedNormalization s.2))) := by
      apply Measurable.subtype_mk
      apply ContinuousMap.measurable_iff_eval.mpr
      intro z
      exact P49.measurable_normalizingMap_inverse.comp
        (measurable_snd.prodMk measurable_const)
    have hl := mapCollection_joint_continuous.measurable.comp
      (hn.prodMk measurable_fst.snd)
    have hs : Measurable (fun s : S09.SphereSample => ST2.resampledState s.1.1 s.2) :=
      P46.measurable_resampledState.comp
      (measurable_fst.fst.prodMk measurable_snd)
    simpa [hg, Function.comp_def] using hs.prodMk hl
  · simpa [hg] using
      (measurable_fst : Measurable (fun s : S09.SphereSample => s.1))

theorem spatialMap_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) (hx : IsEarlySpatialExtraction x T)
    (g : ReadChart) (j : ℕ) : Measurable (fun ω => spatialMap g x ω j) := by
  have hf := measurable_inverse (fun ω => x.coordinate ω j) (hx.2.2.2.2.2 j)
  by_cases hg : g = .finite
  · simpa only [spatialMap, stageMap, if_pos hg] using
      (measurable_const : Measurable (fun _ : Ω => ContinuousMap.id ST1.Sphere))
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro z
    have hz := (ContinuousMap.measurable_iff_eval.mp hf) z
    by_cases hm : g = .marks
    · simpa [spatialMap, stageMap, gaugeMap, hg, hm, S16.prescribedNormalization,
        Function.comp_def] using P49.measurable_normalizingMap_inverse.comp
          (hx.1.2.2.2.1.snd.prodMk hz)
    · simpa [spatialMap, stageMap, hg, gaugeMap, hm] using hz

end CriticalFK.P589
