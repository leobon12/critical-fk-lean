import CriticalFK.P701Fields
import CriticalFK.P192Cutoffs
import CriticalFK.P705Null

/-! P701: `fieldsLaw` is equivalent to the law of the critical sphere (with an independent height for random size) and an
independent auxiliary field. First for the plain field (`plainFields`), then with the colours of the map (`P705Null`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

abbrev Equiv' {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : Prop := μ ≪ ν ∧ ν ≪ μ

/-- Height of the two kinds of surfaces. -/
def heightLaw : SurfaceKind → Measure ℝ
  | .free => gaussianReal 0 1
  | .unit _ => Measure.dirac 0

instance (κ : SurfaceKind) : IsProbabilityMeasure (heightLaw κ) := by
  cases κ <;> unfold heightLaw <;> infer_instance

/-! `sphereLoops`: `I01DefsMixedPair`. -/

def targetHeight {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : Target × ℝ :=
  (gaugeTarget .marks (x.sphere ω).1,x.height ω)

instance sphereLoops_prob : IsProbabilityMeasure sphereLoops := by unfold sphereLoops; infer_instance

theorem class_target (h : S02.CLE4SphereLaw) :
    Equiv' (markedClass.map fun s => gaugeTarget .marks s.1) sphereLoops := by
  have hg := P589.gaugeTarget_measurable .marks
  have e : markedClass.map (fun s => gaugeTarget .marks s.1) = (markedClass.map Prod.fst).map (gaugeTarget .marks) :=
    (Measure.map_map hg measurable_fst).symm
  have e2 : S09.sphereSamplingLaw.map (gaugeTarget .marks) = sphereLoops := by
    rw [normalized_eq]; exact P513.normalized_law h
  rw [e, ← e2]
  exact ⟨markedClass_ac.map hg, (ac_markedClass h).map hg⟩

theorem target_law (h : S02.CLE4SphereLaw) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) :
    Measurable (targetHeight x) ∧ Equiv' (x.primary.law.map (targetHeight x)) (sphereLoops.prod (heightLaw κ)) := by
  have hg := P589.gaugeTarget_measurable .marks
  have ht : Measurable fun s : S09.SphereMarked => gaugeTarget .marks s.1 := hg.comp measurable_fst
  obtain ⟨h1, h2⟩ := class_target h
  have hs : SFinite markedClass := by
    have := P192.marked_sfinite
    unfold markedClass; infer_instance
  cases κ with
  | free =>
    have hm : Measurable (targetHeight x) := (ht.comp hx.1.2.1).prodMk hx.1.2.2.1
    refine ⟨hm, ?_⟩
    have hm' : Measurable fun p : S09.SphereMarked × ℝ => (gaugeTarget .marks p.1.1,p.2) :=
      (ht.comp measurable_fst).prodMk measurable_snd
    have hj : Measurable fun ω => (x.sphere ω,x.height ω) := hx.1.2.1.prodMk hx.1.2.2.1
    have e : x.primary.law.map (targetHeight x) = (x.primary.law.map fun ω => (x.sphere ω,x.height ω)).map
        fun p => (gaugeTarget .marks p.1.1,p.2) := (Measure.map_map hm' hj).symm
    have e2 : pairContinuumClass.map (fun p => (gaugeTarget .marks p.1.1,p.2)) =
        (markedClass.map fun s => gaugeTarget .marks s.1).prod (gaussianReal 0 1) := by
      have := Measure.map_prod_map markedClass (gaussianReal 0 1) ht measurable_id
      rw [Measure.map_id] at this
      exact this.symm
    rw [e]
    refine ⟨(hx.1.2.2.2.1.map hm').trans ?_, Measure.AbsolutelyContinuous.trans ?_ (hx.1.2.2.2.2.1.map hm')⟩
    · rw [e2]; exact h1.prod Measure.AbsolutelyContinuous.rfl
    · rw [e2]; exact h2.prod Measure.AbsolutelyContinuous.rfl
  | unit n =>
    have hm : Measurable (targetHeight x) := (ht.comp hx.2.2.1).prodMk hx.2.2.2.1
    refine ⟨hm, ?_⟩
    have e : x.primary.law.map (targetHeight x) = ((x.primary.law.map x.sphere).map fun s => gaugeTarget .marks s.1).map
        fun s => (s,(0 : ℝ)) := by
      rw [Measure.map_map ht hx.2.2.1, Measure.map_map measurable_prodMk_right (ht.comp hx.2.2.1)]
      refine Measure.map_congr (hx.2.2.2.2.1.mono fun ω hω => ?_)
      simp [targetHeight, hω]
    have e2 : sphereLoops.prod (heightLaw (.unit n)) = sphereLoops.map fun s => (s,(0 : ℝ)) := by
      change sphereLoops.prod (Measure.dirac 0) = _
      exact Measure.prod_dirac _
    rw [e, e2]
    exact ⟨((hx.2.2.2.2.2.1.map ht).trans h1).map measurable_prodMk_right,
      (h2.trans (hx.2.2.2.2.2.2.1.map ht)).map measurable_prodMk_right⟩

/-- The real field with its height. -/
def realLaw (κ : SurfaceKind) : Measure PlaneField :=
  (unitRealLaw.prod (heightLaw κ)).map fun p => shift p.1 p.2

theorem companion_pair (hU : S10.U6_1b) (hf : I01.FieldCompanionExtension) :
    (sphereLoops ⊗ₘ fieldCompanionKernel).map (fun p => (p.1.1,p.2.1)) =
      (ST2.Pcrit : Measure ST2.State).prod S10.auxiliaryLaw := by
  obtain ⟨hP, hfst, -, hu, -⟩ := (hU false).1
  have hX : Measurable fun z : ST2.State × S10.WallSample => ((z.1,S10.unmarked z.2.2),z.2) :=
    (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
  have hY : Measurable fun p : Target × S10.WallSample => (p.1.1,p.2.1) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have h2 : sphereLoops ⊗ₘ fieldCompanionKernel = sphereFieldLaw.map fun z => ((z.1,S10.unmarked z.2.2),z.2) := hf.2
  rw [h2, Measure.map_map hY hX]
  have := Measure.map_prod_map (ST2.Pcrit : Measure ST2.State) (S10.preliminaryLaw false) measurable_id measurable_fst
  rw [Measure.map_id, hfst] at this
  exact this.symm

/-- The two fields before the colours of the map are given to J. -/
def plainFields {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Measure Fields :=
  (plainSurfaceLaw .marks x).map fun s => inputFields .marks (fieldInput x s)

theorem fieldsLaw_eq {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) [IsMarkovKernel fieldCompanionKernel] (hm : Measurable (targetHeight x)) :
    plainFields x = (x.primary.law.map (targetHeight x) ⊗ₘ fieldCompanionKernel.comap Prod.fst measurable_fst).map
      fun p => (shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) := by
  have hprob := (P589.surface_core κ x hx).1
  have hG : Measurable fun p : (Target × ℝ) × S10.WallSample => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields) :=
    (Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp
      (continuous_fst.measurable.comp measurable_fst.fst.fst)).prodMk measurable_fst.snd)).prodMk measurable_snd.fst
  let M : Kernel Ω S10.WallSample := fieldCompanionKernel.comap (fun ω => (targetHeight x ω).1) hm.fst
  have hl : plainSurfaceLaw .marks x = x.primary.law ⊗ₘ M := P589.bind_pair_eq_compProd _ M
  have hc : (x.primary.law ⊗ₘ M).map (Prod.map (targetHeight x) id) =
      x.primary.law.map (targetHeight x) ⊗ₘ fieldCompanionKernel.comap Prod.fst measurable_fst := by
    ext A hA
    rw [Measure.map_apply (hm.prodMap measurable_id) hA, Measure.compProd_apply (hm.prodMap measurable_id hA),
      Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hm]
    rfl
  rw [← hc, Measure.map_map hG (hm.prodMap measurable_id), ← hl, plainFields]
  rfl

/-- The reference law of the plain fields. -/
theorem reference_eq (hU : S10.U6_1b) (hf : I01.FieldCompanionExtension) (κ : SurfaceKind) :
    (sphereLoops.prod (heightLaw κ) ⊗ₘ fieldCompanionKernel.comap Prod.fst measurable_fst).map
      (fun p => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields)) = (realLaw κ).prod S10.auxiliaryLaw := by
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hG : Measurable fun p : (Target × ℝ) × S10.WallSample => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields) :=
    (Lib.N25_2.measurable_shiftMap.comp ((hq.comp measurable_fst.fst.fst).prodMk measurable_fst.snd)).prodMk
      measurable_snd.fst
  have hS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  let R : (Target × S10.WallSample) × ℝ → (Target × ℝ) × S10.WallSample := fun p => ((p.1.1,p.2),p.1.2)
  have hR : Measurable R := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have e1 : sphereLoops.prod (heightLaw κ) ⊗ₘ fieldCompanionKernel.comap Prod.fst measurable_fst =
      ((sphereLoops ⊗ₘ fieldCompanionKernel).prod (heightLaw κ)).map R := by
    ext A hA
    rw [Measure.map_apply hR hA, Measure.compProd_apply hA, Measure.prod_apply_symm (hR hA),
      lintegral_prod_symm _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [Measure.compProd_apply (measurable_prodMk_right (hR hA))]
    rfl
  let J : (ST2.State × S10.AuxiliaryField) × ℝ → Fields := fun p => (shift (ST2.localField 2 p.1.1.1) p.2,p.1.2)
  have hJ : Measurable J := (hS.comp ((hq.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd
  have hY : Measurable fun p : Target × S10.WallSample => (p.1.1,p.2.1) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have e2 : (((sphereLoops ⊗ₘ fieldCompanionKernel).prod (heightLaw κ)).map (Prod.map (fun p => (p.1.1,p.2.1)) id)) =
      ((ST2.Pcrit : Measure ST2.State).prod S10.auxiliaryLaw).prod (heightLaw κ) := by
    rw [← Measure.map_prod_map _ _ hY measurable_id, Measure.map_id, companion_pair hU hf]
  have e3 : ((ST2.Pcrit : Measure ST2.State).prod S10.auxiliaryLaw).prod (heightLaw κ) =
      (((ST2.Pcrit : Measure ST2.State).prod (heightLaw κ)).prod S10.auxiliaryLaw).map
        (fun p => ((p.1.1,p.2),p.1.2)) := by
    have hT : Measurable fun p : (ST2.State × ℝ) × S10.AuxiliaryField => ((p.1.1,p.2),p.1.2) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    ext A hA
    rw [Measure.map_apply hT hA, Measure.prod_apply_symm hA, Measure.prod_apply_symm (hT hA)]
    have m1 : Measurable fun q : (S10.AuxiliaryField × ℝ) × ST2.State => ((q.2,q.1.1),q.1.2) :=
      (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
    have m2 : Measurable fun q : S10.AuxiliaryField × ℝ =>
        (ST2.Pcrit : Measure ST2.State) {s | ((s,q.1),q.2) ∈ A} := measurable_measure_prodMk_left (m1 hA)
    calc _ = ∫⁻ r, ∫⁻ J, (ST2.Pcrit : Measure ST2.State) {s | ((s,J),r) ∈ A} ∂S10.auxiliaryLaw ∂heightLaw κ :=
          lintegral_congr fun r => Measure.prod_apply_symm (measurable_prodMk_right hA)
      _ = ∫⁻ J, ∫⁻ r, (ST2.Pcrit : Measure ST2.State) {s | ((s,J),r) ∈ A} ∂heightLaw κ ∂S10.auxiliaryLaw :=
          lintegral_lintegral_swap (m2.comp measurable_swap).aemeasurable
      _ = _ := lintegral_congr fun J =>
          (Measure.prod_apply_symm ((measurable_prodMk_right : Measurable fun p : ST2.State × ℝ => (p,J)) (hT hA))).symm
  have hT : Measurable fun p : (ST2.State × ℝ) × S10.AuxiliaryField => ((p.1.1,p.2),p.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have e4 : (realLaw κ).prod S10.auxiliaryLaw =
      (((ST2.Pcrit : Measure ST2.State).prod (heightLaw κ)).prod S10.auxiliaryLaw).map
        (fun p => ((shift (ST2.localField 2 p.1.1.1) p.1.2,p.2) : Fields)) := by
    have hu : IsProbabilityMeasure unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
    have a1 : unitRealLaw.prod (heightLaw κ) = ((ST2.Pcrit : Measure ST2.State).prod (heightLaw κ)).map
        (Prod.map (fun s => ST2.localField 2 s.1) id) := by
      rw [← Measure.map_prod_map _ _ hq measurable_id, Measure.map_id]; rfl
    have a2 : realLaw κ = ((ST2.Pcrit : Measure ST2.State).prod (heightLaw κ)).map
        fun p => shift (ST2.localField 2 p.1.1) p.2 := by
      rw [realLaw, a1, Measure.map_map hS (hq.prodMap measurable_id)]; rfl
    have a3 := Measure.map_prod_map ((ST2.Pcrit : Measure ST2.State).prod (heightLaw κ)) S10.auxiliaryLaw
      (hS.comp ((hq.comp measurable_fst).prodMk measurable_snd)) measurable_id
    rw [Measure.map_id] at a3
    rw [a2]; exact a3
  rw [e1, Measure.map_map hG hR, e4]
  have b1 : ((sphereLoops ⊗ₘ fieldCompanionKernel).prod (heightLaw κ)).map
      ((fun p => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields)) ∘ R) =
      (((sphereLoops ⊗ₘ fieldCompanionKernel).prod (heightLaw κ)).map (Prod.map (fun p => (p.1.1,p.2.1)) id)).map J := by
    rw [Measure.map_map hJ (hY.prodMap measurable_id)]; rfl
  rw [b1, e2, e3, Measure.map_map hJ hT]; rfl

theorem plainFields_class (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) {κ : SurfaceKind}
    {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    Equiv' (plainFields x) ((realLaw κ).prod S10.auxiliaryLaw) := by
  have hf := P513.FieldCompanionExtension_of h hU
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  obtain ⟨hm, h1, h2⟩ := target_law h hx
  have hprob := (P589.surface_core κ x hx).1
  have : IsProbabilityMeasure (x.primary.law.map (targetHeight x)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hprob
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hG : Measurable fun p : (Target × ℝ) × S10.WallSample => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields) :=
    (Lib.N25_2.measurable_shiftMap.comp ((hq.comp measurable_fst.fst.fst).prodMk measurable_fst.snd)).prodMk
      measurable_snd.fst
  rw [fieldsLaw_eq hx hm, ← reference_eq hU hf]
  exact ⟨(h1.compProd_left _).map hG, (h2.compProd_left _).map hG⟩

/-- The reference law, read from the sphere with its marks. -/
theorem reference_sample (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (κ : SurfaceKind) :
    (S09.sphereSamplingLaw.prod (heightLaw κ) ⊗ₘ P705.sampleKernel).map P705.plainRead =
      (realLaw κ).prod S10.auxiliaryLaw := by
  have hf := P513.FieldCompanionExtension_of h hU
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have := P193.sphereSamplingLaw_probability
  have hg := P589.gaugeTarget_measurable .marks
  have hG : Measurable fun p : (Target × ℝ) × S10.WallSample => ((shift (ST2.localField 2 p.1.1.1.1) p.1.2,p.2.1) : Fields) :=
    (Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp
      (continuous_fst.measurable.comp measurable_fst.fst.fst)).prodMk measurable_fst.snd)).prodMk measurable_snd.fst
  let t : S09.SphereSample × ℝ → Target × ℝ := Prod.map (gaugeTarget .marks) id
  have ht : Measurable t := hg.prodMap measurable_id
  have e : (S09.sphereSamplingLaw.prod (heightLaw κ)).map t = sphereLoops.prod (heightLaw κ) := by
    have := Measure.map_prod_map S09.sphereSamplingLaw (heightLaw κ) hg measurable_id
    rw [Measure.map_id, normalized_eq, P513.normalized_law h, ← normalized_eq] at this
    exact this.symm
  have e2 := P705.push_compProd (μ := S09.sphereSamplingLaw.prod (heightLaw κ))
    (κ := fieldCompanionKernel.comap (Prod.fst : Target × ℝ → Target) measurable_fst) ht
  rw [e] at e2
  rw [← reference_eq hU hf, ← e2, Measure.map_map hG (ht.prodMap measurable_id)]
  rfl

/-- All admissible central loops occur on a surface, with every height. -/
theorem ends_charged {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    Measurable (fun ω => (x.sphere ω,x.height ω)) ∧ (S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).prod (heightLaw κ) ≪
      x.primary.law.map fun ω => (x.sphere ω,x.height ω) := by
  have := P192.marked_sfinite
  have hs : S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z} ≪ markedClass :=
    (Measure.restrict_mono_set _ fun z hz => hz.1).absolutelyContinuous
  cases κ with
  | free => exact ⟨hx.1.2.1.prodMk hx.1.2.2.1, (hs.prod Measure.AbsolutelyContinuous.rfl).trans hx.1.2.2.2.2.1⟩
  | unit n =>
    refine ⟨hx.2.2.1.prodMk hx.2.2.2.1, ?_⟩
    have e : x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) = (x.primary.law.map x.sphere).map fun s => (s,(0 : ℝ)) := by
      rw [Measure.map_map measurable_prodMk_right hx.2.2.1]
      exact Measure.map_congr (hx.2.2.2.2.1.mono fun ω hω => by simp [hω])
    rw [e]
    change (S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).prod (Measure.dirac 0) ≪ _
    rw [Measure.prod_dirac]
    exact (hs.trans hx.2.2.2.2.2.2.1).map measurable_prodMk_right

theorem fieldsLaw_ac (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hi : I01.FieldInputMeasurable)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    fieldsLaw x ≪ (realLaw κ).prod S10.auxiliaryLaw := by
  have hf := P513.FieldCompanionExtension_of h hU
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hprob := (P589.surface_core κ x hx).1
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have e : fieldsLaw x = (surfaceLaw .marks x).map fun s => inputFields .marks (fieldInput x s) :=
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX
  obtain ⟨hj, hc⟩ := ends_charged hx
  have hsm : Measurable x.sphere := hj.fst
  have hhm : Measurable x.height := hj.snd
  · have hr : SFinite (realLaw κ) := by unfold realLaw unitRealLaw; infer_instance
    have hh : Measurable fun ω => shift (ST2.localField 2 (gaugeTarget .marks (x.sphere ω).1).1.1) (x.height ω) :=
      Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp (continuous_fst.measurable.comp
        ((P589.gaugeTarget_measurable .marks).comp hsm.fst).fst)).prodMk hhm)
    have hm : Measurable fun s : Ω × S10.WallSample => paintSample (gaugeMap .marks (x.sphere s.1).1) (x.sphere s.1) s.2 :=
      (P589.Colours.paintSample_measurable .marks).comp (f := fun s : Ω × S10.WallSample => (x.sphere s.1,s.2))
        ((hsm.comp measurable_fst).prodMk measurable_snd)
    have hm' : Measurable fun s : Ω × S10.WallSample => (s.1,paintSample (gaugeMap .marks (x.sphere s.1).1) (x.sphere s.1) s.2) :=
      measurable_fst.prodMk hm
    have hR : Measurable fun s : Ω × S10.WallSample => inputFields .marks (fieldInput x s) :=
      (hh.comp measurable_fst).prodMk measurable_snd.fst
    have e1 : fieldsLaw x = (plainSurfaceLaw .marks x).map fun s =>
        (shift (ST2.localField 2 (gaugeTarget .marks (x.sphere s.1).1).1.1) (x.height s.1),
          (paintSample (gaugeMap .marks (x.sphere s.1).1) (x.sphere s.1) s.2).1) := by
      rw [e]
      exact Measure.map_map hR hm'
    rw [e1]
    exact P705.painted_ac (μ := plainSurfaceLaw .marks x)
      (f := fun s => paintSample (gaugeMap .marks (x.sphere s.1).1) (x.sphere s.1) s.2)
      (h := fun ω => shift (ST2.localField 2 (gaugeTarget .marks (x.sphere ω).1).1.1) (x.height ω)) (m := realLaw κ)
      (fun s => P705.paintSample_cases _ _ _) hR.aemeasurable
      ((hh.comp measurable_fst).prodMk hm.fst).aemeasurable (plainFields_class h hU hx).1

theorem fieldsLaw_ca (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hi : I01.FieldInputMeasurable) (hB : P705.BothColours)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    (realLaw κ).prod S10.auxiliaryLaw ≪ fieldsLaw x := by
  have hf := P513.FieldCompanionExtension_of h hU
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hprob := (P589.surface_core κ x hx).1
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have e : fieldsLaw x = (surfaceLaw .marks x).map fun s => inputFields .marks (fieldInput x s) :=
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX
  obtain ⟨hj, hc⟩ := ends_charged hx
  have hsm : Measurable x.sphere := hj.fst
  · have h1 := P705.plain_ac_painted hB hc
    rw [reference_sample h hU] at h1
    refine h1.trans (Eq.absolutelyContinuous ?_)
    rw [e, P705.surfaceLaw_painted .marks x hsm, P705.paintedFields,
      ← P705.push_compProd (κ := (P705.paintedKernel .marks).comap Prod.fst measurable_fst) hj,
      Measure.map_map P705.paintedRead_measurable (hj.prodMap measurable_id)]
    rfl

theorem fieldsLaw_class (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hi : I01.FieldInputMeasurable) (hB : P705.BothColours)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    Equiv' (fieldsLaw x) ((realLaw κ).prod S10.auxiliaryLaw) := ⟨fieldsLaw_ac h hU hi hx, fieldsLaw_ca h hU hi hB hx⟩

theorem realLaw_free : realLaw .free = freeRealLaw := rfl

theorem realLaw_unit (n : ℕ → ℕ) : realLaw (.unit n) = unitRealLaw := by
  have hS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hu : IsProbabilityMeasure unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  change (unitRealLaw.prod (Measure.dirac 0)).map _ = _
  rw [Measure.prod_dirac, Measure.map_map hS measurable_prodMk_right]
  have : (fun p : PlaneField × ℝ => shift p.1 p.2) ∘ (fun h => (h,(0 : ℝ))) = id := by
    funext h; simp [shift, Lib.N25_2.regular_zero]
  rw [this, Measure.map_id]

end CriticalFK.P701
