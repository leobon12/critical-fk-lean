import CriticalFK.P705Transfer
import CriticalFK.P705Units
import CriticalFK.P705Target
import CriticalFK.P513Ordinary
import CriticalFK.P519Fields
import CriticalFK.P589Profiles
import CriticalFK.P704Core
import CriticalFK.I01StatementsActualFamilies

/-! P705: the fields of an ordinary extraction and of its companion surface are drawn by one kernel from one target,
so the density which reads the target passes to targets, profiles and fields together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

section Abstract
variable {A B T W J : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace W]
  [MeasurableSpace J]

theorem withDensity_map_eq {μ : Measure A} {f : A → B} (hf : AEMeasurable f μ) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  have hf' : AEMeasurable f (μ.withDensity (g ∘ f)) := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [withDensity_apply _ hs, Measure.map_apply_of_aemeasurable hf' hs, ← lintegral_indicator hs,
    lintegral_map' (hg.indicator hs).aemeasurable hf]
  have hn : NullMeasurableSet (f ⁻¹' s) μ := hf.nullMeasurableSet_preimage hs
  rw [withDensity_apply₀ _ hn, ← lintegral_indicator₀ hn]
  rfl

theorem withDensity_compProd_eq {ν : Measure T} [SFinite ν] {κ : Kernel T J} [IsSFiniteKernel κ] {w : T → ℝ≥0∞}
    (hw : Measurable w) [SFinite (ν.withDensity w)] :
    ν.withDensity w ⊗ₘ κ = (ν ⊗ₘ κ).withDensity fun q => w q.1 := by
  ext s hs
  have h0 : Measurable (s.indicator fun q : T × J => w q.1) := (hw.comp measurable_fst).indicator hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.lintegral_compProd h0, Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun x => ?_
  have h2 : (fun y => s.indicator (fun q : T × J => w q.1) (x,y)) = (Prod.mk x ⁻¹' s).indicator fun _ => w x := by
    funext y
    by_cases h : (x,y) ∈ s <;> simp [indicator, h]
  rw [h2, lintegral_indicator_const (measurable_prodMk_left hs)]
  rfl

theorem joint_density {P : Measure A} [SFinite P] {R : Measure B} [SFinite R] {κ : Kernel T J} [IsSFiniteKernel κ]
    {t : W → T} (ht : Measurable t) {a : A → W} (ha : Measurable a) {b : B → W} (hb : Measurable b)
    {w : W → ℝ≥0∞} (hw : Measurable w) (h : R.map b = (P.map a).withDensity w) :
    (R ⊗ₘ κ.comap (t ∘ b) (ht.comp hb)).map (Prod.map b id) =
      ((P ⊗ₘ κ.comap (t ∘ a) (ht.comp ha)).map (Prod.map a id)).withDensity fun q => w q.1 := by
  have h1 : (R ⊗ₘ κ.comap (t ∘ b) (ht.comp hb)).map (Prod.map b id) = R.map b ⊗ₘ κ.comap t ht :=
    push_compProd (κ := κ.comap t ht) hb
  have h2 : (P ⊗ₘ κ.comap (t ∘ a) (ht.comp ha)).map (Prod.map a id) = P.map a ⊗ₘ κ.comap t ht :=
    push_compProd (κ := κ.comap t ht) ha
  have : SFinite ((P.map a).withDensity w) := h ▸ inferInstance
  rw [h1, h2, h, withDensity_compProd_eq hw]

end Abstract

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem surfacePassage_measurable {y : RawSurfaceData Ω} {T : CostUnits} (hy : HasSurfaceLimits y T) :
    Measurable (surfacePassage .marks y T) := by
  have h (q : ℕ) : Measurable fun ω => surfaceProfiles .marks y T ω 0 q :=
    (measurable_pi_apply q).comp ((measurable_pi_apply 0).comp (hy .marks).2.1)
  exact (Measurable.of_eval fun q => (h q).fst.fst).prodMk (Measurable.of_eval fun q => (h q).fst.snd)

/-- The fields, read from target and companion. -/
def targetFields (q : MarkedTarget × S10.WallSample) : PlaneField × S10.AuxiliaryField :=
  (shift (ST2.localField 2 q.1.1.1.1) q.1.2.2,q.2.1)

theorem targetFields_measurable : Measurable targetFields := by
  have h1 : Measurable fun q : MarkedTarget × S10.WallSample => q.1.1.1.1 :=
    continuous_fst.measurable.comp measurable_fst.fst.fst
  exact (Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp h1).prodMk
    measurable_fst.snd.snd)).prodMk measurable_snd.fst

/-- Kernels given the fields: those of the ordinary map are those of the companion surface. -/
theorem transfer_offset (hK : FieldCompanionExtension) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {y : RawSurfaceData Ω'} (hy : IsSurface .free y) {T : CostUnits} (hT : HasSurfaceLimits y T)
    [IsFiniteMeasure (ordinaryFieldLaw x)] [IsFiniteMeasure (surfaceLaw .marks y)] {ξ : ℝ} {i : ℤ}
    {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hid : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),
        surfacePassage .marks y T ω))).withDensity fun v => w v.1)
    {G : PassageProfiles → PassageProfiles} (hG : Measurable G)
    (hk : ∀ᵐ s ∂surfaceLaw .marks y,
      condDistrib (fun s : Ω' × S10.WallSample => G (surfacePassage .marks y T s.1)) (fieldInput y)
          (surfaceLaw .marks y) (fieldInput y s) =
        condDistrib (fun s : Ω' × S10.WallSample => G (surfacePassage .marks y T s.1))
          (inputFields .marks ∘ fieldInput y) (surfaceLaw .marks y) (inputFields .marks (fieldInput y s))) :
    condDistrib (fun ω : OrdinaryFieldSample Ω => G (ordinaryProfiles x ξ i ω.1)) (ordinaryFields x)
        (ordinaryFieldLaw x) =ᵐ[(ordinaryFieldLaw x).map (ordinaryFields x)]
      condDistrib (fun s : Ω' × S10.WallSample => G (surfacePassage .marks y T s.1))
        (inputFields .marks ∘ fieldInput y) (surfaceLaw .marks y) ∧
    (ordinaryFieldLaw x).map (ordinaryFields x) ≪
      (surfaceLaw .marks y).map (inputFields .marks ∘ fieldInput y) := by
  have : IsMarkovKernel fieldCompanionKernel := hK.1
  have : IsProbabilityMeasure x.law := hx.2.1
  obtain ⟨hy1, -, hy2, -⟩ := P589.surface_core .free y hy
  have hy3 : Measurable y.height := hy.1.2.2.1
  obtain ⟨-, -, hv, -⟩ := P589.FieldInputMeasurable_of hK .free Ω' y hy .marks (by simp)
  have hpx := P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i
  have hpy := surfacePassage_measurable hT
  let a : Ω' → MarkedTarget × PassageProfiles :=
    fun ω => (markedTarget (y.sphere ω) (y.height ω),surfacePassage .marks y T ω)
  let b : Ω → MarkedTarget × PassageProfiles :=
    fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)
  have ha : Measurable a := (markedTarget_measurable.comp (hy2.prodMk hy3)).prodMk hpy
  have hb : Measurable b := (markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)).prodMk hpx
  have hj := joint_density (κ := targetKernel) (t := fun v : MarkedTarget × PassageProfiles => v.1)
    measurable_fst ha hb (w := fun v => w v.1) (hw.comp measurable_fst) hid
  have hS := surface_target_law hy
  have hM := ordinary_target_law hx
  have hj' : (ordinaryFieldLaw x).map (Prod.map b id) =
      ((surfaceLaw .marks y).map (Prod.map a id)).withDensity fun q => w q.1.1 := by
    rw [hS, hM]
    exact hj
  have hsph : Measurable fun v : FieldInput => markedTarget v.1.2.1.1 v.1.2.1.2 :=
    markedTarget_measurable.comp measurable_fst.snd.fst
  have hfF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have hZ : Measurable fun s : Ω' × S10.WallSample => G (surfacePassage .marks y T s.1) :=
    hG.comp (hpy.comp measurable_fst)
  let φ : (MarkedTarget × PassageProfiles) × S10.WallSample → (PlaneField × S10.AuxiliaryField) × PassageProfiles :=
    fun q => (targetFields (q.1.1,q.2),G q.1.2)
  have hφ : Measurable φ :=
    (targetFields_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (hG.comp measurable_fst.snd)
  have hai : Measurable (Prod.map a id : Ω' × S10.WallSample → _) := ha.prodMap measurable_id
  have hbi : Measurable (Prod.map b id : Ω × S10.WallSample → _) := hb.prodMap measurable_id
  have hac : (ordinaryFieldLaw x).map (ordinaryFields x) ≪
      (surfaceLaw .marks y).map (inputFields .marks ∘ fieldInput y) := by
    have hm : Measurable fun q : (MarkedTarget × PassageProfiles) × S10.WallSample => targetFields (q.1.1,q.2) :=
      targetFields_measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 : (ordinaryFieldLaw x).map (Prod.map b id) ≪ (surfaceLaw .marks y).map (Prod.map a id) :=
      hj' ▸ withDensity_absolutelyContinuous _ _
    have h3 := h2.map hm
    rwa [Measure.map_map hm hbi, Measure.map_map hm hai] at h3
  refine ⟨?_, hac⟩
  refine condDistrib_transfer hv hZ.aemeasurable hfF (P519.fields_measurable x hx).aemeasurable
    (hG.comp (hpx.comp measurable_fst)).aemeasurable (hw.comp hsph) hk ?_
  have hvZ := hv.prodMk hZ.aemeasurable
  have hwv : Measurable fun q : FieldInput × PassageProfiles => (w ∘ fun v : FieldInput =>
      markedTarget v.1.2.1.1 v.1.2.1.2) q.1 := (hw.comp hsph).comp measurable_fst
  calc (ordinaryFieldLaw x).map (fun ω => (ordinaryFields x ω,G (ordinaryProfiles x ξ i ω.1)))
      = ((ordinaryFieldLaw x).map (Prod.map b id)).map φ := by rw [Measure.map_map hφ hbi]; rfl
    _ = ((surfaceLaw .marks y).withDensity fun s => w (a s.1).1).map (φ ∘ Prod.map a id) := by
        have hw' : Measurable fun q : (MarkedTarget × PassageProfiles) × S10.WallSample => w q.1.1 :=
          hw.comp measurable_fst.fst
        rw [hj', withDensity_map_eq hai.aemeasurable hw', Measure.map_map hφ hai]
        rfl
    _ = _ := by
        rw [withDensity_map_eq hvZ hwv, AEMeasurable.map_map_of_aemeasurable (hfF.prodMap measurable_id).aemeasurable
          (hvZ.mono_ac (withDensity_absolutelyContinuous _ _))]
        rfl

end CriticalFK.P705
