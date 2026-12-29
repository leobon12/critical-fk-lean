import CriticalFK.P1915New
import CriticalFK.P1915Read
import CriticalFK.P1915Area
import CriticalFK.P1874Plan
import CriticalFK.P705Conversion

/-! P1915: the kernel of the ordinary profiles given the two fields, on the input and the auxiliary field of a companion surface. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P705 P1874 P567

local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

theorem push_input {Ω V T J J' : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace T] [MeasurableSpace J] [MeasurableSpace J']
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → V} (hf : AEMeasurable f P) {g : V → T} (hg : Measurable g)
    {κ : Kernel T J} [IsMarkovKernel κ] (h : Measurable fun ω => g (f ω)) {φ : J → J'} (hφ : Measurable φ) :
    (P ⊗ₘ κ.comap (fun ω => g (f ω)) h).map (fun s => (f s.1,φ s.2)) = P.map f ⊗ₘ (κ.map φ).comap g hg := by
  have := Kernel.IsMarkovKernel.map κ hφ
  have hq : Measure.QuasiMeasurePreserving Prod.fst (P ⊗ₘ κ.comap (fun ω => g (f ω)) h) P :=
    ⟨measurable_fst, by rw [show (P ⊗ₘ κ.comap (fun ω => g (f ω)) h).map Prod.fst = P from Measure.fst_compProd _ _]⟩
  have m : AEMeasurable (fun s : Ω × J => (f s.1,φ s.2)) (P ⊗ₘ κ.comap (fun ω => g (f ω)) h) :=
    (hf.comp_quasiMeasurePreserving hq).prodMk (hφ.comp measurable_snd).aemeasurable
  have m' : Measurable fun s : Ω × J => (hf.mk f s.1,φ s.2) := (hf.measurable_mk.comp measurable_fst).prodMk (hφ.comp measurable_snd)
  have hae : (fun s : Ω × J => (f s.1,φ s.2)) =ᵐ[P ⊗ₘ κ.comap (fun ω => g (f ω)) h] fun s => (hf.mk f s.1,φ s.2) := by
    filter_upwards [hq.ae hf.ae_eq_mk] with s hs
    exact Prod.ext hs rfl
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF1 : Measurable fun v => ∫⁻ w, F (v,w) ∂(κ.map φ).comap g hg v := hF.lintegral_kernel_prod_right'
  rw [lintegral_map' hF.aemeasurable m, Measure.lintegral_compProd hF, lintegral_map' hF1.aemeasurable hf,
    lintegral_congr_ae (hae.mono fun s hs => congrArg F hs)]
  refine (Measure.lintegral_compProd (hF.comp m')).trans ?_
  refine lintegral_congr_ae (hf.ae_eq_mk.mono fun ω hω => ?_)
  have hF2 : Measurable fun w => F (f ω,w) := hF.comp measurable_prodMk_left
  dsimp only
  rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ hφ, lintegral_map hF2 hφ]
  exact lintegral_congr fun b => congrArg (fun v => F (v,φ b)) hω.symm

theorem ae_fst {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure (A × B)} {ν : Measure A} (h : μ.map Prod.fst = ν)
    {p : A → Prop} (hp : ∀ᵐ a ∂ν, p a) : ∀ᵐ s ∂μ, p s.1 := by
  rw [← h] at hp; exact ae_of_ae_map measurable_fst.aemeasurable hp

theorem tau_measurable : Measurable tau :=
  markedTarget_measurable.comp measurable_snd.fst

/-- The painted auxiliary field, given the input. -/
def DK [IsMarkovKernel fieldCompanionKernel] : Kernel SurfaceInput AuxiliaryField := (targetKernel.map Prod.fst).comap tau tau_measurable

theorem DK_apply [IsMarkovKernel fieldCompanionKernel] (v : SurfaceInput) : DK v = draw (tau v) := by
  rw [DK, Kernel.comap_apply, Kernel.map_apply _ measurable_fst]; rfl

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel DK := by
  have := Kernel.IsMarkovKernel.map targetKernel (measurable_fst : Measurable (Prod.fst : WallSample → AuxiliaryField))
  unfold DK; infer_instance

/-- The two fields in the chart of the marks. -/
def fv (q : SurfaceInput × AuxiliaryField) : P567.FieldPair := (P1872.realField (gaugeTarget .marks q.1.2.1.1.1).1 q.1.2.1.2,q.2)

theorem fv_measurable : Measurable fv := by
  have m2 : Measurable fun v : SurfaceInput => v.2.1.1.1 := by fun_prop
  have h : Measurable fun q : SurfaceInput × AuxiliaryField => ((gaugeTarget .marks q.1.2.1.1.1).1,q.1.2.1.2) :=
    (((P589.gaugeTarget_measurable .marks).comp m2).fst.comp measurable_fst).prodMk (by fun_prop)
  exact (P1872.measurable_realField.comp h).prodMk measurable_snd

theorem lam_measurable {r : Kernel S12.PrimaryInput (ℕ → UnmarkedSample)} [IsMarkovKernel r]
    {Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles} (hΦ : Measurable Φ) : Measurable (lam r Φ) := by
  have hΦ' : Measurable fun z : (ℕ → UnmarkedSample) × (S12.PrimaryInput × Placements) => first (Φ z) := first_measurable.comp hΦ
  have e : lam r Φ = fun v => P1764.drawn r Prod.fst measurable_fst (fun z : (ℕ → UnmarkedSample) × (S12.PrimaryInput × Placements) => first (Φ z)) (look v) :=
    funext fun v => (drawn_apply r measurable_fst hΦ' _).symm
  rw [e]; exact (Kernel.measurable _).comp look_measurable

section Kernels
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : OrdinaryData Ω} {y : RawSurfaceData Ω'} {T : CostUnits} {ξ : ℝ} {i : ℤ}
  {w : MarkedTarget → ℝ≥0∞}

/-- Input and auxiliary field of a surface. -/
theorem law_input [IsMarkovKernel fieldCompanionKernel] (hy : IsSurface .free y) [IsProbabilityMeasure y.primary.law] :
    (surfaceLaw .marks y).map (fun s => (surfaceInput y s.1,s.2.1)) = inputLaw y ⊗ₘ DK ∧
      AEMeasurable (fun s : Ω' × WallSample => (surfaceInput y s.1,s.2.1)) (surfaceLaw .marks y) := by
  have hi := (P589.SurfaceInputMeasurable_of .free Ω' y hy).2
  have h := surface_target_law hy
  constructor
  · rw [h]
    exact push_input (κ := targetKernel) hi tau_measurable (markedTarget_measurable.comp (hy.1.2.1.prodMk hy.1.2.2.1)) measurable_fst
  · have hq : Measure.QuasiMeasurePreserving Prod.fst (surfaceLaw .marks y) y.primary.law :=
      ⟨measurable_fst, by
        rw [h, show (y.primary.law ⊗ₘ targetKernel.comap (fun ω => markedTarget (y.sphere ω) (y.height ω))
          (markedTarget_measurable.comp (hy.1.2.1.prodMk hy.1.2.2.1))).map Prod.fst = y.primary.law from Measure.fst_compProd _ _]⟩
    exact (hi.comp_quasiMeasurePreserving hq).prodMk measurable_snd.fst.aemeasurable

variable (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h87 : I01.P8_7_actual) (hx : IsOrdinaryExtraction x) (hy : IsSurface .free y)
include hC h6 h87 hx hy

/-- **The kernel of the profiles of the tests in K**, given the fields, is the kernel given the input. -/
theorem kernel_read (hs : IsSharedInput (inputLaw y)) (hB : BothColours) (hT : T.Positive) (hl : HasSurfaceLimits y T) (hw : Measurable w)
    (hid : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),surfacePassage .marks y T ω))).withDensity fun v => w v.1)
    [IsFiniteMeasure (ordinaryFieldLaw x)] [IsProbabilityMeasure (surfaceLaw .marks y)] [IsProbabilityMeasure y.primary.law]
    {K : Set ℂ} (hK : IsCompact K) : (∀ᵐ s ∂surfaceLaw .marks y,
      (profileKernel x ξ i (surfaceFields y s)).map (keepRead K) =
        (condDistrib (surfacePassage .marks y T) (surfaceInput y) y.primary.law (surfaceInput y s.1)).map (keepRead K)) ∧
      fieldLaw x ≪ (surfaceLaw .marks y).map (surfaceFields y) ∧ (surfaceLaw .marks y).map (surfaceFields y) ≪ fieldLaw x := by
  have hKe := P513.FieldCompanionExtension_of hC h6.1
  have hk := (readsKernel_of hKe h87 hy hs hT hl hK (G := readTests K) (H := id) measurable_id (T := T)
    (Z := fun s => restrictProfiles K (surfaceProfiles .marks y T s.1)) rfl rfl).1
  have hp := surfacePassage_measurable hl
  have hG : Measurable (keepRead K) := P1917.keep_measurable K
  obtain ⟨h1, h2⟩ := transfer_offset hKe hx hy hl hw hid (readTests_measurable K) hk
  have hac := fields_ac hC h6.1 hB hx hy
  have hF := P519.fields_measurable x hx
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ i ω.1 :=
    (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_fst
  have h3 := condDistrib_comp (μ := ordinaryFieldLaw x) hF.aemeasurable hX.aemeasurable hG
  have hfa : AEMeasurable (surfaceFields y) (surfaceLaw .marks y) :=
    inputFields_marks_measurable.comp_aemeasurable (fieldInput_aemeasurable hKe hy)
  have h4 := P704.given_fieldInput (P589.FieldInputMeasurable_of hKe) hy (g := .marks) (by simp) (z := fun ω => keepRead K (surfacePassage .marks y T ω)) (hG.comp hp)
  have hi := (P589.SurfaceInputMeasurable_of .free Ω' y hy).2
  have h5 := condDistrib_comp (μ := y.primary.law) hi hp.aemeasurable hG
  have hq : (surfaceLaw .marks y).map Prod.fst = y.primary.law :=
    ((P589.FieldInputMeasurable_of hKe) .free Ω' y hy .marks (by simp)).2.1
  have h5' : ∀ᵐ s ∂surfaceLaw .marks y, condDistrib (keepRead K ∘ surfacePassage .marks y T) (surfaceInput y) y.primary.law (surfaceInput y s.1) =
      ((condDistrib (surfacePassage .marks y T) (surfaceInput y) y.primary.law).map (keepRead K)) (surfaceInput y s.1) :=
    ae_fst hq (ae_of_ae_map hi h5)
  refine ⟨?_, h2, hac⟩
  filter_upwards [ae_of_ae_map hfa (hac.ae_le h1), ae_of_ae_map hfa (hac.ae_le h3), hk, h4, h5'] with s a1 a2 a3 a4 a5
  rw [Kernel.map_apply _ hG] at a2 a5
  exact a2.symm.trans (a1.trans (a3.symm.trans (a4.trans a5)))

/-- **The same on the input and the auxiliary field.** -/
theorem kernel_input (hs : IsSharedInput (inputLaw y)) (hB : BothColours) (hT : T.Positive) (hl : HasSurfaceLimits y T) (hw : Measurable w)
    (hid : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),surfacePassage .marks y T ω))).withDensity fun v => w v.1)
    [IsFiniteMeasure (ordinaryFieldLaw x)] [IsMarkovKernel fieldCompanionKernel] [IsProbabilityMeasure y.primary.law]
    {r : Kernel S12.PrimaryInput (ℕ → UnmarkedSample)} [IsMarkovKernel r]
    {Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles} (hΦ : Measurable Φ)
    (hr : ∀ᵐ v ∂inputLaw y, condDistrib (surfacePassage .marks y T) (surfaceInput y) y.primary.law v = lam r Φ v) :
    (∀ᵐ q ∂inputLaw y ⊗ₘ DK, ∀ n : ℕ, (profileKernel x ξ i (fv q)).map (keepRead (Metric.closedBall 0 n)) =
      (lam r Φ q.1).map (keepRead (Metric.closedBall 0 n))) ∧
      fieldLaw x ≪ (inputLaw y ⊗ₘ DK).map fv ∧ (inputLaw y ⊗ₘ DK).map fv ≪ fieldLaw x := by
  have hKe := P513.FieldCompanionExtension_of hC h6.1
  have hq := (P589.FieldInputMeasurable_of hKe) .free Ω' y hy .marks (by simp)
  have : IsProbabilityMeasure (surfaceLaw .marks y) := hq.1
  obtain ⟨e, he⟩ := law_input hy
  have hi := (P589.SurfaceInputMeasurable_of .free Ω' y hy).2
  have ef : (inputLaw y ⊗ₘ DK).map fv = (surfaceLaw .marks y).map (surfaceFields y) := by
    rw [← e, AEMeasurable.map_map_of_aemeasurable fv_measurable.aemeasurable he]; rfl
  have hr' : ∀ᵐ s ∂surfaceLaw .marks y, condDistrib (surfacePassage .marks y T) (surfaceInput y) y.primary.law (surfaceInput y s.1) =
      lam r Φ (surfaceInput y s.1) := ae_fst hq.2.1 (ae_of_ae_map hi hr)
  have key := fun n : ℕ => kernel_read hC h6 h87 hx hy hs hB hT hl hw hid (isCompact_closedBall (0:ℂ) n)
  refine ⟨ae_all_iff.2 fun n => ?_, ef ▸ (key 0).2.1, ef ▸ (key 0).2.2⟩
  have hG : Measurable (keepRead (Metric.closedBall 0 n)) := P1917.keep_measurable _
  have hset : MeasurableSet {q : SurfaceInput × AuxiliaryField | (profileKernel x ξ i (fv q)).map (keepRead (Metric.closedBall 0 n)) =
      (lam r Φ q.1).map (keepRead (Metric.closedBall 0 n))} :=
    measurableSet_kernel_eq ((Measure.measurable_map _ hG).comp ((Kernel.measurable _).comp fv_measurable))
      ((Measure.measurable_map _ hG).comp ((lam_measurable hΦ).comp measurable_fst))
  rw [← e]
  refine (ae_map_iff he hset).2 ?_
  filter_upwards [(key n).1, hr'] with s h1 h2
  rw [← h2]; exact h1

end Kernels
end CriticalFK.P1915
#print axioms CriticalFK.P1915.kernel_input
