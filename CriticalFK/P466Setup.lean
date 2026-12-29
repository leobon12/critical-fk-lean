import CriticalFK.P466Fib
import CriticalFK.P466Par
import CriticalFK.P213Field
import CriticalFK.P225Data
import IGBlueprint.Lib.N27_4StdCoupling
import IGBlueprint.Lib.N62_6FinObj
import IGBlueprint.Lib.ExtYuExist

/-!
# The coupled path on a standard Borel space

`exists_trunk`: a standard Borel space with a zero-boundary field of the half-plane and the path of the word `(-1; -1)` coupled to it; the path is
the graph path of the field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtYu S44
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Coupling InteractingSLE.Sec7
local notation "QH" => QuantumZipper.H
local notation "WT" => Word.adjacent (-1) (-1)

theorem wt_legal : (WT).legal := P226.ordinaryWord_legal

theorem wt_mean : ∀ z ∈ QH, (WT).mean 4 z = 0 := fun z hz => by
  have h := N9_5Fin.mean_adj 4 (-1) (-1) (x := z) hz
  simpa [N9_5Fin.two] using h

theorem wt_flat : ∀ x ∉ forceJumpSet (WT).xL (WT).xR, forceBoundaryData 4 (WT).ρL (WT).ρR (WT).xL (WT).xR x = 0 := fun x hx => by
  have h0 : x ≠ 0 := fun h => hx (h ▸ mem_insert _ _)
  exact (P225.zero_data h0).2

theorem wt_ext : IsBoundedHarmonicExtension (forceBoundaryData 4 (WT).ρL (WT).ρR (WT).xL (WT).xR) (forceJumpSet (WT).xL (WT).xR) fun _ => 0 := by
  refine ⟨fun z _ => InnerProductSpace.harmonicAt_const _, ⟨0, fun z _ => by simp⟩, fun x hx => ?_⟩
  rw [wt_flat x hx]; exact tendsto_const_nhds

theorem centred_zero {Ω : Type} (h : Ω → HField) : centredField h (fun _ => 0) = h := by
  funext ω
  refine DFunLike.ext _ _ fun φ => ?_
  rw [centredField_apply h (fun z _ => InnerProductSpace.harmonicAt_const _)]
  simp

/-- What the coupled path satisfies. -/
structure Coupled {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Stage) (h : Ω → HField) (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) : Prop where
  coup : SignedCoupling 4 WT P 𝓕 X B h
  mh : Measurable h
  law : P.map h = zeroLaw
  life : ∀ᵐ ω ∂P, (X ω).life = ⊤
  good : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧ Continuous (X ω).η ∧ IsGeneratingTrace (X ω).W ⊤ (X ω).η ∧
    Tendsto (pt ∘ (X ω).η) atTop (𝓝 pole)
  path : ∀ᵐ ω ∂P, rayC (X ω).η = line (h ω)

theorem exists_trunk : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Ω → Stage) (h : Ω → HField) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ), Coupled P X h 𝓕 B := by
  have hw := wt_legal
  obtain ⟨e, X, h, hs, ⟨mX, ⟨𝓕, B, hC⟩, -⟩, hL⟩ := N27_4.exists_standard_coupling (k := 4) (by norm_num) hw.1
  have hP := hC.1
  have mh : Measurable h := hC.2.1.2.1
  have mp : Measurable fun ω => (X ω, h ω) := mX.prodMk mh
  have a1 : ∀ᵐ ω ∂e.law, (X ω).path = graphPath 4 WT (h ω) := by
    have h1 := (N15_6.fieldGraph_graphPath (k := 4) (by norm_num) hw.1).2
    have h2 := (ae_of_ae_map (N37_3.aemeasurable_pathPair (by norm_num) hw.1) h1).mono fun q h => h.symm
    rw [← hL.2] at h2
    exact ae_of_ae_map mp.aemeasurable h2
  have a2 : ∀ᵐ ω ∂e.law, (X ω).generated ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ := by
    have h2 := N27_4.ae_coupled_stage (k := 4) ⟨by norm_num, le_rfl⟩ hw
    rw [← hL.2] at h2
    exact ae_of_ae_map mp.aemeasurable h2
  refine ⟨e.space, e.sigma, hs, e.law, hP, X, h, 𝓕, B, hC, mh, ?_, a2.mono fun ω h => h.2.2.2, ?_, ?_⟩
  · have h1 := N37_3.paired_snd (k := 4) (w := WT) (by norm_num) hw.1
    have h2 : (coupled 4 WT).map Prod.snd = (WT).field 4 := by
      rw [← h1, paired, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N37_3.aemeasurable_pathPair (by norm_num) hw.1)]; rfl
    rw [show e.law.map h = (e.law.map fun ω => (X ω, h ω)).map Prod.snd from (Measure.map_map measurable_snd mp).symm, hL.2, h2]
    exact P213.lineWord_field
  · filter_upwards [a2] with ω ⟨h1, h2, h3, h4⟩
    have h5 := h1.1
    rw [h4] at h5
    refine ⟨h2, h3, ?_, h5, h1.2.2.2 h4⟩
    have h6 := h5.2.1
    rwa [show {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⊤} = univ from by ext s; simp, continuousOn_univ] at h6
  · filter_upwards [a1, a2] with ω h1 h2
    have e2 : rayC (X ω).η = (X ω).path := by
      unfold rayC Stage.path
      congr 1; funext u
      unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_left (c := (X ω).life = ⊤) h2.2.2.2]
    rw [e2, h1]; rfl

/-- The path is determined by the field. -/
theorem Coupled.det {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Stage} {h : Ω → HField}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (C : Coupled P X h 𝓕 B) :
    LP.IsFieldDeterminedHistory P (centredField h fun _ => 0) (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left WT i t)
      (fun i t ω => (X ω).toDrive.right WT i t) fun ω => (X ω).life := by
  rw [centred_zero]
  exact Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 (by norm_num) wt_legal.1 P 𝓕 _ _ _ B _ h C.coup.2.1

theorem Coupled.drv {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Stage} {h : Ω → HField}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (C : Coupled P X h 𝓕 B) : RecordedDrive WT X := by
  obtain ⟨hdrv, -⟩ := C.coup.2.1.2.2.2
  exact hdrv

end CriticalFK.P466
