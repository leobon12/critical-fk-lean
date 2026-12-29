import CriticalFK.I01StatementsActual9
import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsOrdinaryShortcutData
import CriticalFK.I01StatementsOrdinaryProposals
import CriticalFK.P545Read
import CriticalFK.P530Select

/-! Interfaces for the three independent geometric and local-law parts of P566.
The chart is used only as its declared open subtype; no claim about its being
the whole plane, or containing either marked point, occurs here. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P566
open I01

abbrev buffer : Set prototypeChart.1 :=
  S17.buffer shellGeometry prototypeShell

def ball (R : ℝ) : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

def determined (R : ℝ) : Set (PlaneField × S10.AuxiliaryField) :=
  {F | ∃ wall side, S16.WholeWallAround F (Subtype.val '' buffer) (ball R) wall side}

/-- The finite spatial library is independent of the label and the wall radius. -/
structure CapLibrary where
  K : ℝ
  bins : ℕ
  cap : Fin bins → Fin 2 → Set prototypeChart.1
  safe : Fin bins → Fin 2 → Set prototypeChart.1
  V : Fin bins → Set prototypeChart.1
  S : Fin bins → Set prototypeChart.1

def CapLibrary.Geometry (r : CapLibrary) : Prop :=
  0 < r.K ∧ 0 < r.bins ∧
  ∀ b, IsOpen (r.V b) ∧ IsOpen (r.S b) ∧ IsCompact (closure (r.V b)) ∧
    closure (r.V b) ⊆ r.S b ∧ IsCompact (closure (r.S b)) ∧ closure (r.S b) ⊆ buffer ∧
    Disjoint (closure (r.cap b 0)) (closure (r.cap b 1)) ∧
    ∀ j, IsOpen (r.cap b j) ∧ IsOpen (r.safe b j) ∧ IsCompact (closure (r.safe b j)) ∧
      closure (r.safe b j) ⊆ r.cap b j ∧ closure (r.cap b j) ⊆ r.V b

def admissible (d δ : ℝ) (v : OrdinaryShortcutDatum) : Prop :=
  S17.PermittedRectangle (O := prototypeChart.1)
    (S17.middle shellGeometry prototypeShell) buffer d δ v.rectangle ∧
  v.source.val ∈ v.rectangle.face false ∧ v.target.val ∈ v.rectangle.face true

def CapLibrary.Fits (r : CapLibrary) (m : P02.Distance prototypeChart.1)
    (e : ℝ) (b : Fin r.bins) (v : OrdinaryShortcutDatum) : Prop :=
  Subtype.val ⁻¹' v.rectangle.carrier ⊆ r.V b ∧ v.source ∈ r.safe b 0 ∧ v.target ∈ r.safe b 1 ∧
  P02.internalDistance m (r.V b) v.source v.target ≤ ENNReal.ofReal r.K ∧
  ∀ j : Fin 2, ∀ z ∈ r.safe b j,
    P02.internalDistance m (r.cap b j) z (![v.source, v.target] j) ≤ ENNReal.ofReal e

def candidate {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (d δ : ℝ) (c₁ : ℝ≥0)
    (a A e : ℝ) (r : CapLibrary) (i : ℤ) (ω : OrdinaryFieldSample Ω)
    (b : Fin r.bins) (v : OrdinaryShortcutDatum) : Prop :=
  v.Valid x ξ D d δ c₁ i ω.1 ∧
  ENNReal.ofReal a ≤ P02.internalDistance (x.metric ξ D ω.1) buffer v.source v.target ∧
  P02.internalDistance (x.metric ξ D ω.1) buffer v.source v.target ≤ ENNReal.ofReal A ∧
  r.Fits (x.metric ξ D ω.1) e b v

/-- Only profiles supported in the fixed buffer are retained. -/
def protectedRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) : ℕ → ℝ≥0∞ × ℝ≥0∞ :=
  fun q => ((ordinaryProfiles x ξ i ω.1).1 (supportCoordinate (Subtype.val '' buffer) q),
    (ordinaryProfiles x ξ i ω.1).2 (supportCoordinate (Subtype.val '' buffer) q))

abbrev LocalInput (R : ℝ) := S15.LocalPair (ball R) × (ℕ → ℝ≥0∞ × ℝ≥0∞)

def localRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (i : ℤ) (R : ℝ) (ω : OrdinaryFieldSample Ω) : LocalInput R :=
  (S16.localFields (ball R) (ordinaryFields x ω), protectedRead x ξ i ω)

instance localInput_standard (R : ℝ) : StandardBorelSpace (LocalInput R) := by
  letI := P589.localPair_standardBorel (ball R)
  infer_instance

theorem localRead_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (ξ : ℝ) (i : ℤ) (R : ℝ) :
    Measurable (localRead x ξ i R) := by
  apply ((P589.localFields_measurable _).comp (P545.ordinaryFields_measurable hx)).prodMk
  have hm : Measurable (fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ i ω.1) :=
    (P545.ordinaryProfiles_measurable hx ξ i).comp measurable_fst
  exact Measurable.of_eval fun q => ((measurable_pi_apply _).comp hm.fst).prodMk
    ((measurable_pi_apply _).comp hm.snd)

def datumDecode (v : ℂ × ℝ × Fin 4 × OrdinaryPoint × OrdinaryPoint × ℝ≥0) :
    OrdinaryShortcutDatum := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2⟩

instance datum_standard : StandardBorelSpace OrdinaryShortcutDatum := by
  have : StandardBorelSpace OrdinaryPoint := prototypeChart.1.2.measurableSet.standardBorel
  apply Lib.N72_0Fin.Vis.std_of_code (c := OrdinaryShortcutDatum.code) (d := datumDecode)
  · exact measurable_iff_comap_le.mpr le_rfl
  · apply measurable_comap_iff.mpr
    exact measurable_id
  · intro v
    rfl

instance datum_nonempty : Nonempty OrdinaryShortcutDatum := ⟨emptyShortcutDatum⟩

theorem core_ae {X : Type} [MeasurableSpace X] (μ : Measure X) {E : Set X}
    (hE : NullMeasurableSet E μ) : measurableCore μ E =ᵐ[μ] E := by
  have h := hE.compl.toMeasurable_ae_eq.compl
  simpa only [measurableCore, compl_compl] using h

theorem robust_candidate {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (d δ : ℝ) (c₁ : ℝ≥0)
    (a A e : ℝ) (r : CapLibrary) (i : ℤ) (H : Set Ω)
    (hH : ∀ ω ∈ H, ∀ v, admissible d δ v → ∃ b, r.Fits (x.metric ξ D ω) e b v)
    (ω : OrdinaryFieldSample Ω)
    (hω : ω.1 ∈ H ∩ robustPrototypeShortcut x ξ D d δ c₁ a A i) :
    ∃ b v, candidate x ξ D d δ c₁ a A e r i ω b v := by
  have hv := measurableCore_subset x.law _ hω.2
  obtain ⟨b, hb⟩ := hH ω.1 hω.1 _ ⟨hv.1.1, hv.1.2.1, hv.1.2.2.1⟩
  exact ⟨b, _, hv.1, hv.2.1, hv.2.2, hb⟩

end CriticalFK.P566
