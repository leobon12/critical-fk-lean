import CriticalFK.I01StatementsChartCompiler
import CriticalFK.I01StatementsAssembly
import CriticalFK.P550Frames

/-! The geometric support and the separate finite compiler obligations.
None of these predicates removes failed compilations from a measure. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P550
open I01

/-- Exactly the support already supplied by separated retention. -/
def RetentionSupport {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) : Prop :=
  ∃ h : ℕ, ∃ E : Set MosaicMarks,
    MeasurableSet E ∧ S12.positiveChartSupport mosaicMarkLaw E ∧
      ∀ m ∈ E, eventuallyAdmissible p ω h m ∧
        (limitRetention p b ω h m).Complete b ∧
        (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
        ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧
          finiteProtectionCovered p b j ω h m

/-- A positive measurable set of marks on which the complete chart code
stabilizes. `R` is an additional conclusion about each selected code. -/
def SupportedCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    (R : FiniteChartCode → Prop) : Prop :=
  ∃ h : ℕ, ∃ E : Set MosaicMarks,
    MeasurableSet E ∧ S12.positiveChartSupport mosaicMarkLaw E ∧
      ∀ m ∈ E, ∃ c : FiniteChartCode, R c ∧
        (limitRetention p b ω h m).Complete b ∧
        (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
        ∀ᶠ j in atTop,
          (finiteRetention p b j ω h m).Complete b ∧
          finiteProtectionCovered p b j ω h m ∧
          c.Realized (p.finite j ω) (p.scale j) m ∧
          retainedChartCode p b j ω h m = c

theorem SupportedCharts.mono {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    {R S : FiniteChartCode → Prop} (h : SupportedCharts p b ω R)
    (hRS : ∀ c, R c → S c) : SupportedCharts p b ω S := by
  obtain ⟨h, E, hE, hpos, H⟩ := h
  refine ⟨h, E, hE, hpos, fun m hm => ?_⟩
  obtain ⟨c, hR, hrest⟩ := H m hm
  exact ⟨c, hRS c hR, hrest⟩

/-- Size, endpoint-change and terminal-perimeter rows, without transports. -/
def SizeRows (c : FiniteChartCode) : Prop :=
  ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b),
    match c.rows[b][i] with
    | .transport _ _ _ _ | .threshold _ _ _ _ => True
    | q => ∃ e, RowCompiles c q e

/-- Translations and threshold rows, with all fixed-lift branches retained. -/
def TransportRows (c : FiniteChartCode) : Prop :=
  ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b),
    match c.rows[b][i] with
    | .transport s t rev k => ∃ e, RowCompiles c (.transport s t rev k) e
    | .threshold s t rev k => ∃ e, RowCompiles c (.threshold s t rev k) e
    | _ => True

theorem rows_of_parts (c : FiniteChartCode) (hs : SizeRows c) (ht : TransportRows c) :
    ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b), ∃ e, RowCompiles c c.rows[b][i] e := by
  intro b i
  have hs' := hs b i
  have ht' := ht b i
  cases hq : c.rows[b][i] <;> simp_all only

theorem compilable_of_parts (c : FiniteChartCode) (hs : SizeRows c)
    (ht : TransportRows c) (hf : HasCoordinateFrame c) : c.Compilable :=
  ⟨independent_of_frame c hf, rows_of_parts c hs ht⟩

/-- The original chart code can be read back from an eventual code. -/
theorem stable_code_requests {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) (h : ℕ)
    (m : MosaicMarks) (c : FiniteChartCode)
    (hc : ∀ᶠ j in atTop, retainedChartCode p b j ω h m = c) : c.key.requests = h := by
  obtain ⟨j, hj⟩ := hc.exists
  rw [← hj]
  rfl

/-- Every selected support really satisfies the repaired chart support,
including limit completeness. No measurability of a joint sample law is used. -/
theorem supported_retained {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    {R : FiniteChartCode → Prop} (H : SupportedCharts p b ω R) :
    ∃ h : ℕ, ∃ E : Set MosaicMarks,
      MeasurableSet E ∧ S12.positiveChartSupport mosaicMarkLaw E ∧
      ∀ m ∈ E, ∃ c : FiniteChartCode,
        R c ∧ c.key.requests = h ∧ RetainedChart p b c (ω, m) := by
  obtain ⟨h, E, hE, hpos, H⟩ := H
  refine ⟨h, E, hE, hpos, fun m hm => ?_⟩
  obtain ⟨c, hR, hlim, hcover, H⟩ := H m hm
  have hk : c.key.requests = h :=
    stable_code_requests p b ω h m c (H.mono fun _ hj => hj.2.2.2)
  refine ⟨c, hR, hk, ?_⟩
  change (limitRetention p b ω c.key.requests m).Complete b ∧ _
  rw [hk]
  refine ⟨hlim, hcover, ?_⟩
  filter_upwards [H] with j hj
  exact ⟨hj.1, hj.2.1, congrArg FiniteChartCode.groups hj.2.2.2⟩

#print axioms compilable_of_parts
#print axioms supported_retained

end CriticalFK.P550
