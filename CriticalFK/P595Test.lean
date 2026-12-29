import CriticalFK.P595Repair
import CriticalFK.K14Blue
import CriticalFK.P1587Local
import CriticalFK.P596Same
import CriticalFK.P701Plan
import CriticalFK.P1313
import CriticalFK.P1116Weights

/-! P595: tests of the repaired texts (installed by K14). The colour in the local type is the true colour and separates blue and red disks; the new
protection follows from retention. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595
open I01

/-! The colour: `mosaic_blue` and its lemmas stand in `K14Blue.lean` now. -/

/-! The numbers. -/

theorem number_spec (q : LocalChartType) : ∃ q', Encodable.encode q' = localNumber q ∧ SameLocal q q' :=
  Nat.sInf_mem (s := {n | ∃ q', Encodable.encode q' = n ∧ SameLocal q q'})
    ⟨_,q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl⟩

theorem sameLocal_of_number {q q' : LocalChartType} (h : localNumber q = localNumber q') : SameLocal q q' := by
  obtain ⟨r, h1, h2⟩ := number_spec q
  obtain ⟨r', h3, h4⟩ := number_spec q'
  obtain rfl : r = r' := Encodable.encode_injective (h1.trans (h.trans h3.symm))
  exact ⟨h2.1.trans h4.1.symm,h2.2.1.trans h4.2.1.symm,h2.2.2.1.trans h4.2.2.1.symm,h2.2.2.2.1.trans h4.2.2.2.1.symm,
    h2.2.2.2.2.1.trans h4.2.2.2.2.1.symm,h2.2.2.2.2.2.1.trans h4.2.2.2.2.2.1.symm,h2.2.2.2.2.2.2.trans h4.2.2.2.2.2.2.symm⟩

/-- One-terminal blocks have one number for each colour. -/
theorem disk_number {u : Bool} {q q' : LocalChartType} (h : P1587.IsDisk u q) (h' : P1587.IsDisk u q') :
    localNumber q = localNumber q' := P1587.number_eq h h'

/-- Blue and red one-terminal blocks have different numbers. -/
theorem disk_colour {u u' : Bool} {q q' : LocalChartType} (h : P1587.IsDisk u q) (h' : P1587.IsDisk u' q')
    (he : localNumber q = localNumber q') : u = u' := by
  have h1 := (sameLocal_of_number he).2.1
  rw [h.1, h'.1] at h1
  simpa using h1

/-! Charts supply the new protection. -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- If the retention is complete and has the groups of the chart, every piece near the inner compact is in the block. -/
theorem piecesNear_of (g : ReadChart) (x : RawSurfaceData Ω) {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, (finiteRetention x.primary b j ω c.key.requests m).Complete b ∧
      retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {K : Set ℂ}
    (hK : (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' K) ⊆ interior (b.protection a)) :
    PiecesNear g x c i K (ω,m) :=
  P596.piecesNear_of g x h a i hi hK

/-- The new protection from the data of `P550.SupportedCharts`. -/
theorem protects_of (g : ReadChart) (x : RawSurfaceData Ω) {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, (finiteRetention x.primary b j ω c.key.requests m).Complete b ∧
      finiteProtectionCovered x.primary b j ω c.key.requests m ∧
      retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {K : Set ℂ}
    (hK : (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' K) ⊆ interior (b.protection a)) :
    BlockProtects g x c i K (ω,m) :=
  P596.protects_of g x h a i hi hK

end CriticalFK.P595
