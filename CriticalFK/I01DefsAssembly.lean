import CriticalFK.I01DefsRetention

/-! Incidences of actual flag occurrences. Raw internal gluings and consumed
interfaces partition ST1's original flag gluings. No quotient vertex names are
substituted for occurrences, including at pinches and bare tree edges. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

abbrev FlagOccurrence (n : ℕ+) := ST1.Flag n × ST1.Triangle

/-- A deterministic partition of the full triangulation at the exposed cuts.
Unexposed flags form the outside raw piece; overlapping closed boundaries do
not duplicate a flag interior. -/
def flagPiece (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (t : ST1.Flag (ST4.size x.1)) : Option ℕ :=
  let M := ST1.representative x.2.1.1.1
  let ps := finiteMosaicPieces x P h m
  (List.range ps.length).find? fun i =>
    match ps[i]? with
    | none => false
    | some a => Set.range (ST1.flagInclusion M.1.val t) ⊆ a.cell

def placedOccurrence {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (j : ℕ) (a : FlagOccurrence (ST4.size (p.finite j ω).1)) : ST1.Sphere :=
  p.placement ω j (ST1.flagInclusion (ST1.representative
    (p.finite j ω).2.1.1.1).1.val a.1 a.2)

/-- `inner` contains all lifts, rather than a chosen representative. Retained
occurrences are those in whole flags covered by the assigned raw pieces/stars. -/
def incidenceAssembly {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (a : Fin B) :
    S12.IncidenceAssembly (FlagOccurrence (ST4.size (p.finite j ω).1)) where
  whole u v := ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val u.1 u.2 =
    ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val v.1 v.2
  raw u v := ST1.FlagGluing (ST1.representative (p.finite j ω).2.1.1.1).1.val u v ∧
    flagPiece (p.finite j ω) (p.scale j) h m u.1 =
      flagPiece (p.finite j ω) (p.scale j) h m v.1
  consumed u v := ST1.FlagGluing (ST1.representative (p.finite j ω).2.1.1.1).1.val u v ∧
    flagPiece (p.finite j ω) (p.scale j) h m u.1 ≠
      flagPiece (p.finite j ω) (p.scale j) h m v.1
  retained := {u | Set.range (fun q => placedOccurrence p ω j (u.1,q)) ⊆
    retentionRegion (finiteRetention p b j ω h m) a}
  inner := {u | placedOccurrence p ω j u ∈ b.protection a}

theorem incidenceAssembly_exact {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (a : Fin B) :
    (incidenceAssembly p b j ω h m a).Exact := by
  intro u v
  have hr : (fun u v => (incidenceAssembly p b j ω h m a).raw u v ∨
      (incidenceAssembly p b j ω h m a).consumed u v) =
      ST1.FlagGluing (ST1.representative (p.finite j ω).2.1.1.1).1.val := by
    funext u v
    apply propext
    simp only [incidenceAssembly]
    tauto
  change (Quotient.mk _ u = Quotient.mk _ v) ↔ _
  rw [S12.IncidenceAssembly.generated, hr]
  exact Quotient.eq

theorem incidenceAssembly_stars {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (a : Fin B)
    (hc : finiteProtectionCovered p b j ω h m) :
    (incidenceAssembly p b j ω h m a).FullStars := by
  intro u hu v huv
  apply hc a v.1
  refine ⟨placedOccurrence p ω j v, ⟨v.2,rfl⟩, ?_⟩
  change placedOccurrence p ω j u ∈ b.protection a at hu
  change ST1.flagInclusion _ u.1 u.2 = ST1.flagInclusion _ v.1 v.2 at huv
  simpa only [placedOccurrence, ← huv] using hu

end CriticalFK.I01
