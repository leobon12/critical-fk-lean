import CriticalFK.P1833Kind
import CriticalFK.P1833Clauses

/-! P1833: **the surface with fresh area marks**, `Gap8_repaired`: the text of `P704.Gap8` for inputs whose marks are free. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

/-- All clauses together. -/
theorem fresh_isFresh {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
    {U : CostUnits} {X : Ω → SurfaceInput} (hx : IsSurface κ x)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
    (hU : U.Positive) (hX : Measurable X) (hXe : ∀ᵐ ω ∂x.primary.law, surfaceInput x ω = X ω)
    (hy : ∃ κ, IsSurface κ (fresh x T) ∧ κ.Shared (fresh x T)) (hlimits : HasSurfaceLimits x U) :
    P704.IsFresh x U (fresh x T) (fun s => X s.1) := by
  have hp := (P589.surface_core κ x hx).1
  have hmp : Measurable (surfaceProfiles .sphere x U) := (hlimits .sphere).2.1
  have hq := Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := cube)
  refine ⟨hy,marks_values hx hT hU,?_,?_,hX.comp measurable_fst,?_,?_,marks_law hx hT hl hU hX hXe hmp,bare_neutral hx hT hl hX hXe⟩
  · rw [show surfaceProfiles .sphere (fresh x T) U = fun s => surfaceProfiles .sphere x U s.1 from funext (fresh_profiles hU)]
    exact hmp.comp measurable_fst
  · refine (hq.ae ((hlimits .sphere).2.2.1 (by decide))).mono fun s ⟨v,hv⟩ => ?_
    exact ⟨v,hv.congr fun j => (fresh_values hU j s).symm⟩
  · refine (reading_law hx hU hX hmp).trans (Measure.map_congr ?_)
    filter_upwards [hXe] with ω h
    exact congrArg (fun v : SurfaceInput => ((v,P704.mainLimit x ω),surfaceProfiles .sphere x U ω)) h.symm
  · refine (hq.ae hXe).mono fun s h => ?_
    exact ⟨congrArg (·.1) h,congrArg (·.2.1.1.1.1) h,congrArg (·.2.1.2) h⟩

/-- **`P704.Gap8` for inputs with free marks.** -/
theorem Gap8_repaired_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : Gap8_repaired := by
  intro κ Ω _ x U hx hsh hfree hU hlimits
  obtain ⟨hp,hs,-,-,-⟩ := P703.surface_basic hx
  have hμ : Measurable fun ω => ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) :=
    P49.state_area_measurable.comp (by fun_prop : Measurable fun ω => (x.sphere ω).1.1.1)
  obtain ⟨T,hT,hl,hlim⟩ := transport x.primary.law hμ fun ω => (x.sphere ω).1.1.1.2.2
  obtain ⟨-,hi⟩ := P589.SurfaceInputMeasurable_of κ Ω x hx
  have hE : P589.KindClause κ (inputLaw (fresh x T)) := by
    rw [fresh_input hx hT hl hfree]; exact P589.surface_clause hx
  refine ⟨Ω × (Fin 3 → ℝ),inferInstance,fresh x T,fun s => hi.mk (surfaceInput x) s.1,
    fresh_isFresh hx hT hl hU hi.measurable_mk hi.ae_eq_mk ⟨κ,fresh_surface hC h9 hx hT hl hlim hE,?_⟩ hlimits⟩
  cases κ with
  | free => exact SurfaceKind.Shared.congr (κ := .free) hsh (fresh_input hx hT hl hfree)
  | unit n => trivial

/-- `P704.Gap8`, from the missing clause of `I01.IsSharedInput`. -/
theorem Gap8_from (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hs : ∀ Λ : Measure SurfaceInput, IsSharedInput Λ → FreeMarks Λ) :
    P704.Gap8 := Gap8_of_clause (Gap8_repaired_of hC h9) hs

/-- **`P704.Gap8`**: `FreeMarks` is the third clause of `I01.IsSharedInput`. -/
theorem Gap8_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : P704.Gap8 := Gap8_from hC h9 fun _ h => h.2.2.1

end CriticalFK.P1833
#print axioms CriticalFK.P1833.Gap8_repaired_of
#print axioms CriticalFK.P1833.Gap8_from
#print axioms CriticalFK.P1833.Gap8_of
