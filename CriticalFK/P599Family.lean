import CriticalFK.P599Repair
import CriticalFK.P599Pull
import CriticalFK.P599Couple
import CriticalFK.I01StandardPaths
import CriticalFK.P192Standard

/-! `SurfaceFamilyExists` from the repaired extraction `SharedExtraction`: one diagonal subsequence for all
members, then one sample space on which the inputs agree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P599
open I01

instance surfaceInput_standard : StandardBorelSpace SurfaceInput := by
  have h1 : StandardBorelSpace S12.PrimaryInput := inferInstance
  have h2 : StandardBorelSpace S09.SphereMarked := inferInstance
  have h3 : StandardBorelSpace Placements := inferInstance
  have h4 : StandardBorelSpace EmbeddedPart := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ h1 h4

/-- What `SharedExtraction` gives for one sequence of perimeters. -/
structure Member (Λ : Measure SurfaceInput) (P : ℕ → ℝ) (T : CostUnits) (Ω : Type) [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) : Prop where
  scale : x.primary.scale = P
  past : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›
  sources : Measurable fun ω => (x.primary.limit ω).sources
  raw : IsRawChartExtraction x
  limits : HasSurfaceLimits x T
  law : x.primary.law.map (surfaceInput x) = Λ

theorem member_restrict {Λ : Measure SurfaceInput} {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (T : CostUnits) {s : ℕ → ℕ} (hs : StrictMono s)
    (h5 : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›)
    (h6 : Measurable fun ω => (x.primary.limit ω).sources)
    (h7 : IsRawChartExtraction (x.restrict s)) (h8 : HasSurfaceLimits x T)
    (h9 : x.primary.law.map (surfaceInput x) = Λ) :
    Member Λ (x.primary.scale ∘ s) (T.restrict s) Ω (x.restrict s) where
  scale := rfl
  past := h5
  sources := h6
  raw := h7
  limits := restrict_limits x T hs h8
  law := h9

/-- One subsequence serves all members. -/
theorem members {Λ : Measure SurfaceInput}
    (H : ∀ (P : ℕ → ℝ) (T : CostUnits) (N : ℕ), (∀ j, 0 < P j) → Tendsto P atTop atTop → T.Positive →
      ∃ (Ω : Type) (m : MeasurableSpace Ω) (x : RawSurfaceData Ω) (r : ℕ → ℕ),
        StandardBorelSpace Ω ∧ StrictMono r ∧ (∀ j < N, r j = j) ∧ x.primary.scale = P ∘ r ∧
        (∀ a, primaryPast x.primary a ≤ m) ∧ Measurable (fun ω => (x.primary.limit ω).sources) ∧
        (∀ s, StrictMono s → IsRawChartExtraction (x.restrict s)) ∧
        HasSurfaceLimits x (T.restrict r) ∧ x.primary.law.map (surfaceInput x) = Λ)
    (P : ℕ → ℕ → ℝ) (T : ℕ → CostUnits)
    (hP : ∀ e, (∀ j, 0 < P e j) ∧ Tendsto (P e) atTop atTop ∧ (T e).Positive) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ e, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω),
      StandardBorelSpace Ω ∧ Member Λ (P e ∘ t) ((T e).restrict t) Ω x := by
  have step : ∀ (e : ℕ) (R : {R : ℕ → ℕ // StrictMono R}), ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ j < e, r j = j) ∧ ∀ s, StrictMono s → ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (x : RawSurfaceData Ω), StandardBorelSpace Ω ∧
          Member Λ (P e ∘ R.1 ∘ r ∘ s) ((T e).restrict (R.1 ∘ r ∘ s)) Ω x := fun e R => by
    obtain ⟨Ω,m,x,r,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := H (P e ∘ R.1) ((T e).restrict R.1) e
      (fun j => (hP e).1 _) ((hP e).2.1.comp R.2.tendsto_atTop)
      (fun a j => (hP e).2.2 a _)
    refine ⟨r,h2,h3,fun s hs => ⟨Ω,m,x.restrict s,h1,?_⟩⟩
    have h10 := member_restrict x _ hs h5 h6 (h7 s hs) h8 h9
    rw [h4] at h10
    exact h10
  choose r hr hfix hx using step
  let R : ℕ → {R : ℕ → ℕ // StrictMono R} := fun e =>
    Nat.rec ⟨id,strictMono_id⟩ (fun e R => ⟨R.1 ∘ r e R,R.2.comp (hr e R)⟩) e
  obtain ⟨t,ht,h⟩ := diagonal (S := fun e => (R e).1) (ρ := fun e => r e (R e)) (R 0).2
    (fun e => hr e _) (fun e => hfix e _) (fun e => rfl)
  refine ⟨t,ht,fun e => ?_⟩
  obtain ⟨s,hs,he⟩ := h e
  have h1 : (R e).1 ∘ r e (R e) ∘ s = t := he.symm
  exact h1 ▸ hx e (R e) s hs

theorem SurfaceFamilyExists_of (h : SharedExtraction) : SurfaceFamilyExists := by
  obtain ⟨Λ,hsh,H⟩ := h
  intro P T hP
  obtain ⟨t,ht,hm⟩ := members H P T hP
  choose Ω m x hΩ hx using hm
  have hi : ∀ e, IsProbabilityMeasure (x e).primary.law ∧
      AEMeasurable (surfaceInput (x e)) (x e).primary.law := fun e =>
    P589.SurfaceInputMeasurable_of .free (Ω e) (x e) (hx e).raw
  have hp : ∀ e, IsProbabilityMeasure (x e).primary.law := fun e => (hi e).1
  have hΛ : IsProbabilityMeasure Λ := by
    rw [← (hx 0).law]; exact (Measure.isProbabilityMeasure_map_iff (hi 0).2).2 (hp 0)
  obtain ⟨μ,ψ,hψ⟩ := couple Λ Ω (fun e => (x e).primary.law) (fun e => surfaceInput (x e))
    (fun e => (hi e).2) (fun e => (hx e).law)
  refine ⟨_,inferInstance,inferInstance,fun e => pull (x e) μ (ψ e),t,ht,fun e => ⟨?_,?_,?_,rfl,?_⟩,fun e => ⟨(hx e).scale,?_⟩⟩
  · exact pull_extraction (x e) (hψ e).1 (hx e).past (hx e).sources (hx e).raw
  · exact fun a j => (hP e).2.2 a _
  · exact pull_limits (x e) _ (hψ e).1 (hx e).limits
  · filter_upwards [(hψ e).2,(hψ 0).2] with ω a b
    exact (surfaceInput_pull (x e) μ (ψ e) ω).trans (a.trans (b.symm.trans
      (surfaceInput_pull (x 0) μ (ψ 0) ω).symm))
  · exact (congrArg IsSharedInput (show inputLaw (pull (x e) μ (ψ e)) = Λ from
      (map_pull (hψ e).1 (hi e).2).trans (hx e).law)).mpr hsh

end CriticalFK.P599
#print axioms CriticalFK.P599.SurfaceFamilyExists_of
