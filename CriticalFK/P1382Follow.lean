import CriticalFK.P1382Couple
import CriticalFK.P1382Defs
import CriticalFK.P589Surface
import CriticalFK.P703Orient

/-! P1382: the interface between the coupling and the clauses of an extraction. A clause is transferred by countably
many events: `limit c` is an event of the limit sample, `stage c i` an event of the finite stage i (it may use the scale
of this stage). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1382
open I01

/-- Countably many pairs of events; at stage j the first `count j` of them are controlled with error 2^(-j). -/
structure Events (Ω : Type) where
  stage : ℕ → ℕ → Set RawStage
  limit : ℕ → Set Ω
  count : ℕ → ℕ

/-- On `limit c` the stages are in `stage c j` from some size on. -/
def Events.Valid {Ω : Type} [MeasurableSpace Ω] (e : Events Ω) (x : RawSurfaceData Ω) : Prop :=
  ∀ c, (∀ i, MeasurableSet (e.stage c i)) ∧ MeasurableSet (e.limit c) ∧
    ∀ᵐ ω ∂x.primary.law, ω ∈ e.limit c → ∀ᶠ j in atTop, rawStage x j ω ∈ e.stage c j

/-- One finite stage with the bits of all limit events. -/
def stageRead {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : Events Ω) (i : ℕ) (ω : Ω) :
    RawStage × Bits := (rawStage x i ω,fun c => decide (ω ∈ e.limit c))

/-- y is a recoupling of x along r: one limit sample π, and at each stage j a copy Z j of (stage r j of x, all limit
events) with the law it has in x. The copies of the limit events agree with those of π, and the stage events hold,
up to probability 2^(-j). -/
def Follows {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (e : Events Ω)
    (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  StrictMono r ∧ IsProbabilityMeasure y.primary.law ∧ y.primary.scale = x.primary.scale ∘ r ∧
  ∃ (π : Ω' → Ω) (Z : ℕ → Ω' → RawStage × Bits),
    (Measurable π ∧ Function.Surjective π ∧ ∀ A, y.primary.law (π ⁻¹' A) = x.primary.law A) ∧
    y.primary.law.map π = x.primary.law ∧
    (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
      y.height ω = x.height (π ω)) ∧
    (∀ j, Measurable (y.primary.finite j) ∧ Measurable (Z j) ∧ Measurable (stageRead x e (r j)) ∧
      y.primary.law.map (Z j) = x.primary.law.map (stageRead x e (r j))) ∧
    (∀ᵐ ω ∂y.primary.law, ∀ j, (Z j ω).1.1 = y.primary.finite j ω ∧
      (Z j ω).1.2.1 = (rawStage y j ω).2.1) ∧
    (∀ j, y.primary.law {ω | ∃ c ≤ e.count j, (Z j ω).2 c ≠ decide (π ω ∈ e.limit c)} ≤ (2⁻¹ : ℝ≥0∞) ^ j) ∧
    ∀ j, y.primary.law {ω | ∃ c ≤ e.count j, (Z j ω).2 c = true ∧ (Z j ω).1 ∉ e.stage c (r j)} ≤ (2⁻¹ : ℝ≥0∞) ^ j

/-- Two lists of events in one. -/
def Events.join {Ω : Type} (e f : Events Ω) : Events Ω where
  stage c := if c % 2 = 0 then e.stage (c / 2) else f.stage (c / 2)
  limit c := if c % 2 = 0 then e.limit (c / 2) else f.limit (c / 2)
  count j := 2 * max (e.count j) (f.count j) + 1

theorem Events.Valid.join {Ω : Type} [MeasurableSpace Ω] {e f : Events Ω} {x : RawSurfaceData Ω}
    (he : e.Valid x) (hf : f.Valid x) : (e.join f).Valid x := by
  intro c
  by_cases h : c % 2 = 0
  · simpa [Events.join, h] using he (c / 2)
  · simpa [Events.join, h] using hf (c / 2)

/-- Pass to a list of events contained in another one. -/
theorem Follows.sub {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : Follows x f y r) (φ : ℕ → ℕ)
    (hs : ∀ c, f.stage (φ c) = e.stage c) (hl : ∀ c, f.limit (φ c) = e.limit c)
    (hc : ∀ j, ∀ c ≤ e.count j, φ c ≤ f.count j) : Follows x e y r := by
  obtain ⟨h1, h2, h3, π, Z, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hφ : Measurable fun p : RawStage × Bits => (p.1, fun c => p.2 (φ c)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun c => (measurable_pi_apply (φ c)).comp measurable_snd)
  refine ⟨h1, h2, h3, π, fun j ω => ((Z j ω).1, fun c => (Z j ω).2 (φ c)), a1, a2, a3, fun j =>
    ⟨(a4 j).1, hφ.comp (a4 j).2.1, ?_, ?_⟩, a5, fun j => ?_, fun j => ?_⟩
  · have := hφ.comp (a4 j).2.2.1
    change Measurable fun ω => (rawStage x (r j) ω, fun c => decide (ω ∈ e.limit c))
    simpa only [Function.comp_def, stageRead, hl] using this
  · have := congrArg (Measure.map fun p : RawStage × Bits => (p.1, fun c => p.2 (φ c))) (a4 j).2.2.2
    rw [Measure.map_map hφ (a4 j).2.1, Measure.map_map hφ (a4 j).2.2.1] at this
    change _ = x.primary.law.map fun ω => (rawStage x (r j) ω, fun c => decide (ω ∈ e.limit c))
    simpa only [Function.comp_def, stageRead, hl] using this
  · refine (measure_mono ?_).trans (a6 j)
    rintro ω ⟨c, h4, h5⟩
    exact ⟨φ c, hc j c h4, by rwa [hl]⟩
  · refine (measure_mono ?_).trans (a7 j)
    rintro ω ⟨c, h4, h5, h6⟩
    exact ⟨φ c, hc j c h4, h5, by rwa [hs]⟩

theorem Follows.left {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : Follows x (e.join f) y r) :
    Follows x e y r :=
  h.sub (fun c => 2 * c) (fun c => by simp [Events.join]) (fun c => by simp [Events.join])
    fun j c hc => by have := le_max_left (e.count j) (f.count j); simp only [Events.join]; omega

theorem Follows.right {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : Follows x (e.join f) y r) :
    Follows x f y r := by
  have h1 : ∀ c, (2 * c + 1) % 2 = 1 := fun c => by omega
  have h2 : ∀ c, (2 * c + 1) / 2 = c := fun c => by omega
  exact h.sub (fun c => 2 * c + 1) (fun c => by simp [Events.join, h1, h2])
    (fun c => by simp [Events.join, h1, h2])
    fun j c hc => by have := le_max_right (e.count j) (f.count j); simp only [Events.join]; omega

end CriticalFK.P1382
