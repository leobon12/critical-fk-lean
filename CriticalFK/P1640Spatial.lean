import CriticalFK.P1640Shift
import CriticalFK.I01DefsRawSurface

/-! P1640: the spatial comparison when finitely many stages are changed and the unit is changed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open I01

/-- Witnesses for finitely many changed stages. -/
theorem lift {A : Type*} {B : A → Type*} (E : ∀ a, B a → Prop) {s s' : ℕ → A} (e : ∀ n, B (s' n)) (he : ∀ n, E _ (e n))
    (hs : ∀ n, ∃ b, E (s n) b) (hev : ∀ᶠ n in atTop, s n = s' n) :
    ∃ e' : ∀ n, B (s n), (∀ n, E _ (e' n)) ∧ ∀ᶠ n in atTop, (⟨s n, e' n⟩ : Sigma B) = ⟨s' n, e n⟩ := by
  have key : ∀ n, ∃ b : B (s n), E _ b ∧ (s n = s' n → (⟨s n, b⟩ : Sigma B) = ⟨s' n, e n⟩) := by
    intro n
    by_cases h : s n = s' n
    · have aux : ∀ {a a' : A} (h : a = a') (b : B a'), E a' b → ∃ b' : B a, E a b' ∧ (a = a' → (⟨a, b'⟩ : Sigma B) = ⟨a', b⟩) := by
        rintro a _ rfl b hb; exact ⟨b, hb, fun _ => rfl⟩
      exact aux h (e n) (he n)
    · obtain ⟨b, hb⟩ := hs n
      exact ⟨b, hb, fun h' => absurd h' h⟩
  choose e' h1 h2 using key
  exact ⟨e', h1, hev.mono h2⟩

/-- The marked map of a sample. -/
def marked (z : PalmSample) : S09.FiniteMarked := ⟨⟨ST4.size z.1, z.2.1.1⟩, ((markedLoop z).loop, false)⟩

/-- Parametrizations of all interfaces and of the central loop. -/
abbrev Curves (z : PalmSample) := (S09.SourceLoop (marked z).1 → ST3.ParametrizedLoop) × ST3.ParametrizedLoop

/-- What the comparison asks for at every stage. -/
def Fine (z : PalmSample) (H : S09.Source (marked z).1 ≃ₜ ST3.Sphere) (c : Curves z) : Prop :=
  S09.PositivePlacement (marked z).1 H ∧ IsFiniteMeasure (S09.placedArea (marked z).1 H) ∧
  (∀ i, Function.Injective (c.1 i) ∧ Set.range (c.1 i) = H '' ST1.interfaceTrace
      (ST1.representative (marked z).1.2.1).1.val (ST1.representative (marked z).1.2.1).2 i) ∧
  Function.Injective c.2 ∧ Set.range c.2 = H '' ST1.interfaceTrace
      (ST1.representative (marked z).1.2.1).1.val (ST1.representative (marked z).1.2.1).2 (marked z).2.1

/-- A stage at which the clauses for every stage hold. -/
def FineStage (s : Stage) : Prop := ∃ c, Fine s.1 s.2 c

variable {Ω : Type} [MeasurableSpace Ω]

theorem fine_of_spatial {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω) (j : ℕ) :
    FineStage ⟨x.primary.finite j ω, x.primary.placement ω j⟩ := by
  obtain ⟨h1, -, ⟨h3, -⟩, ⟨η, h4, -⟩, -, ⟨θ, h6, -⟩, -⟩ := h
  exact ⟨(η j, θ j), h1 j, h3 j, h4 j, h6 j⟩

/-- **The spatial comparison after the change.** -/
theorem spatial_change {x z : RawSurfaceData Ω} {ω : Ω} (S : Shift x.primary z.primary ω) (hs : z.sphere ω = x.sphere ω)
    (hh : z.height ω = x.height ω) (hz : ∀ j, FineStage ⟨z.primary.finite j ω, z.primary.placement ω j⟩)
    (h : x.SpatialComparison ω) : z.SpatialComparison ω := by
  obtain ⟨h1, h2, h3, ⟨η, h4, h4'⟩, h5, ⟨θ, h6, h6'⟩, ⟨H, θ', a, b, c, ⟨η', d, d'⟩, e, f, g, i, k, l⟩, h9⟩ := h
  -- the row of the placement
  obtain ⟨u, u1, u2⟩ := lift (A := Stage) (B := fun s => Curves s.1) (fun s c => Fine s.1 s.2 c)
    (s := fun j => ⟨z.primary.finite j ω, z.primary.placement ω j⟩) (s' := fun j => ⟨x.primary.finite j ω, x.primary.placement ω j⟩)
    (fun j => (η j, θ j)) (fun j => ⟨h1 j, h3.1 j, h4 j, h6 j⟩) hz S.stage
  -- the row of the marked comparison
  obtain ⟨w, w1, w2⟩ := lift (A := PalmSample) (B := fun z => (S09.Source (marked z).1 ≃ₜ ST3.Sphere) × Curves z) (fun z c => Fine z c.1 c.2)
    (s := fun j => z.primary.finite j ω) (s' := fun j => x.primary.finite j ω) (fun j => (H j, η' j, θ' j))
    (fun j => ⟨a j, c.1 j, d j, e j⟩) (fun j => by obtain ⟨c, hc⟩ := hz j; exact ⟨(z.primary.placement ω j, c), hc⟩) S.finite
  have tu : ∀ C : (Σ s : Stage, Curves s.1) → Prop, (∀ᶠ j in atTop, C ⟨⟨x.primary.finite j ω, x.primary.placement ω j⟩, (η j, θ j)⟩) →
      ∀ᶠ j in atTop, C ⟨⟨z.primary.finite j ω, z.primary.placement ω j⟩, u j⟩ := fun C h => by
    filter_upwards [h, u2] with j h e; rw [e]; exact h
  have tw : ∀ C : (Σ z : PalmSample, (S09.Source (marked z).1 ≃ₜ ST3.Sphere) × Curves z) → Prop,
      (∀ᶠ j in atTop, C ⟨x.primary.finite j ω, (H j, η' j, θ' j)⟩) → ∀ᶠ j in atTop, C ⟨z.primary.finite j ω, w j⟩ := fun C h => by
    filter_upwards [h, w2] with j h e; rw [e]; exact h
  have lu : ∀ {E : Type} [TopologicalSpace E] {L : E} (F : (Σ s : Stage, Curves s.1) → E),
      Tendsto (fun j => F ⟨⟨x.primary.finite j ω, x.primary.placement ω j⟩, (η j, θ j)⟩) atTop (𝓝 L) →
      Tendsto (fun j => F ⟨⟨z.primary.finite j ω, z.primary.placement ω j⟩, u j⟩) atTop (𝓝 L) := fun F h =>
    h.congr' (u2.mono fun j e => congrArg F e.symm)
  have lw : ∀ {E : Type} [TopologicalSpace E] {L : E} (F : (Σ z : PalmSample, (S09.Source (marked z).1 ≃ₜ ST3.Sphere) × Curves z) → E),
      Tendsto (fun j => F ⟨x.primary.finite j ω, (H j, η' j, θ' j)⟩) atTop (𝓝 L) →
      Tendsto (fun j => F ⟨z.primary.finite j ω, w j⟩) atTop (𝓝 L) := fun F h => h.congr' (w2.mono fun j e => congrArg F e.symm)
  unfold RawSurfaceData.SpatialComparison
  rw [hs, hh]
  refine ⟨fun j => (u1 j).1, fun ε hε => tu (fun s => ∀ t : ST1.Flag (marked s.1.1).1.1, ∀ p q : ST1.Triangle,
      ST3.rho (s.1.2 (ST1.flagInclusion _ t p)) (s.1.2 (ST1.flagInclusion _ t q)) < ε) (h2 ε hε),
    ⟨fun j => (u1 j).2.1, h3.2.1, fun φ hφ hb => lu (fun s => ∫ y, φ y ∂S09.placedArea (marked s.1.1).1 s.1.2) (h3.2.2 φ hφ hb)⟩,
    ⟨fun j => (u j).1, fun j => (u1 j).2.2.1, fun ε hε => tu (fun s => ∃ (A : Set (S09.SourceLoop (marked s.1.1).1))
      (B : Set (ST3.Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B), (∀ i : A,
          ST3.dLoop (ST3.loopOf (s.2.1 i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative (marked s.1.1).1.2.1) i.val : ℝ) /
            S03.B (marked s.1.1).1.1 - S09.intrinsicLength (x.sphere ω).1.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative (marked s.1.1).1.2.1) i.val : ℝ) /
            S03.B (marked s.1.1).1.1 - S09.intrinsicLength (x.sphere ω).1.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf (s.2.1 i)).diameter ≤ ε) ∧ (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)) (h4' ε hε)⟩,
    fun i => lu (fun s => s.1.2 (s.1.1.2.1.1.2.val i)) (h5 i),
    ⟨fun j => (u j).2, fun j => (u1 j).2.2.2, lu (fun s => ST3.dLoop (ST3.loopOf s.2.2) (x.sphere ω).2.1) h6'⟩,
    ⟨fun j => (w j).1, fun j => (w j).2.2, fun j => (w1 j).1, fun ε hε => tw (fun s => ∀ t : ST1.Flag (marked s.1).1.1, ∀ p q : ST1.Triangle,
      ST3.rho (s.2.1 (ST1.flagInclusion _ t p)) (s.2.1 (ST1.flagInclusion _ t q)) < ε) (b ε hε),
      ⟨fun j => (w1 j).2.1, c.2.1, fun φ hφ hb => lw (fun s => ∫ y, φ y ∂S09.placedArea (marked s.1).1 s.2.1) (c.2.2 φ hφ hb)⟩,
      ⟨fun j => (w j).2.1, fun j => (w1 j).2.2.1, fun ε hε => tw (fun s => ∃ (A : Set (S09.SourceLoop (marked s.1).1))
        (B : Set (ST3.Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B), (∀ i : A,
          ST3.dLoop (ST3.loopOf (s.2.2.1 i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative (marked s.1).1.2.1) i.val : ℝ) /
            S03.B (marked s.1).1.1 - S09.intrinsicLength (x.sphere ω).1.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative (marked s.1).1.2.1) i.val : ℝ) /
            S03.B (marked s.1).1.1 - S09.intrinsicLength (x.sphere ω).1.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf (s.2.2.1 i)).diameter ≤ ε) ∧ (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)) (d' ε hε)⟩,
      fun j => (w1 j).2.2.2, lw (fun s => ST3.dLoop (ST3.loopOf s.2.2.2) (x.sphere ω).2.1) f,
      fun side => lw (fun s => (S09.placedArea (marked s.1).1 s.2.1 (S08.sideDomain (ST3.loopOf s.2.2.2) side)).toReal) (g side),
      fun i' => lw (fun s => s.2.1 ((marked s.1).1.2.2.val i')) (i i'),
      fun flip => lw (fun s => S09.markedFillingArea (marked s.1) (if flip then !(marked s.1).2.2 else (marked s.1).2.2)) (k flip),
      lw (fun s => (S09.markedDegree (marked s.1) : ℝ) / S03.B (marked s.1).1.1) l⟩, ?_⟩
  have h := (ratio_area S.scale S.ratio).mul h9
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [S.finite, S.units one_lt_two] with j e ⟨a1, _⟩
  have := pairAreaUnit_pos (Real.log_pos a1) (by linarith)
  rw [e]; field_simp

end CriticalFK.P1640
