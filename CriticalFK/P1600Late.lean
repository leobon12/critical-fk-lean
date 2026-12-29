import CriticalFK.P1382Clauses
import CriticalFK.P1382Place

/-! P1600: `P1382.Follows` with the error bounds from some stage on. In a family over one input the first stages of a
member cannot be good for all members at once, so the bound starts at a stage which depends on the member. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 hiding stageRead
open P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- y is a recoupling of x along r, as `P1382.Follows`, but the bounds 2^(-j) hold from some stage N on. -/
def FollowsLate (x : RawSurfaceData Ω) (e : Events Ω) (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  StrictMono r ∧ IsProbabilityMeasure y.primary.law ∧ y.primary.scale = x.primary.scale ∘ r ∧
  ∃ (π : Ω' → Ω) (Z : ℕ → Ω' → RawStage × Bits) (N : ℕ),
    (Measurable π ∧ Function.Surjective π ∧ ∀ A, y.primary.law (π ⁻¹' A) = x.primary.law A) ∧
    y.primary.law.map π = x.primary.law ∧
    (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
      y.height ω = x.height (π ω)) ∧
    (∀ j, Measurable (y.primary.finite j) ∧ Measurable (Z j) ∧ Measurable (stageRead x e (r j)) ∧
      y.primary.law.map (Z j) = x.primary.law.map (stageRead x e (r j))) ∧
    (∀ᵐ ω ∂y.primary.law, ∀ j, (Z j ω).1.1 = y.primary.finite j ω ∧
      (Z j ω).1.2.1 = (rawStage y j ω).2.1) ∧
    (∀ j, N ≤ j → y.primary.law {ω | ∃ c ≤ e.count j, (Z j ω).2 c ≠ decide (π ω ∈ e.limit c)} ≤ (2⁻¹ : ℝ≥0∞) ^ j) ∧
    ∀ j, N ≤ j →
      y.primary.law {ω | ∃ c ≤ e.count j, (Z j ω).2 c = true ∧ (Z j ω).1 ∉ e.stage c (r j)} ≤ (2⁻¹ : ℝ≥0∞) ^ j

theorem late_of_follows {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) : FollowsLate x e y r := by
  obtain ⟨h1, h2, h3, π, Z, a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨h1, h2, h3, π, Z, 0, a1, a2, a3, a4, a5, fun j _ => a6 j, fun j _ => a7 j⟩

theorem FollowsLate.sub {x : RawSurfaceData Ω}
    {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : FollowsLate x f y r) (φ : ℕ → ℕ)
    (hs : ∀ c, f.stage (φ c) = e.stage c) (hl : ∀ c, f.limit (φ c) = e.limit c)
    (hc : ∀ j, ∀ c ≤ e.count j, φ c ≤ f.count j) : FollowsLate x e y r := by
  obtain ⟨h1, h2, h3, π, Z, N, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hφ : Measurable fun p : RawStage × Bits => (p.1, fun c => p.2 (φ c)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun c => (measurable_pi_apply (φ c)).comp measurable_snd)
  refine ⟨h1, h2, h3, π, fun j ω => ((Z j ω).1, fun c => (Z j ω).2 (φ c)), N, a1, a2, a3, fun j =>
    ⟨(a4 j).1, hφ.comp (a4 j).2.1, ?_, ?_⟩, a5, fun j hj => ?_, fun j hj => ?_⟩
  · have := hφ.comp (a4 j).2.2.1
    change Measurable fun ω => (rawStage x (r j) ω, fun c => decide (ω ∈ e.limit c))
    simpa only [Function.comp_def, stageRead, hl] using this
  · have := congrArg (Measure.map fun p : RawStage × Bits => (p.1, fun c => p.2 (φ c))) (a4 j).2.2.2
    rw [Measure.map_map hφ (a4 j).2.1, Measure.map_map hφ (a4 j).2.2.1] at this
    change _ = x.primary.law.map fun ω => (rawStage x (r j) ω, fun c => decide (ω ∈ e.limit c))
    simpa only [Function.comp_def, stageRead, hl] using this
  · refine (measure_mono ?_).trans (a6 j hj)
    rintro ω ⟨c, h4, h5⟩
    exact ⟨φ c, hc j c h4, by rwa [hl]⟩
  · refine (measure_mono ?_).trans (a7 j hj)
    rintro ω ⟨c, h4, h5, h6⟩
    exact ⟨φ c, hc j c h4, h5, by rwa [hs]⟩

theorem FollowsLate.left {x : RawSurfaceData Ω} {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : FollowsLate x (e.join f) y r) : FollowsLate x e y r :=
  h.sub (fun c => 2 * c) (fun c => by simp [Events.join]) (fun c => by simp [Events.join])
    fun j c hc => by have := le_max_left (e.count j) (f.count j); simp only [Events.join]; omega

theorem FollowsLate.right {x : RawSurfaceData Ω} {e f : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : FollowsLate x (e.join f) y r) : FollowsLate x f y r := by
  have h1 : ∀ c, (2 * c + 1) % 2 = 1 := fun c => by omega
  have h2 : ∀ c, (2 * c + 1) / 2 = c := fun c => by omega
  exact h.sub (fun c => 2 * c + 1) (fun c => by simp [Events.join, h1, h2])
    (fun c => by simp [Events.join, h1, h2])
    fun j c hc => by have := le_max_right (e.count j) (f.count j); simp only [Events.join]; omega

/-- The almost sure form, as `P1382.Follows.ae`. -/
theorem FollowsLate.ae {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : FollowsLate x e y r) (hc : ∀ c, ∀ᶠ j in atTop, c ≤ e.count j) :
    ∃ (π : Ω' → Ω) (Z : ℕ → Ω' → RawStage × Bits), Measurable π ∧ y.primary.law.map π = x.primary.law ∧
      (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
        y.height ω = x.height (π ω)) ∧
      (∀ j, Measurable (Z j) ∧ Measurable (stageRead x e (r j)) ∧
        y.primary.law.map (Z j) = x.primary.law.map (stageRead x e (r j))) ∧
      ∀ᵐ ω ∂y.primary.law, (∀ j, (Z j ω).1.1 = y.primary.finite j ω ∧
          (Z j ω).1.2.1 = (rawStage y j ω).2.1) ∧
        ∀ c, ∀ᶠ j in atTop, (Z j ω).2 c = decide (π ω ∈ e.limit c) ∧
          (π ω ∈ e.limit c → (Z j ω).1 ∈ e.stage c (r j)) := by
  obtain ⟨-, -, -, π, Z, N, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hsum : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + N) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right j N))
    rw [ENNReal.tsum_geometric]; norm_num
  refine ⟨π, Z, a1.1, a2, a3, fun j => ⟨(a4 j).2.1, (a4 j).2.2.1, (a4 j).2.2.2⟩, ?_⟩
  have b1 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun j => a6 (j + N) (Nat.le_add_left _ _)))
  have b2 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun j => a7 (j + N) (Nat.le_add_left _ _)))
  filter_upwards [a5, b1, b2] with ω h1 h2 h3
  refine ⟨h1, fun c => ?_⟩
  have h2' : ∀ᶠ j in atTop, ω ∉ {ω | ∃ c ≤ e.count j, (Z j ω).2 c ≠ decide (π ω ∈ e.limit c)} := by
    rw [← map_add_atTop_eq_nat N]; exact h2
  have h3' : ∀ᶠ j in atTop, ω ∉ {ω | ∃ c ≤ e.count j, (Z j ω).2 c = true ∧ (Z j ω).1 ∉ e.stage c (r j)} := by
    rw [← map_add_atTop_eq_nat N]; exact h3
  filter_upwards [h2', h3', hc c] with j h4 h5 h6
  simp only [not_exists, not_and, not_not] at h4 h5
  exact ⟨h4 c h6, fun h7 => h5 c h6 (by rw [h4 c h6]; simpa using h7)⟩

/-- A late recoupling follows the empty list of events in the old sense, so the clauses on the limit and on one finite
law need no new proof. -/
def noEvents (Ω : Type) : Events Ω := ⟨fun _ _ => univ, fun _ => univ, fun _ => 0⟩

theorem FollowsLate.plain {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : FollowsLate x e y r) : Follows x (noEvents Ω) y r := by
  obtain ⟨h1, h2, h3, π, Z, N, a1, a2, a3, a4, a5, -, -⟩ := h
  have hφ : Measurable fun p : RawStage × Bits => (p.1, fun _ : ℕ => true) := measurable_fst.prodMk measurable_const
  have e0 : ∀ i, stageRead x (noEvents Ω) i = (fun p : RawStage × Bits => (p.1, fun _ : ℕ => true)) ∘ stageRead x e i :=
    fun i => by funext ω; simp [stageRead, noEvents]
  refine ⟨h1, h2, h3, π, fun j ω => ((Z j ω).1, fun _ => true), a1, a2, a3, fun j =>
    ⟨(a4 j).1, hφ.comp (a4 j).2.1, ?_, ?_⟩, a5, fun j => ?_, fun j => ?_⟩
  · rw [e0]; exact hφ.comp (a4 j).2.2.1
  · rw [e0, ← Measure.map_map hφ (a4 j).2.2.1, ← (a4 j).2.2.2, Measure.map_map hφ (a4 j).2.1]; rfl
  · simp [noEvents]
  · simp [noEvents]

end CriticalFK.P1600
