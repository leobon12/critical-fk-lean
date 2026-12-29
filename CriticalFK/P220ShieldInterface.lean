import CriticalFK.P220DepthBounds
import CriticalFK.S11StatementsAssembly

/-! Exact depth formulas for the repaired occupied-slot shield interface. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

def ReachableShieldAt (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (U : Window) (z : ℂ) (V B : Window) (shields : List SharedShield) : Prop :=
  ShieldAt d J roots U z V B shields ∧
    ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤

def E6_4_bounds_repaired : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, ∀ V B shields, ReachableShieldAt d J roots U z V B shields →
    ∀ H ∈ shields, ∀ s, ∀ w : WallPoint,
      w.2 ∈ (H.at s).inside ∩ wallTrace (comparisonWalls (J s)) w.1 →
      let δ := d (comparisonWalls (J s)) (roots s)
      let m := shieldMinimum (comparisonWalls (J s)) δ (H.at s) w
      m ≤ δ w.1 ∧ δ w.1 ≤ m ∧ m < ⊤

def E6_4_repaired : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, ∀ V B shields, ReachableShieldAt d J roots U z V B shields →
    ∀ H ∈ shields, ∀ s, DepthFormula (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s)

theorem reachableShieldAt_of_constructed {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {U : Window} {z : ℂ} {V B : Window} {A : List SharedShield}
    (h : ShieldAt d J roots U z V B A)
    (hf : ∀ H ∈ A, ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ReachableShieldAt d J roots U z V B A := by
  obtain ⟨H, hH⟩ := List.exists_mem_of_ne_nil A h.2.2.2.2.1
  exact ⟨h, hf H hH⟩

theorem depthFormula_of_reachableShieldAt {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {U : Window} {z : ℂ}
    {V B : Window} {A : List SharedShield}
    (h : ReachableShieldAt d J roots U z V B A) {H : SharedShield} (hH : H ∈ A)
    (s : ℕ) : DepthFormula (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s) :=
  depthFormula_of_reachable hd _ _ _
    ((h.1.2.2.2.2.2.1 H hH).2.1.1 s)
    (h.1.2.2.2.2.2.2.2.1 H hH s) (h.2 s)

theorem E6_4_bounds_repaired_of : E6_4_bounds_repaired := by
  intro d hd K U p q hb κ hκ
  filter_upwards [] with x
  filter_upwards [] with J
  intro roots hr z hz V B A h H hH s w hw
  have he := depthFormula_of_reachableShieldAt hd h hH s w hw
  exact ⟨he.1.ge, he.1.le, he.2⟩

theorem E6_4_repaired_of : E6_4_repaired := by
  intro d hd K U p q hb κ hκ
  filter_upwards [] with x
  filter_upwards [] with J
  intro roots hr z hz V B A h H hH s
  exact depthFormula_of_reachableShieldAt hd h hH s

/-- The equality part of the original display needs no probabilistic input.
Only its finiteness clause requires an additional reachability argument. -/
theorem shieldAt_depth_equality {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {U : Window} {z : ℂ}
    {V B : Window} {A : List SharedShield} (h : ShieldAt d J roots U z V B A)
    {H : SharedShield} (hH : H ∈ A) (s : ℕ) (w : WallPoint)
    (hw : w.2 ∈ (H.at s).inside ∩ wallTrace (comparisonWalls (J s)) w.1) :
    d (comparisonWalls (J s)) (roots s) w.1 =
      shieldMinimum (comparisonWalls (J s))
        (d (comparisonWalls (J s)) (roots s)) (H.at s) w :=
  depth_eq_shieldMinimum hd _ _ _ ((h.2.2.2.2.2.1 H hH).2.1.1 s)
    (h.2.2.2.2.2.2.2.1 H hH s) w hw

/-- The finite-depth clause is retained in the repaired `ShieldAt`. -/
theorem depthFormula_of_shieldAt {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {U : Window} {z : ℂ}
    {V B : Window} {A : List SharedShield} (h : ShieldAt d J roots U z V B A)
    {H : SharedShield} (hH : H ∈ A) (s : ℕ) :
    DepthFormula (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s) :=
  depthFormula_of_reachableShieldAt hd ⟨h, h.2.2.2.2.2.2.2.2⟩ hH s

theorem E6_4_bounds_of : S11.E6_4_bounds := by
  intro d hd K U p q hb κ hκ
  filter_upwards [] with x
  filter_upwards [] with J
  intro roots hr z hz V B A h H hH s w hw
  have he := depthFormula_of_shieldAt hd h hH s w hw
  exact ⟨he.1.ge, he.1.le, he.2⟩

theorem E6_4_of : S11.E6_4 := by
  intro d hd K U p q hb κ hκ
  filter_upwards [] with x
  filter_upwards [] with J
  intro roots hr z hz V B A h H hH s
  exact depthFormula_of_shieldAt hd h hH s

/-- Assemble the full original conclusion, retaining reachability from the
construction. No assumption of E6.4 is needed for this assembly. -/
theorem L6_10_of (hS : S11.L6_10_shields_repaired)
    (hR : S11.L6_10_relative) : S11.L6_10 := by
  intro d hd K U p q hb κ hκ
  filter_upwards [hS d hd K U p q hb κ hκ, hR d hd K U p q hb κ hκ] with x hx hy
  filter_upwards [hx, hy] with J hJ hR
  intro roots hr z hz
  rcases hJ roots hr z hz with hi | ⟨V, B, A, hg, hf⟩
  · exact Or.inl hi
  · refine Or.inr ⟨V, B, A, hg, fun H hH => ⟨hR roots hr z hz V B A hg H hH, ?_⟩⟩
    exact depthFormula_of_reachableShieldAt hd
      (reachableShieldAt_of_constructed hg hf) hH

end CriticalFK.P220
