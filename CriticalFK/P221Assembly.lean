import CriticalFK.P221Shields
import CriticalFK.P221PatternAssembly

/-! Logical and empty-observation assembly, without assuming the crossing
claim in a purported proof of that claim. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem finiteCallerPatterns_empty (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (U : Window) : FiniteCallerPatterns d J roots ∅ U := by
  refine ⟨⊥, empty_subset _, ?_, fun _ => [], ?_, [], ?_⟩
  · simp [points]
  · exact ⟨[], by simp, by simp, by simp⟩
  · intro s C hC hcross
    exact False.elim (by simpa [CrossingCaller, points] using hcross.1)

/-- L6.10 supplies the entire additional conjunct of P6.11. Thus the two
remaining targets have precisely the same missing finite-pattern content. -/
theorem P6_11_iff_crossing_of (h : S11.L6_10) : S11.P6_11 ↔ S11.P6_11_crossing := by
  constructor
  · intro hp d hd K U p q hb κ hκ
    filter_upwards [hp d hd K U p q hb κ hκ] with x hx
    filter_upwards [hx] with J hJ
    exact fun roots hr => (hJ roots hr).1
  · intro hp d hd K U p q hb κ hκ
    filter_upwards [hp d hd K U p q hb κ hκ,
      internal_or_shield_of h d hd K U p q hb κ hκ] with x hx hy
    filter_upwards [hx, hy] with J hJ hI
    exact fun roots hr => ⟨hJ roots hr, hI roots hr⟩

/-- A finite range over the eligible caller/copy subtype yields the exact
list formulation, including the empty family. -/
theorem finiteCallerPatterns_of_finite_range
    (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (K : Set ℂ) (U V : Window) (hKV : K ⊆ points V)
    (hVU : closure (points V) ⊆ points U)
    (origins : ℕ → DepthOrigins) (ho : ValidDepthOrigins K U origins)
    (hf : (range (fun t : {t : ℕ × UnroutedCaller //
      CanonicalCaller d (J t.1) (roots t.1) t.2 ∧
      CrossingCaller t.2 (points V) (points U)} =>
        restrictCaller t.val.2 V (origins t.val.1))).Finite) :
    FiniteCallerPatterns d J roots K U := by
  refine ⟨V, hKV, hVU, origins, ho, hf.toFinset.toList, ?_⟩
  intro s C hc hx
  apply Finset.mem_toList.mpr
  apply hf.mem_toFinset.mpr
  exact ⟨⟨(s, C), hc, hx⟩, rfl⟩

end CriticalFK.P221
