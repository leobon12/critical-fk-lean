import CriticalFK.P1317Cells

/-! P1317: the union comparison reduced to three independent analytic estimates.
The common-radius probability argument and assembly are proved in `P1317Average`
and `P1317Core`; no gap assumes any other gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1317
open S10 P801 P1018 P1065 P1246

/-- CHILD ERROR ENVELOPE. Use `selectedCell` and `selectedHeight` (P1317Cells),
whose child-measurability and identification with a physical cell and its height
are proved by `selectedCell_measurable`, `selectedCell_eq`, `selectedHeight_measurable`,
and `selectedHeight_eq`. In chart `(k,m)` repeat `P1209.nested` with own record
`child` and finer record `𝒰`; `P1187.side_bound` gives `kap t t⁻¹ * weight j`.
Use `Lib.N21_2.greenCov_clopen_inter` for the union versus the chosen component.
The envelope is shared by all slots naming this component. -/
def Gap1 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) (𝒰 : MeasurableSpace d.Ω)
  (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ),
  IsMeeting d P ℛ g v → IsUnion d P ℛ 𝒰 g' v' → ∀ i k m,
    ∃ F : ℕ → ℕ → d.Ω → ℝ≥0∞,
      @Envelope d.Ω d.mΩ P F ∧ ChildControl d P v' i k m F

/-- OTHER-SIDE ENVELOPE AND BOUNDARY REMAINDER. Compare `𝒰` with `ℛ` on windows
`O = childOpen ⊓ V` and `A = U ⊓ V`. Apply `P1187.side_one` and `P25.fub` with
the `ℛ`-measurable weight `P25.W` of `V`. The loss against `A` is bounded by the loss
against `V` (`Lib.N30_5FinMkCov.green_mono`), so this dominates the error of `v'-v`.
The bounded harmonic `v` tends to `e` at all of `∂V`: use the trace clause of
`MeetingBounds`, `P1188.point_limit`/`P1133.local_vanish`, and `K ⊆ U`. Its normalized
weighted error vanishes. The square triangle inequality gives the factor 2. -/
def Gap2 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) (𝒰 : MeasurableSpace d.Ω)
  (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ),
  IsMeeting d P ℛ g v → MeetingBounds d P g v → IsUnion d P ℛ 𝒰 g' v' → ∀ i k m,
    ∃ F : ℕ → ℕ → d.Ω → ℝ≥0∞,
      @Envelope d.Ω d.mΩ P F ∧ OtherControl d P v' i k m F

/-- POLE BOUND. On each rationally selected child component compare the child and
union records on bumps near the coordinate pole, as in `P1249.ae_liminf` and
`P1249.side_bdd` (files `P1249Near`, `P1249Loss`, `P1249Max`). `P1317Cells` supplies
the measurable component and its constant recorded height.
`P1249.loss_le` bounds the local loss; Fubini/Fatou followed by
`P1249.bdd_near` removes the harmonic singularity. Countably many components and
charts give all children simultaneously. -/
def Gap3 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) (𝒰 : MeasurableSpace d.Ω)
  (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ),
  IsMeeting d P ℛ g v → IsUnion d P ℛ 𝒰 g' v' →
  ∀ᵐ ω ∂P, ω ∈ d.G → ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u →
    pole ∈ X.side u → pole ∈ (d.other ω).side d.oside →
      ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v' ω y| ≤ B

/-- The exact requested target, assembled from the independent estimates. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1246.Gap2 := by
  intro d P ℛ g v 𝒰 g' v' hm hb hu
  have hs := ae_small (h1 d P ℛ g v 𝒰 g' v' hm hu) (h2 d P ℛ g v 𝒰 g' v' hm hb hu)
  filter_upwards [child_harmonic hm.isBase hu, hm.valid, hs,
    h3 d P ℛ g v 𝒰 g' v' hm hu] with ω hh hv hs hp hG hK n X u hX i hi
  obtain ⟨hvalid, hharm⟩ := hh hG n X u hX
  obtain ⟨k, m, hk⟩ := P1209.exists_index hvalid u
  obtain ⟨k', m', hk'⟩ := P1209.exists_index (hv hG) d.oside
  exact ⟨k, m, k', m', hvalid, hv hG, hk, hk', hi, hharm, hp hG n X u hX,
    hs hG hK n X u i ⟨hX, hi⟩ k m k' m' hk hk'⟩

#print axioms Gap2_plan

end CriticalFK.P1317
