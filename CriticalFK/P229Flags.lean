import CriticalFK.P229Late
import CriticalFK.P106Exc

/-! P229: almost every critical branch has a continuous driver and a continuous force point.
Otherwise its trace is the constant fallback, and it has no cut at all. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05

theorem bessel_nonneg (δ : ℝ) : ∀ᵐ w ∂squaredBessel δ, ∀ t, 0 ≤ w t := by
  unfold squaredBessel
  split_ifs with h
  · exact h.choose_spec.2.1.mono fun w hw => hw.2
  · simp

/-- A constant trace cuts nothing. -/
theorem not_late {d : MarkedD} {g : Geometry} (hd : P112.Marks d) (hg : P100.Fair g)
    (h0 : ∀ t, g.full t = 0) : ¬ P230.Late d g := by
  intro hL
  obtain ⟨n, ⟨c, hc, -⟩, -⟩ := hL 0
  obtain ⟨h1, -, -⟩ := P100.raw_iff.1 hc
  have h2 : ∀ s, targetComponent d g s = IGBlueprint.D := by
    intro s
    obtain ⟨⟨z, hz, hU⟩, -⟩ := P112.target_spec hd hg.1 s
    have e : complementAt d g s = IGBlueprint.D := by
      refine Subset.antisymm sdiff_subset fun w hw => ⟨hw, ?_⟩
      rintro ⟨t, -, rfl⟩
      have h3 : parentTrace d g t = parentTrace d g 0 := by
        unfold parentTrace; rw [h0, h0]
      have h4 : ‖parentTrace d g t‖ = 1 := by rw [h3]; exact P112.trace_zero hd hg.1 hg.2
      exact (h4 ▸ (P100.mem_D.1 hw)).false
    rw [hU, e]
    have hz' : z ∈ IGBlueprint.D := by rw [← e]; exact hz
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn hz' Subset.rfl)
  have h5 : birthTime d g (rationalPoint n) = ⊤ := by
    unfold birthTime
    have : IsEmpty {s : ℝ≥0 // rationalPoint n ∉ targetComponent d g s} :=
      ⟨fun s => s.2 (by rw [h2]; exact h1.1)⟩
    exact iInf_of_empty _
  exact (h5 ▸ h1.2.1).false

/-- What is used of the independent branch. -/
structure Flags (g : Geometry) : Prop where
  fair : P100.Fair g
  late : ∀ d, P112.Marks d → P230.Late d g
  driver : Continuous g.driver
  force : Continuous g.force

theorem ae_flags (h1 : S07.P5_3) (h2 : S04.L4_4_limit) (h3 : S44.CritMap_exists) :
    ∀ᵐ g ∂S44.critLaw, Flags g := by
  filter_upwards [ae_late h1 h2 h3, S44.critLaw_steady] with g hL hS
  exact ⟨hL.1, hL.2, hS.1, hS.2⟩

end CriticalFK.P229
