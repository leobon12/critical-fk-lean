import CriticalFK.P1625Defs
import CriticalFK.P1625Reading
import CriticalFK.P2046Defs

/-! P2142: from places to points. If the places of a sequence of sets, read through a homeomorphism of the sphere, avoid everything outside a closed
ball (`P2046.Within`), then for large j all points of the sets are near the preimage of this ball. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2142
open I01

/-- Points of a sequence of sets which stay away from K have a limit point outside of K. -/
theorem near_limit {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (h : spatialUpperLimit A ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε := by
  by_contra hne
  obtain ⟨V, hV, hV'⟩ : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧ ∀ᶠ j in (V : Filter ℕ), ¬ ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε := by
    have h1 : ∃ᶠ j in atTop, ¬ ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε := not_eventually.1 hne
    have := frequently_mem_iff_neBot.1 h1
    refine ⟨@Ultrafilter.of _ (atTop ⊓ 𝓟 {j | ¬ ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε}) this, (@Ultrafilter.of_le _ _ this).trans inf_le_left, ?_⟩
    exact (@Ultrafilter.of_le _ _ this).trans inf_le_right (mem_principal_self _)
  have hc : ∀ j, ∃ p, (¬ ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε) → p ∈ A j ∧ ∀ q ∈ K, ε ≤ dist p q := by
    intro j
    by_cases h1 : ∀ p ∈ A j, ∃ q ∈ K, dist p q < ε
    · exact ⟨OnePoint.infty, fun h => absurd h1 h⟩
    · push Not at h1
      obtain ⟨p, hp, h2⟩ := h1
      exact ⟨p, fun _ => ⟨hp, h2⟩⟩
  choose p hp using hc
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (V.map p) (by simp)
  have hq : Tendsto p V (𝓝 q) := hq
  have hq1 : q ∈ spatialUpperLimit A := by
    refine mem_iInter.2 fun k => mem_closure_of_tendsto hq ?_
    filter_upwards [hV', hV (eventually_ge_atTop k)] with j h1 h2
    exact mem_iUnion₂.2 ⟨j, h2, (hp j h1).1⟩
  have h2 := hq.eventually (Metric.ball_mem_nhds q hε)
  obtain ⟨j, h3, h4⟩ := (hV'.and h2).exists
  exact absurd h4 (not_lt.2 ((hp j h3).2 q (h hq1)))

theorem limit_of_within {A : ℕ → Set ST1.Sphere} {W : ST1.Sphere ≃ₜ ST1.Sphere} {w : ℕ → Bool} {B : RationalBall}
    (hw : ∀ i, w i = false → ∀ i', ballUnion i' ⊆ W '' ballUnion i → ¬ (spatialUpperLimit A ∩ ballUnion i').Nonempty)
    (h : P2046.Within w B) : spatialUpperLimit A ⊆ W '' Metric.closedBall (rationalCenter B) B.2.2 := by
  intro q hq
  by_contra hne
  have h1 : W.symm q ∈ (Metric.closedBall (rationalCenter B) (B.2.2 : ℝ))ᶜ := fun h => hne ⟨_, h, W.apply_symm_apply q⟩
  obtain ⟨i, h2, h3⟩ := P1625.ballUnion_basis Metric.isClosed_closedBall.isOpen_compl h1
  have h4 := h i (disjoint_left.2 fun y hy => h3 hy)
  obtain ⟨i', h5, h6⟩ := P1625.ballUnion_basis (W.isOpenMap _ (P1625.ballUnion_open i)) (show q ∈ W '' ballUnion i from ⟨_, h2, W.apply_symm_apply q⟩)
  exact hw i h4 i' h6 ⟨q, hq, h5⟩

end CriticalFK.P2142
#print axioms CriticalFK.P2142.near_limit
#print axioms CriticalFK.P2142.limit_of_within
