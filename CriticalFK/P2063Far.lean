import CriticalFK.P2063Linked

/-! P2063: a disk with small flags whose rim lies near the circle `ψ (sphere 0 1)`, and one point of which lies well inside, contains everything well
inside: the points outside stay away from the inner part (`far_of_rim`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P2063
open I01 S03 P1491

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {K : ∀ n, EmbeddedDisk (M n)} {g : ∀ n, ST1.FlagSphere (M n).1.val ≃ₜ ST1.Sphere} {ψ : ℂ → ST1.Sphere}

theorem far_of_rim (hc : ContinuousOn ψ (closedBall 0 1)) (hi : InjOn ψ (closedBall 0 1)) (ho : ∀ r ≤ 1, IsOpen (ψ '' ball 0 r))
    (hK : ∀ᶠ n in atTop, P506.DiskGeometry (K n)) (h0 : ∀ᶠ n in atTop, 0 < (K n).filling.1)
    (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ∀ a ∈ flagRange (M n) t, ∀ b ∈ flagRange (M n) t, dist (g n a) (g n b) < ε)
    (hrim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i < (K n).filling.1, ∀ p ∈ (K n).slotTrace i, ∃ u ∈ sphere (0:ℂ) 1, dist (g n p) (ψ u) < ε)
    {r₀ : ℝ} (hr₀ : r₀ < 1) (hhit : ∀ᶠ n in atTop, ∃ p ∈ (K n).cell, g n p ∈ ψ '' closedBall 0 r₀) :
    ∀ r < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p, p ∉ (K n).cell → ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (g n p) (ψ u) := by
  intro r hr
  obtain ⟨r', h1, h2⟩ := exists_between (max_lt hr hr₀)
  have hsub : closedBall (0:ℂ) r' ⊆ closedBall 0 1 := closedBall_subset_closedBall h2.le
  have hB : IsCompact (ψ '' closedBall 0 r') := (isCompact_closedBall _ _).image_of_continuousOn (hc.mono hsub)
  have hC : IsClosed (ψ '' sphere 0 1) := ((isCompact_sphere _ _).image_of_continuousOn (hc.mono sphere_subset_closedBall)).isClosed
  have hdis : Disjoint (ψ '' closedBall 0 r') (ψ '' sphere 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    rw [hi (sphere_subset_closedBall hv) (hsub hu) e] at hv
    rw [mem_closedBall] at hu; rw [mem_sphere] at hv; linarith
  obtain ⟨δ₁, hδ₁, h3⟩ := Metric.exists_pos_forall_lt_edist hB hC hdis
  have h3' : ∀ x ∈ ψ '' closedBall 0 r', ∀ y ∈ ψ '' sphere 0 1, (δ₁ : ℝ) < dist x y := fun x hx y hy => by
    have := h3 x hx y hy
    rw [edist_nndist] at this
    exact_mod_cast this
  have hr'c : closedBall (0:ℂ) r ⊆ ball 0 r' := closedBall_subset_ball ((le_max_left _ _).trans_lt h1)
  have hA : IsCompact (ψ '' closedBall 0 r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hc.mono ((hr'c.trans ball_subset_closedBall).trans hsub))
  obtain ⟨δ₂, hδ₂, h4⟩ := hA.exists_thickening_subset_open (ho r' h2.le) (image_mono hr'c)
  refine ⟨δ₂, hδ₂, ?_⟩
  have hδ₁' : (0:ℝ) < δ₁ := by exact_mod_cast hδ₁
  filter_upwards [hK, h0, hm (δ₁/2) (half_pos hδ₁'), hrim (δ₁/2) (half_pos hδ₁'), hhit] with n k1 k2 k3 k4 ⟨p, hp, hpB⟩ p' hp' u hu
  have hpB' : p ∈ g n ⁻¹' (ψ '' closedBall 0 r') :=
    image_mono (closedBall_subset_closedBall ((le_max_right _ _).trans h1.le)) hpB
  have hBc : IsPreconnected (g n ⁻¹' (ψ '' closedBall 0 r')) := by
    have := (((convex_closedBall (0:ℂ) r').isPreconnected.image _ (hc.mono hsub))).image _ (g n).symm.continuous.continuousOn
    rwa [(g n).image_symm] at this
  obtain ⟨S, s1, -, -, s2, s3⟩ := star k1 hBc hp hpB'
  have hcell : g n ⁻¹' (ψ '' closedBall 0 r') ⊆ (K n).cell := by
    rcases s3 with ⟨a, ha, har⟩ | h
    · exfalso
      obtain ⟨i, hi', hai⟩ := rim_slot k2 har
      obtain ⟨v, hv, hd⟩ := k4 i hi' a hai
      have key : ∃ b ∈ g n ⁻¹' (ψ '' closedBall 0 r'), dist (g n b) (g n a) < δ₁/2 := by
        rcases s2 a ha with rfl | ⟨t, hat, b, hbt, hb⟩
        · exact ⟨a, hpB', by rw [dist_self]; positivity⟩
        · exact ⟨b, hb, k3 t b hbt a hat⟩
      obtain ⟨b, hb, hd'⟩ := key
      linarith [h3' _ hb _ (mem_image_of_mem ψ hv), dist_triangle (g n b) (g n a) (ψ v)]
    · exact h.trans s1
  by_contra hlt
  have : g n p' ∈ thickening δ₂ (ψ '' closedBall 0 r) := mem_thickening_iff.2 ⟨_, mem_image_of_mem ψ hu, not_le.1 hlt⟩
  exact hp' (hcell (image_mono ball_subset_closedBall (h4 this)))
end CriticalFK.P2063
#print axioms CriticalFK.P2063.far_of_rim
