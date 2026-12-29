import CriticalFK.F01ExteriorEnlargement

/-! Geometric exhaustion by conformally parametrized circular exteriors. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

def exteriorRadius (r : ℝ) (m : ℕ) : ℝ := r * ((1 + r) / 2) ^ m

theorem exteriorRadius_zero (r : ℝ) : exteriorRadius r 0 = r := by simp [exteriorRadius]

theorem exteriorRadius_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < exteriorRadius r m := by
  unfold exteriorRadius
  positivity

theorem exteriorRadius_antitone {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Antitone (exteriorRadius r) := by
  apply antitone_nat_of_succ_le
  intro m
  have hp := exteriorRadius_pos hr m
  have he : exteriorRadius r (m + 1) = exteriorRadius r m * ((1 + r) / 2) := by
    simp only [exteriorRadius, pow_succ]
    ring
  rw [he]
  nlinarith

theorem exteriorRadius_le {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (m : ℕ) : exteriorRadius r m ≤ r := by
  simpa only [exteriorRadius_zero] using exteriorRadius_antitone hr hr1 (Nat.zero_le m)

theorem exteriorRadius_sq_lt_succ {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (m : ℕ) :
    exteriorRadius r m ^ 2 < exteriorRadius r (m + 1) := by
  have hp := exteriorRadius_pos hr m
  have hl := exteriorRadius_le hr hr1 m
  have he : exteriorRadius r (m + 1) = exteriorRadius r m * ((1 + r) / 2) := by
    simp only [exteriorRadius, pow_succ]
    ring
  rw [he]
  nlinarith

theorem exteriorRadius_tendsto_zero {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (exteriorRadius r) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => r * ((1 + r) / 2) ^ m) atTop (𝓝 0)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ (1 + r) / 2)
    (by linarith : (1 + r) / 2 < 1)
  simpa only [mul_zero] using hp.const_mul r

variable {X : Type*} [TopologicalSpace X]

theorem iUnion_chartExterior (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (⋃ m, chartExterior c (exteriorRadius r m)) = {c.symm 0}ᶜ := by
  have h0t : (0 : ℂ) ∈ c.target := hct ▸ mem_ball_self one_pos
  have h0s := c.map_target h0t
  ext x
  constructor
  · intro hx hx0
    obtain ⟨m, hx⟩ := mem_iUnion.mp hx
    change x = c.symm 0 at hx0
    subst x
    have hnorm := (mem_chartExterior_of_source c h0s).mp hx
    rw [c.right_inv h0t, norm_zero] at hnorm
    exact (exteriorRadius_pos hr m).not_gt hnorm
  · intro hx
    change x ≠ c.symm 0 at hx
    by_cases hxc : x ∈ c.source
    · have hn : 0 < ‖c x‖ := norm_pos_iff.mpr (fun he => hx (by
        rw [← c.left_inv hxc, he]))
      obtain ⟨m, hm⟩ := ((exteriorRadius_tendsto_zero hr hr1).eventually_lt_const hn).exists
      exact mem_iUnion.mpr ⟨m, (mem_chartExterior_of_source c hxc).mpr hm⟩
    · exact mem_iUnion.mpr ⟨0, chartExterior_contains_outside c _ hxc⟩

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem exists_exterior_exhaustion (S : P.Space ≃ₜ Sph)
    {c : OpenPartialHomeomorph P.Space ℂ} (hc : P.IsHolomorphicChart c)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {q : P.Space} (hq : q ∉ c.source) {G₀ : P.Space → ℂ} (hG₀ : P.ExteriorDiskMap c r q G₀) :
    ∃ G : ℕ → P.Space → ℂ, ∀ m, P.ExteriorDiskMap c (exteriorRadius r m) q (G m) := by
  have hex : ∀ m, ∃ G : P.Space → ℂ, P.ExteriorDiskMap c (exteriorRadius r m) q G := by
    intro m
    induction m with
    | zero => exact ⟨G₀, by simpa only [exteriorRadius_zero] using hG₀⟩
    | succ m ih =>
        obtain ⟨G, hG⟩ := ih
        exact hG.enlarge P S hc hct (exteriorRadius_pos hr m)
          ((exteriorRadius_le hr hr1 m).trans_lt hr1) hq
          (exteriorRadius_sq_lt_succ hr hr1 m)
          ((exteriorRadius_le hr hr1 (m + 1)).trans_lt hr1)
  choose G hG using hex
  exact ⟨G, hG⟩

end SidePairing
end CriticalFK.F01
