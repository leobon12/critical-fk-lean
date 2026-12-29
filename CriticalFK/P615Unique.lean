import CriticalFK.P615Outer
import IGBlueprint.Lib.RingGrowthGrow
import CriticalFK.P30Conf

/-! P615, charts 4: a ring chart is unique. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49

/-- The boundary behaviour of the maps below. -/
def Out (r : ℝ) (g : ℂ → ℂ) : Prop := ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ ring r, ρ < ‖z‖ → 1 - ε < ‖g z‖

theorem grow_pos {r s : ℝ} {g : ℂ → ℂ} (r0 : 0 < r) (r1 : r < 1) (s0 : 0 < s) (hd : DifferentiableOn ℂ g (ring r))
    (hm : MapsTo g (ring r) (ring s)) (ho : Out r g) :
    s ≤ r ∧ (s = r → ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun z => c * z) (ring r)) :=
  Lib.RingGrowth.goalGrow r s g r0 r1 s0 hd hm ho

theorem grow_zero {s : ℝ} {g : ℂ → ℂ} (s0 : 0 < s) (hd : DifferentiableOn ℂ g (ring 0))
    (hm : MapsTo g (ring 0) (ring s)) (ho : Out 0 g) : False := by
  have hs : ∀ r : ℝ, 0 < r → r < 1 → s ≤ r := fun r r0 r1 => by
    have hsub : ring r ⊆ ring 0 := fun z hz => ⟨r0.trans hz.1, hz.2⟩
    exact (grow_pos r0 r1 s0 (hd.mono hsub) (hm.mono_left hsub) fun ε hε => by
      obtain ⟨ρ, h1, h2⟩ := ho ε hε
      exact ⟨ρ, h1, fun z hz => h2 z (hsub hz)⟩).1
  have h1 := hs (min (s / 2) (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  linarith [min_le_left (s / 2) (1 / 2)]

/-- An injective map of the punctured disk into itself which keeps the outer end moves no point outwards. -/
theorem norm_le_of_out {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ring 0)) (hm : MapsTo g (ring 0) (ring 0))
    (ho : Out 0 g) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) (ball 0 1) ∧ G 0 = 0 ∧
      EqOn G g (ring 0) := by
  rw [ring_zero] at hd hm
  have hb : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z‖ < 1 := fun z hz => by simpa using (hm hz).1
  have hbd : BddAbove (norm ∘ g '' (ball (0 : ℂ) 1 \ {0})) := ⟨1, by
    rintro _ ⟨z, hz, rfl⟩; exact (hb z hz).le⟩
  have hnh : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (by simp)
  set G := Function.update g 0 (limUnder (𝓝[≠] 0) g) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) := Complex.differentiableOn_update_limUnder_of_bddAbove hnh hd hbd
  have hGe : ∀ z ≠ 0, G z = g z := fun z hz => Function.update_of_ne hz _ _
  have hGc : ContinuousAt G 0 := (hGd.differentiableAt hnh).continuousAt
  have hn : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [nhdsWithin_le_nhds hnh, self_mem_nhdsWithin] with z h1 h2 using ⟨h1, h2⟩
  -- the value at 0 is 0, since the inverse would satisfy the maximum principle
  have h00 : G 0 = 0 := by
    by_contra hne
    have hGne : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := fun z hz => by
      rcases eq_or_ne z 0 with rfl | h
      · exact hne
      · rw [hGe z h]; exact (hm ⟨hz, h⟩).2
    have hid : DifferentiableOn ℂ (fun z => (G z)⁻¹) (ball 0 1) := hGd.inv hGne
    have hz2 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
    have hz20 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hlt : ‖g ((1 / 2 : ℝ) : ℂ)‖ < 1 := hb _ ⟨hz2, hz20⟩
    have hpos : 0 < ‖g ((1 / 2 : ℝ) : ℂ)‖ := norm_pos_iff.2 (hm ⟨hz2, hz20⟩).2
    obtain ⟨ρ, hρ1, hρ⟩ := ho ((1 - ‖g ((1 / 2 : ℝ) : ℂ)‖) / 2) (by linarith)
    set t := (max ρ (1 / 2) + 1) / 2 with ht
    have ht1 : t < 1 := by have := max_lt hρ1 (by norm_num : (1 / 2 : ℝ) < 1); linarith
    have ht2 : ρ < t := by linarith [le_max_left ρ (1 / 2)]
    have ht3 : 1 / 2 < t := by linarith [le_max_right ρ (1 / 2)]
    have hcl : closedBall (0 : ℂ) t ⊆ ball 0 1 := closedBall_subset_ball ht1
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => (G z)⁻¹) (U := ball 0 t)
      (C := (1 - (1 - ‖g ((1 / 2 : ℝ) : ℂ)‖) / 2)⁻¹) isBounded_ball
      ((hid.mono hcl).diffContOnCl_ball Subset.rfl)
      (fun z hz => by
        rw [frontier_ball _ (by linarith : t ≠ 0)] at hz
        have hz' : ‖z‖ = t := by simpa using hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz']; linarith)
        have h1 := hρ z ⟨by rw [hz']; linarith, by rw [hz']; exact ht1⟩ (by rw [hz']; exact ht2)
        show ‖(G z)⁻¹‖ ≤ _
        rw [hGe z hz0, norm_inv]
        exact inv_anti₀ (by linarith) h1.le)
      (z := ((1 / 2 : ℝ) : ℂ)) (subset_closure (by
        rw [mem_ball_zero_iff, Complex.norm_real]; rw [Real.norm_of_nonneg (by norm_num)]; exact ht3))
    simp only [hGe _ hz20, norm_inv] at hmax
    have := (inv_le_inv₀ hpos (by linarith)).1 hmax
    linarith
  refine ⟨G, hGd, fun z hz => ?_, h00, fun z hz => hGe z ?_⟩
  · rcases eq_or_ne z 0 with rfl | h
    · rw [h00]; simp
    · rw [hGe z h]; exact (hm ⟨hz, h⟩).1
  · exact norm_pos_iff.1 hz.1

/-- An automorphism of the punctured disk is a rotation. -/
theorem rot_zero {g k : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ring 0)) (hm : MapsTo g (ring 0) (ring 0)) (ho : Out 0 g)
    (kd : DifferentiableOn ℂ k (ring 0)) (km : MapsTo k (ring 0) (ring 0)) (ko : Out 0 k)
    (hk : ∀ z ∈ ring 0, k (g z) = z) : ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun z => c * z) (ring 0) := by
  obtain ⟨G, Gd, Gm, G0, Ge⟩ := norm_le_of_out hd hm ho
  obtain ⟨K, Kd, Km, K0, Ke⟩ := norm_le_of_out kd km ko
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ ‖z‖ := fun z hz =>
    Complex.norm_le_norm_of_mapsTo_ball Gd (Gm.mono_right ball_subset_closedBall) G0 (by simpa using hz)
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖K z‖ ≤ ‖z‖ := fun z hz =>
    Complex.norm_le_norm_of_mapsTo_ball Kd (Km.mono_right ball_subset_closedBall) K0 (by simpa using hz)
  have h3 : ∀ z ∈ ring 0, ‖g z‖ = ‖z‖ := fun z hz => by
    have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using hz.2
    refine le_antisymm (Ge hz ▸ h1 z hzb) ?_
    have := h2 (g z) (by simpa using (hm hz).2)
    rwa [Ke (hm hz), hk z hz] at this
  -- the quotient has constant modulus one
  have hq : DifferentiableOn ℂ (fun z => g z / z) (ring 0) := hd.div differentiableOn_id fun z hz => norm_pos_iff.1 hz.1
  have hqn : ∀ z ∈ ring 0, ‖g z / z‖ = 1 := fun z hz => by rw [norm_div, h3 z hz, div_self hz.1.ne']
  have hrp : IsPreconnected (ring 0) :=
    (Lib.N30_1InteriorSlit.isConnected_round_collar le_rfl one_pos).isPreconnected
  have hw : ((1 / 2 : ℝ) : ℂ) ∈ ring 0 := by
    constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] <;> norm_num
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hrp (isOpen_ring 0) hq hw
    (fun z hz => by show ‖g z / z‖ ≤ ‖g _ / _‖; rw [hqn z hz, hqn _ hw])
  refine ⟨_, hqn _ hw, fun z hz => ?_⟩
  have := hc hz
  simp only [Function.const_apply] at this
  show g z = _ * z
  rw [← this, div_mul_cancel₀ _ (norm_pos_iff.1 hz.1)]

end CriticalFK.P615
