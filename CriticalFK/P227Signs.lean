import CriticalFK.P227DiskChord
import IGBlueprint.Lib.N6_1Word

/-! The side of a boundary contact, read in the explicit chart, does not change
when the target moves a little, uniformly on a compact set of contacts. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical ComplexConjugate
namespace CriticalFK.P227

/-- The inverse of the explicit chart on the circle. -/
def chordCoord (x y z : ℂ) : ℂ := chordShift x y * (x - z) / (z - y)

theorem discChord_coord {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) (hz : z ≠ y) :
    chordCoord x y z + chordShift x y ≠ 0 ∧ discChord x y (pt (chordCoord x y z)) = pt z := by
  have hzy : z - y ≠ 0 := sub_ne_zero.2 hz
  have ha := chord_factor_ne hx hy hxy
  have hs : chordCoord x y z + chordShift x y = (x - y) * chordShift x y / (z - y) := by
    unfold chordCoord; field_simp; ring
  have hn : chordCoord x y z + chordShift x y ≠ 0 := by rw [hs]; exact div_ne_zero ha hzy
  refine ⟨hn, ?_⟩
  rw [discChord_pt hn, hs, div_div_cancel₀ ha]
  congr 1; ring

theorem chordCoord_im {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) (hz : z ≠ y)
    (hz1 : ‖z‖ = 1) : (chordCoord x y z).im = 0 := by
  obtain ⟨hn, hv⟩ := discChord_coord hx hy hxy hz
  have h1 := chord_norm_identity hx hy (chordCoord x y z)
  have h2 : y * (chordCoord x y z + chordShift x y) + (x - y) * chordShift x y =
      z * (chordCoord x y z + chordShift x y) := by
    rw [discChord_pt hn] at hv
    have := OnePoint.coe_injective hv
    field_simp at this
    linear_combination this
  have h3 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1]; norm_num
  have hd : 0 < Complex.normSq (x - y) := Complex.normSq_pos.2 (sub_ne_zero.2 hxy)
  rw [h2, Complex.normSq_mul, h3, one_mul, sub_self] at h1
  have := mul_eq_zero.1 h1.symm
  rcases this with h | h
  · linarith
  · exact h

theorem inverseOn_discChord {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    (hz : z ≠ y) (hz1 : ‖z‖ = 1) :
    InverseOn (discChord x y) (closure half) (pt z) = pt (chordCoord x y z) := by
  obtain ⟨_, hv⟩ := discChord_coord hx hy hxy hz
  have hs := Classical.epsilon_spec
    (p := fun u => u ∈ closure half ∧ discChord x y u = pt z)
    ⟨pt (chordCoord x y z),
      N6_1.pt_mem_closure_half' (chordCoord_im hx hy hxy hz hz1).ge, hv⟩
  exact injective_discChord hx hy hxy (hs.2.trans hv.symm)

/-- **Local constancy of the side.** -/
theorem side_locally_constant {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    {T : Set ℂ} (hT : IsCompact T) (hyT : y ∉ T) :
    ∀ᶠ y' in 𝓝 y, ‖y'‖ = 1 → x ≠ y' ∧ y' ∉ T ∧ ∀ z ∈ T, ‖z‖ = 1 →
      (0 < (chordCoord x y z).re ↔ 0 < (chordCoord x y' z).re) := by
  have h0 : chordShift x y ≠ 0 := right_ne_zero_of_mul (chord_factor_ne hx hy hxy)
  let ρ : ℂ × ℂ → ℂ := fun p =>
    chordShift x p.1 * (p.2 - y) / (chordShift x y * (p.2 - p.1))
  have hev : ∀ᶠ y' in 𝓝 y, ∀ z ∈ T, 0 < (ρ (y', z)).re := by
    apply hT.eventually_forall_of_forall_eventually
    intro z hz
    have hzy : z - y ≠ 0 := sub_ne_zero.2 fun h => hyT (h ▸ hz)
    have hc : ContinuousAt ρ (y, z) := by
      have hs : Continuous fun p : ℂ × ℂ => chordShift x p.1 := by
        unfold chordShift; fun_prop
      refine ContinuousAt.div (hs.mul (continuous_snd.sub continuous_const)).continuousAt
        (continuous_const.mul (continuous_snd.sub continuous_fst)).continuousAt ?_
      exact mul_ne_zero h0 hzy
    have h1 : ρ (y, z) = 1 := div_self (mul_ne_zero h0 hzy)
    have hre : ContinuousAt (fun p => (ρ p).re) (y, z) :=
      Complex.continuous_re.continuousAt.comp hc
    exact hre.eventually (lt_mem_nhds (show 0 < (ρ (y, z)).re by rw [h1]; norm_num))
  filter_upwards [hev, isOpen_ne.mem_nhds hxy.symm, hT.isClosed.isOpen_compl.mem_nhds hyT]
    with y' h1 h2 h3 hy'
  refine ⟨h2.symm, h3, fun z hz hz1 => ?_⟩
  have hzy : z ≠ y := fun h => hyT (h ▸ hz)
  have hzy' : z ≠ y' := fun h => h3 (h ▸ hz)
  have hm : chordCoord x y' z = ρ (y', z) * chordCoord x y z := by
    simp only [ρ, chordCoord]
    have := sub_ne_zero.2 hzy
    have := sub_ne_zero.2 hzy'
    field_simp
  have him := chordCoord_im hx hy hxy hzy hz1
  rw [hm, Complex.mul_re, him, mul_zero, sub_zero]
  exact (mul_pos_iff_of_pos_left (h1 z hz)).symm

end CriticalFK.P227
#print axioms CriticalFK.P227.side_locally_constant
#print axioms CriticalFK.P227.inverseOn_discChord
