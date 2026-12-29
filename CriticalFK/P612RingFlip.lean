import CriticalFK.P612Rims
import CriticalFK.P613Transport

/-! P612: uniqueness of an annular comparison which preserves the inner end. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49

def ringFlip (r : ℝ) (z : ℂ) : ℂ := (r : ℂ) / z

theorem ringFlip_invol {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    ringFlip r (ringFlip r z) = z := by
  simp [ringFlip, div_div_eq_mul_div, Complex.ofReal_ne_zero.mpr hr]

theorem ringFlip_norm {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖ringFlip r z‖ = r / ‖z‖ := by
  simp [ringFlip, norm_div, Complex.norm_real, Real.norm_of_nonneg hr]

theorem ringFlip_maps {r : ℝ} (hr : 0 < r) : MapsTo (ringFlip r) (ring r) (ring r) := by
  intro z hz
  have hz0 : 0 < ‖z‖ := hr.trans hz.1
  rw [show ring r = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} from rfl, mem_setOf_eq, ringFlip_norm hr.le]
  constructor
  · apply (lt_div_iff₀ hz0).2
    simpa using (mul_lt_mul_of_pos_left hz.2 hr)
  · exact (div_lt_one hz0).2 hz.1

theorem ringFlip_bij {r : ℝ} (hr : 0 < r) : BijOn (ringFlip r) (ring r) (ring r) := by
  refine ⟨ringFlip_maps hr, ?_, ?_⟩
  · exact (Function.leftInverse_iff_comp.mpr (funext (ringFlip_invol hr.ne'))).injective.injOn
  · exact fun z hz => ⟨ringFlip r z, ringFlip_maps hr hz, ringFlip_invol hr.ne' z⟩

theorem ringFlip_hol {r : ℝ} (hr : 0 < r) : DifferentiableOn ℂ (ringFlip r) (ring r) :=
  (differentiableOn_const (c := (r : ℂ))).div differentiableOn_id
    fun z hz => norm_pos_iff.1 (hr.trans hz.1)

theorem ringFlip_edge {r : ℝ} (hr : 0 < r) :
    MapsTo (ringFlip r) S04.boundaryCircle (sphere 0 r) := by
  intro z hz
  simp only [mem_sphere_zero_iff_norm, ringFlip_norm hr.le, show ‖z‖ = 1 from hz, div_one]

theorem ringFlip_low {r : ℝ} (hr : 0 < r) :
    MapsTo (ringFlip r) (sphere 0 r) S04.boundaryCircle := by
  intro z hz
  have hn : ‖z‖ = r := by simpa using hz
  show ‖ringFlip r z‖ = 1
  rw [ringFlip_norm hr.le, hn, div_self hr.ne']

theorem ring_rotation_of_outer {r s : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1)
    (hd : DifferentiableOn ℂ f (ring r)) (hb : BijOn f (ring r) (ring s))
    (ho : P615.Out r f) :
    r = s ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * z) (ring r) := by
  let g := Function.invFunOn f (ring r)
  have gd : DifferentiableOn ℂ g (ring s) := by
    rw [← hb.image_eq]
    exact (Lib.N79_1Cut.isOpen_image_and_inverse (P615.isOpen_ring r) hd hb.injOn).2
  have gm : MapsTo g (ring s) (ring r) := fun z hz =>
    Function.invFunOn_mem (hb.surjOn hz)
  have gf : ∀ z ∈ ring r, g (f z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  have fg : ∀ z ∈ ring s, f (g z) = z := fun z hz =>
    Function.invFunOn_eq (hb.surjOn hz)
  have go := P615.out_inv hr.le hr1 hs.le hs1 hd.continuousOn hb.mapsTo ho
    gd.continuousOn gm gf fg
  have h₁ := P615.grow_pos hr hr1 hs hd hb.mapsTo ho
  have h₂ := P615.grow_pos hs hs1 hr gd gm go
  have he := le_antisymm h₂.1 h₁.1
  exact ⟨he, h₁.2 he.symm⟩

theorem ring_rotation_of_inner {r s : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1)
    (hd : DifferentiableOn ℂ f (ring r)) (hb : BijOn f (ring r) (ring s))
    (hc : ContinuousOn f (ring r ∪ sphere 0 r))
    (he : MapsTo f (sphere 0 r) (sphere 0 s)) :
    r = s ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * z) (ring r) := by
  let g := ringFlip s ∘ f ∘ ringFlip r
  have gd : DifferentiableOn ℂ g (ring r) :=
    (ringFlip_hol hs).comp (hd.comp (ringFlip_hol hr) (ringFlip_maps hr))
      (hb.mapsTo.comp (ringFlip_maps hr))
  have gb : BijOn g (ring r) (ring s) :=
    (ringFlip_bij hs).comp (hb.comp (ringFlip_bij hr))
  have hlow : MapsTo (ringFlip r) (ring r ∪ S04.boundaryCircle) (ring r ∪ sphere 0 r) := by
    rintro z (hz | hz)
    · exact Or.inl (ringFlip_maps hr hz)
    · exact Or.inr (ringFlip_edge hr hz)
  have hfm : MapsTo f (ring r ∪ sphere 0 r) (ring s ∪ sphere 0 s) := by
    rintro z (hz | hz)
    · exact Or.inl (hb.mapsTo hz)
    · exact Or.inr (he hz)
  have inv_cont (t : ℝ) (ht : 0 < t) :
      ContinuousOn (ringFlip t) (ring t ∪ S04.boundaryCircle) := by
    apply continuousOn_const.div continuousOn_id
    rintro z (hz | hz)
    · exact norm_pos_iff.1 (ht.trans hz.1)
    · exact norm_ne_zero_iff.1 (show ‖z‖ ≠ 0 from (show ‖z‖ = 1 from hz).trans_ne one_ne_zero)
  have low_cont : ContinuousOn (ringFlip s) (ring s ∪ sphere 0 s) := by
    apply continuousOn_const.div continuousOn_id
    rintro z (hz | hz)
    · exact norm_pos_iff.1 (hs.trans hz.1)
    · have hn : ‖z‖ = s := by simpa using hz
      exact norm_pos_iff.1 (hn.symm ▸ hs)
  have gc : ContinuousOn g (ring r ∪ S04.boundaryCircle) :=
    low_cont.comp (hc.comp (inv_cont r hr) hlow) (hfm.comp hlow)
  have ge : MapsTo g S04.boundaryCircle S04.boundaryCircle :=
    (ringFlip_low hs).comp (he.comp (ringFlip_edge hr))
  obtain ⟨hrs, c, hcn, hcg⟩ := ring_rotation_of_outer hr hr1 hs hs1 gd gb
    (P615.out_of_edge hr1 gc ge gb.mapsTo)
  subst s
  refine ⟨rfl, c⁻¹, by rw [norm_inv, hcn, inv_one], fun z hz => ?_⟩
  have hz0 := norm_pos_iff.1 (hr.trans hz.1)
  have hc0 := norm_ne_zero_iff.1 (hcn.trans_ne one_ne_zero)
  have h := hcg (ringFlip_maps hr hz)
  change ringFlip r (f (ringFlip r (ringFlip r z))) = c * ringFlip r z at h
  rw [ringFlip_invol hr.ne'] at h
  have h' := congrArg (ringFlip r) h
  rw [ringFlip_invol hr.ne'] at h'
  rw [h']
  dsimp [ringFlip]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

end CriticalFK.P612
