import CriticalFK.P619Junk
import CriticalFK.P601Basic

/-! P779: the shape of a loop is a univalent map which fixes zero, or the zero map. The first kind
gives charts of the punctured disk; for the second kind the pulled back field is one junk field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P779
open S08

theorem extension_smul (c : ℝ) (f : InteriorMap) (z : ℂ) :
    openExtension (c • f) z = (c : ℂ) * openExtension f z := by
  unfold openExtension
  split_ifs <;> simp

/-- The normalized map of a loop is the zero map, or a chart of the punctured disk at all heights. -/
theorem coming_cases {a : ChainShape}
    (h : ∃ L : ST3.Loop, a.1 = normalizedMap L) :
    a.1 = 0 ∨ ∀ t : ℝ, Conf (S49.seamChart t a) S49.pWin deletedPlane := by
  obtain ⟨L, hL⟩ := h
  by_cases hex : ∃ f, RiemannMapAtZero L f
  · right
    intro t
    have hR : RiemannMapAtZero L (interiorMap L) := by
      rw [interiorMap, dite_eq_left hex]; exact hex.choose_spec
    obtain ⟨hd, hi, -, h0, -, hre⟩ := hR
    have hr : 0 < conformalRadius L := norm_pos_iff.2 fun h => by rw [h] at hre; simp at hre
    have hc : (Real.exp t : ℂ) * (((conformalRadius L)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
        (Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne'))
    have he : S49.seamChart t a = fun u => (Real.exp t : ℂ) * (((conformalRadius L)⁻¹ : ℝ) : ℂ) *
        openExtension (interiorMap L) u := by
      funext u
      rw [S49.seamChart, hL, normalizedMap, extension_smul, mul_assoc]
    have hinj : InjOn (openExtension (interiorMap L)) (ball 0 1) := by
      intro x hx y hy hxy
      unfold openExtension at hxy
      rw [dite_eq_left hx, dite_eq_left hy] at hxy
      exact congrArg Subtype.val (hi hxy)
    have hp : points S49.pWin ⊆ ball (0 : ℂ) 1 := by
      intro u hu
      have hu' : u ∈ S49.ring 0 := P625.points_ring 0 ▸ hu
      simpa using hu'.2
    rw [he]
    refine ⟨(hd.mono hp).const_mul _, fun x hx y hy hxy =>
      hinj (hp hx) (hp hy) (mul_left_cancel₀ hc hxy), fun u hu => MoT.S08K.mem_del.2 ?_⟩
    refine mul_ne_zero hc fun hz => ?_
    have hu0 := hinj (hp hu) (mem_ball_self one_pos) (hz.trans h0.symm)
    have hu' : u ∈ S49.ring 0 := P625.points_ring 0 ▸ hu
    rw [hu0] at hu'
    simp [S49.ring] at hu'
  · left
    rw [hL, normalizedMap, interiorMap, dite_eq_right hex]
    ext w
    simp

/-- A point of the punctured disk. -/
theorem half_mem : (1 / 2 : ℂ) ∈ points S49.pWin := by
  have h : (1 / 2 : ℂ) ∈ S49.ring 0 := by constructor <;> norm_num
  exact (P625.points_ring 0).symm ▸ h

theorem zero_chart {a : ChainShape} (h : a.1 = 0) (t : ℝ) (u : ℂ) : S49.seamChart t a u = 0 := by
  rw [S49.seamChart, h]
  simp [openExtension]

/-- On the zero map the pulled back field depends on nothing. -/
theorem zero_field {a b : ChainShape} (ha : a.1 = 0) (hb : b.1 = 0) (t s : ℝ) (h k : S49.CField) :
    chg 2 S49.pWin (S49.seamChart t a) h = chg 2 S49.pWin (S49.seamChart s b) k :=
  P619.pull_junk half_mem (by rw [zero_chart ha]; exact P619.zero_nmem)
    (by rw [zero_chart hb]; exact P619.zero_nmem) h k

theorem measurable_extension (z : ℂ) : Measurable fun f : InteriorMap => openExtension f z := by
  haveI : LocallyCompactSpace OpenDisk := isOpen_ball.locallyCompactSpace
  unfold openExtension
  by_cases h : z ∈ ball (0 : ℂ) 1
  · simp only [h, dite_true]
    exact ContinuousMap.measurable_iff_eval.1 measurable_id (⟨z, h⟩ : OpenDisk)
  · simp only [h, dite_false]
    exact measurable_const

theorem measurable_seamChart (z : ℂ) :
    Measurable fun p : ℝ × S01.ShapeSample × ChainShape => S49.seamChart p.1 p.2.2 z :=
  (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst)).mul
    ((measurable_extension z).comp measurable_snd.snd.fst)

end CriticalFK.P779
