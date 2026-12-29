import CriticalFK.P603Slab
import CriticalFK.P607Charts

/-! P625: the angle chart of any annular collar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P625
open S49 P603

theorem points_ring (r : ℝ) : points (ringWin r) = ring r := by
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).interior_eq

theorem points_slab (r : ℝ) : points (slab r) =
    {z : ℂ | 0 < z.im ∧ r < Real.exp (-z.im) ∧ |z.re| < π} := by
  exact ((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const (Real.continuous_exp.comp Complex.continuous_im.neg)).inter
      (isOpen_lt Complex.continuous_re.abs continuous_const))).interior_eq

theorem flat_slab {r : ℝ} (hr : r < 1) : FlatEdge (slab r) Jc := by
  refine ⟨isOpen_Ioo, fun x hx => ?_⟩
  have ho : IsOpen {z : ℂ | r < Real.exp (-z.im) ∧ |z.re| < π} :=
    (isOpen_lt continuous_const (Real.continuous_exp.comp Complex.continuous_im.neg)).inter
      (isOpen_lt Complex.continuous_re.abs continuous_const)
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.1 ho (x : ℂ)
    (by simpa using And.intro hr (abs_lt.2 hx))
  refine ⟨s, hs, ?_⟩
  rw [points_slab]
  ext z
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hb h.1⟩, h.1⟩⟩

theorem conf_angle (r : ℝ) : Conf E (slab r) (ringWin r) := by
  refine ⟨fun z _ => (E_deriv z).differentiableAt.differentiableWithinAt,
    fun z hz w hw he => E_inj ?_ ?_ he, fun z hz => ?_⟩
  · rw [points_slab] at hz; exact hz.2.2
  · rw [points_slab] at hw; exact hw.2.2
  · rw [points_slab] at hz
    rw [points_ring]
    exact ⟨by rw [norm_E]; exact hz.2.1,
      by rw [norm_E]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz.1)⟩

theorem angle_mem {x : ℝ} (hx : x ∈ Jc) : E (x : ℂ) ∈ S04.boundaryCircle \ {-1} := by
  refine ⟨norm_Er x, ?_⟩
  intro he
  exact E_ne hx (by rw [mem_singleton_iff.1 he]; simp)

theorem angle_image : (fun x : ℝ => E x) '' Jc = S04.boundaryCircle \ {-1} := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact angle_mem hx
  · intro z hz
    have hn : ‖z‖ = 1 := hz.1
    have he : E (z.arg : ℂ) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      simpa only [hn, Complex.ofReal_one, one_mul, E, mul_comm Complex.I] using h
    refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, ?_⟩, he⟩
    apply lt_of_le_of_ne (Complex.arg_le_pi z)
    intro ha
    apply hz.2
    rw [← he, ha]
    simp [E, mul_comm Complex.I, Complex.exp_pi_mul_I]

/-- Rotation of the disk. -/
def rotation (p : ℂ) (hp : ‖p‖ = 1) : S04.DiskAut :=
  ⟨(0, p), by simp, hp⟩

theorem rotation_map (p : ℂ) (hp : ‖p‖ = 1) (z : ℂ) :
    S04.autMap (rotation p hp) z = p * z := by
  simp [S04.autMap, rotation]

theorem rotation_inv (p : ℂ) (hp : ‖p‖ = 1) (z : ℂ) :
    S04.autMap (P88.autI (rotation p hp)) z = z / p := by
  rw [← P88.autInv_eq]
  simp [S04.autInv, rotation]

/-- A collar with its outer circle, without a root convention. -/
structure Collar (r : ℝ) (χ : ℂ → ℂ) : Prop where
  radius : 0 ≤ r ∧ r < 1
  hol : DifferentiableOn ℂ χ (ring r)
  cont : ContinuousOn χ (ring r ∪ S04.boundaryCircle)
  inj : InjOn χ (ring r ∪ S04.boundaryCircle)
  maps : MapsTo χ (ring r) (ring 0)
  edge : χ '' S04.boundaryCircle = S04.boundaryCircle

theorem Collar.conf {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) :
    Conf χ (ringWin r) pWin := by
  refine ⟨?_, ?_, ?_⟩
  · rw [points_ring]; exact H.hol
  · rw [points_ring]; exact H.inj.mono subset_union_left
  · rw [points_ring, points_ring]; exact H.maps

theorem Collar.circle {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖χ z‖ = 1 := by
  have h := mem_image_of_mem χ (show z ∈ S04.boundaryCircle from hz)
  rw [H.edge] at h
  exact h

theorem Collar.cut_norm {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) :
    ‖χ (-1)‖ = 1 := H.circle (by simp)

/-- Divide by the image of the missing angle, so the only missing point is 1. -/
def aligned (χ : ℂ → ℂ) (z : ℂ) : ℂ := χ (E z) / χ (-1)

theorem Collar.aligned_conf {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) :
    Conf (aligned χ) (slab r) dWin := by
  have hc : Conf χ (ringWin r) dWin := ⟨H.conf.diff, H.conf.inj,
    fun z hz => P88.mem_disk.2 ((P603.mem_p.1 (H.conf.maps hz)).2)⟩
  have ha := (P88.conf_aut (P88.autI (rotation (χ (-1)) H.cut_norm))).comp
    (hc.comp (conf_angle r))
  change Conf (fun z => χ (E z) / χ (-1)) (slab r) dWin
  simpa only [Function.comp_def, rotation_inv] using ha

theorem Collar.aligned_cont {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ)
    {x : ℝ} (hx : x ∈ Jc) :
    ContinuousWithinAt (aligned χ) (points (slab r)) (x : ℂ) := by
  have h : ContinuousWithinAt (fun z => χ (E z)) (points (slab r)) (x : ℂ) :=
    (H.cont _ (Or.inr (norm_Er x))).comp
      continuous_E.continuousAt.continuousWithinAt (fun z hz =>
        Or.inl (by have := (conf_angle r).maps hz; rwa [points_ring] at this))
  exact h.div_const _

theorem Collar.aligned_boundary {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ)
    {x : ℝ} (hx : x ∈ Jc) :
    ‖aligned χ (x : ℂ)‖ = 1 ∧ aligned χ (x : ℂ) ≠ 1 := by
  have hn : χ (-1) ≠ 0 := norm_ne_zero_iff.1 (H.cut_norm ▸ one_ne_zero)
  refine ⟨by rw [aligned, norm_div, H.circle (norm_Er x), H.cut_norm]; norm_num, ?_⟩
  intro he
  have he' := (div_eq_one_iff_eq hn).1 he
  exact (angle_mem hx).2 (H.inj (Or.inr (norm_Er x)) (Or.inr (by change ‖(-1 : ℂ)‖ = 1; simp)) he')

theorem Collar.aligned_image {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) :
    (fun x : ℝ => aligned χ x) '' Jc = S04.boundaryCircle \ {1} := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact H.aligned_boundary hx
  · intro w hw
    have hn : χ (-1) ≠ 0 := norm_ne_zero_iff.1 (H.cut_norm ▸ one_ne_zero)
    have hw1 : ‖w‖ = 1 := hw.1
    have hm : χ (-1) * w ∈ S04.boundaryCircle := by
      change ‖χ (-1) * w‖ = 1
      rw [norm_mul, H.cut_norm, hw1, mul_one]
    rw [← H.edge] at hm
    obtain ⟨z, hz, he⟩ := hm
    have hz1 : z ≠ -1 := by
      intro h
      rw [h] at he
      have : w = 1 := (mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm))
      exact hw.2 this
    have hz' : z ∈ (fun x : ℝ => E x) '' Jc := by rw [angle_image]; exact ⟨hz, hz1⟩
    obtain ⟨x, hx, rfl⟩ := hz'
    refine ⟨x, hx, ?_⟩
    change χ (E x) / χ (-1) = w
    rw [he, mul_div_cancel_left₀ _ hn]

end CriticalFK.P625
