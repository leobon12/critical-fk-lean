import CriticalFK.P29RadialSelectedLines
import CriticalFK.P29Rectangle

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A square annulus has four good sides. Their energy bounds control the
area of the image of the disk they surround. -/
theorem radial_image_area_le_patch_energy (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c (6 * r) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * r), ‖fderiv ℝ f z‖ ^ 2 ≤ F z) :
    volume (f '' closedBall c r) ≤ ENNReal.ofReal (64 * Real.pi * ∫ z, F z) := by
  obtain ⟨a, ha, hleft⟩ := radial_exists_controlled_side f hA H h hr hs hF hF0 hFd 1
    (a := c.re - 2 * r) (b := c.re - r) (by ring)
    (Icc_subset_Icc le_rfl (by dsimp [transverse]; linarith))
  obtain ⟨b, hb, hright⟩ := radial_exists_controlled_side f hA H h hr hs hF hF0 hFd 1
    (a := c.re + r) (b := c.re + 2 * r) (by ring)
    (Icc_subset_Icc (by dsimp [transverse]; linarith) le_rfl)
  obtain ⟨d, hd, hbottom⟩ := radial_exists_controlled_side f hA H h hr hs hF hF0 hFd 0
    (a := c.im - 2 * r) (b := c.im - r) (by ring)
    (Icc_subset_Icc le_rfl (by dsimp [transverse]; linarith))
  obtain ⟨e, he, htop⟩ := radial_exists_controlled_side f hA H h hr hs hF hF0 hFd 0
    (a := c.im + r) (b := c.im + 2 * r) (by ring)
    (Icc_subset_Icc (by dsimp [transverse]; linarith) le_rfl)
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hde : d ≤ e := by linarith [hd.2, he.1]
  have hreal : Icc a b ⊆ Icc (c.re - 2 * r) (c.re + 2 * r) :=
    Icc_subset_Icc ha.1 hb.2
  have him : Icc d e ⊆ Icc (c.im - 2 * r) (c.im + 2 * r) :=
    Icc_subset_Icc hd.1 he.2
  have hrect : rectangle a b d e ⊆ closedBall c (4 * r) := by
    intro z hz
    have hh := coordinateLine_mem_closedBall 0 (him hz.2) (hreal hz.1)
    convert hh using 1
    apply Complex.ext <;> rfl
  have hsource : rectangle a b d e ⊆ f.source := hrect.trans
    ((closedBall_subset_closedBall (by linarith : 4 * r ≤ 6 * r)).trans hs)
  have hball : closedBall c r ⊆ rectangle a b d e := by
    intro z hz
    have hre := (realPart_dist_le z c).trans (mem_closedBall.mp hz)
    have him' := (imagPart_dist_le z c).trans (mem_closedBall.mp hz)
    rw [Real.dist_eq, abs_le] at hre him'
    exact ⟨⟨by linarith [ha.2, hre.1], by linarith [hb.1, hre.2]⟩,
      ⟨by linarith [hd.2, him'.1], by linarith [he.1, him'.2]⟩⟩
  let E := ∫ z, F z
  have hE : 0 ≤ E := integral_nonneg hF0
  have hbound : f '' closedBall c r ⊆
      closedBall (f (Complex.mk a d)) (8 * Real.sqrt E) := by
    rintro w ⟨z, hz, rfl⟩
    have hpos : 0 ≤ 2 * Real.sqrt E := by positivity
    have hh := rectangle_displacement_bound f hab hde hsource hpos hpos hpos hpos
      (fun y hy => hleft y (him hy) d (him (left_mem_Icc.mpr hde)))
      (fun y hy => hright y (him hy) d (him (left_mem_Icc.mpr hde)))
      (fun x hx => hbottom x (hreal hx) a (hreal (left_mem_Icc.mpr hab)))
      (fun x hx => htop x (hreal hx) a (hreal (left_mem_Icc.mpr hab)))
      (hball hz)
    apply mem_closedBall.mpr
    convert hh using 1 <;> ring
  apply (measure_mono hbound).trans_eq
  rw [Complex.volume_closedBall]
  have heq : (8 * Real.sqrt E) ^ 2 * Real.pi = 64 * Real.pi * E := by
    rw [mul_pow, Real.sq_sqrt hE]
    ring
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 8 * Real.sqrt E),
    ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi),
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _), heq]

end CriticalFK.P29
