import CriticalFK.P29BallOscillation

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace CriticalFK.P29

def rectangle (a b c d : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}

theorem isCompact_rectangle (a b c d : ℝ) : IsCompact (rectangle a b c d) := by
  have heq : rectangle a b c d =
      Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem mem_interior_rectangle {a b c d : ℝ} {z : ℂ}
    (hr : z.re ∈ Ioo a b) (hi : z.im ∈ Ioo c d) :
    z ∈ interior (rectangle a b c d) := by
  let V : Set ℂ := Complex.re ⁻¹' Ioo a b ∩ Complex.im ⁻¹' Ioo c d
  have hV : IsOpen V := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hsub : V ⊆ rectangle a b c d := fun _ hz =>
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  exact (hV.subset_interior_iff.mpr hsub) ⟨hr, hi⟩

/-- Openness forces a maximum of distance to occur on the boundary. -/
theorem compact_displacement_le_of_boundary (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hs : Q ⊆ f.source) {p y : ℂ} {B : ℝ}
    (hy : y ∈ Q) (hB : ∀ z ∈ Q, z ∉ interior Q → dist (f z) p ≤ B) :
    dist (f y) p ≤ B := by
  obtain ⟨z, hz, hmax⟩ := hQ.exists_isMaxOn ⟨y, hy⟩
    (continuous_dist.comp_continuousOn
      ((f.continuousOn.mono hs).prodMk continuousOn_const))
  have hzb : z ∉ interior Q := by
    intro hzi
    have hopen := f.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs)
    have hsub : f '' interior Q ⊆ closedBall p (dist (f z) p) := by
      rintro w ⟨u, hu, rfl⟩
      exact hmax (interior_subset hu)
    have hh := (hopen.subset_interior_iff.mpr hsub) (mem_image_of_mem f hzi)
    rw [interior_closedBall'] at hh
    exact (lt_irrefl _) (mem_ball.mp hh)
  exact (hmax hy).trans (hB z hz hzb)

/-- Four bounds on side increments bound displacement throughout a rectangle. -/
theorem rectangle_displacement_bound (f : OpenPartialHomeomorph ℂ ℂ)
    {a b c d A B C D : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : rectangle a b c d ⊆ f.source)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ y ∈ Icc c d, dist (f (Complex.mk a y)) (f (Complex.mk a c)) ≤ A)
    (hr : ∀ y ∈ Icc c d, dist (f (Complex.mk b y)) (f (Complex.mk b c)) ≤ B)
    (hb : ∀ x ∈ Icc a b, dist (f (Complex.mk x c)) (f (Complex.mk a c)) ≤ C)
    (ht : ∀ x ∈ Icc a b, dist (f (Complex.mk x d)) (f (Complex.mk a d)) ≤ D)
    {z : ℂ} (hz : z ∈ rectangle a b c d) :
    dist (f z) (f (Complex.mk a c)) ≤ A + B + C + D := by
  apply compact_displacement_le_of_boundary f (isCompact_rectangle a b c d) hs hz
  intro w hw hwi
  have hboundary : w.re = a ∨ w.re = b ∨ w.im = c ∨ w.im = d := by
    by_contra! hn
    exact hwi (mem_interior_rectangle
      ⟨lt_of_le_of_ne hw.1.1 hn.1.symm, lt_of_le_of_ne hw.1.2 hn.2.1⟩
      ⟨lt_of_le_of_ne hw.2.1 hn.2.2.1.symm, lt_of_le_of_ne hw.2.2 hn.2.2.2⟩)
  rcases hboundary with hlw | hrw | hbw | htw
  · have heq : w = Complex.mk a w.im := by apply Complex.ext <;> simp [hlw]
    rw [heq]
    exact (hl w.im hw.2).trans (by linarith)
  · have heq : w = Complex.mk b w.im := by apply Complex.ext <;> simp [hrw]
    rw [heq]
    have hh := dist_triangle (f (Complex.mk b w.im)) (f (Complex.mk b c))
      (f (Complex.mk a c))
    have hh1 := hr w.im hw.2
    have hh2 := hb b (right_mem_Icc.mpr hab)
    linarith
  · have heq : w = Complex.mk w.re c := by apply Complex.ext <;> simp [hbw]
    rw [heq]
    exact (hb w.re hw.1).trans (by linarith)
  · have heq : w = Complex.mk w.re d := by apply Complex.ext <;> simp [htw]
    rw [heq]
    have hh := dist_triangle (f (Complex.mk w.re d)) (f (Complex.mk a d))
      (f (Complex.mk a c))
    have hh1 := ht w.re hw.1
    have hh2 := hl d (right_mem_Icc.mpr hcd)
    linarith

end CriticalFK.P29
