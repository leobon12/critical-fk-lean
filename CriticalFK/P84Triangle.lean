import CriticalFK.ST1Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! The reference triangle: its normalized area is a probability measure, the
two interface segments are null, and it is connected and locally connected. -/
noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P84
open ST1

theorem triangle_convex : Convex ℝ triangleSet := by
  rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨c, d⟩ ⟨h4, h5, h6⟩ s t hs ht hst
  change 0 ≤ s*a + t*c ∧ 0 ≤ s*b + t*d ∧ s*a + t*c + (s*b + t*d) ≤ 1
  simp only at h1 h2 h3 h4 h5 h6
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h3 hs, mul_le_mul_of_nonneg_left h6 ht]

theorem triangle_closed : IsClosed triangleSet := by
  have h : triangleSet = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ 1}) := rfl
  rw [h]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

instance triangle_compact : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.mp ?_
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0:ℝ),(0:ℝ))) (b := ((1:ℝ),(1:ℝ))))
    triangle_closed ?_
  rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨h1, h2⟩, ⟨by change a ≤ 1; linarith, by change b ≤ 1; linarith⟩⟩

instance triangle_preconnected : PreconnectedSpace Triangle :=
  isPreconnected_iff_preconnectedSpace.mp triangle_convex.isPreconnected

instance triangle_locally : LocallyConnectedSpace Triangle := by
  have : LocallyPathConnectedSpace triangleSet := triangle_convex.locallyPathConnectedSpace
  exact inferInstanceAs (LocallyConnectedSpace ↥triangleSet)

theorem coordinate_re (p : Triangle) : (triangleCoordinate p).re = p.val.1 + p.val.2 / 2 := by
  simp [triangleCoordinate]; ring
theorem coordinate_im (p : Triangle) : (triangleCoordinate p).im = p.val.2 * (Real.sqrt 3 / 2) := by
  simp [triangleCoordinate]

theorem coordinate_continuous : Continuous triangleCoordinate := by
  unfold triangleCoordinate; fun_prop

theorem coordinate_injective : Function.Injective triangleCoordinate := by
  intro p q h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [coordinate_im, coordinate_im] at h1
  rw [coordinate_re, coordinate_re] at h2
  have h3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have h4 := mul_right_cancel₀ h3 h1
  exact Subtype.ext (Prod.ext (by linarith) h4)

theorem coordinate_embedding : MeasurableEmbedding triangleCoordinate :=
  (coordinate_continuous.isClosedEmbedding coordinate_injective).measurableEmbedding

theorem range_volume_pos : (volume : Measure ℂ) (range triangleCoordinate) ≠ 0 := by
  let U : Set ℂ := {z | 0 < z.im} ∩ ({z | z.im < Real.sqrt 3 * z.re} ∩
    {z | Real.sqrt 3 * z.re + z.im < Real.sqrt 3})
  have hU : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have h3 : (1:ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hne : U.Nonempty := by
    refine ⟨⟨1/2, 1/4⟩, ?_, ?_, ?_⟩
    · change (0:ℝ) < 1/4; norm_num
    · change (1/4:ℝ) < Real.sqrt 3 * (1/2); linarith
    · change Real.sqrt 3 * (1/2) + 1/4 < Real.sqrt 3; linarith
  have hsub : U ⊆ range triangleCoordinate := by
    rintro ⟨x, y⟩ ⟨h1, h2, h4⟩
    change 0 < y at h1
    change y < Real.sqrt 3 * x at h2
    change Real.sqrt 3 * x + y < Real.sqrt 3 at h4
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 3 := by linarith
    have e : y / Real.sqrt 3 * Real.sqrt 3 = y := div_mul_cancel₀ _ hs0.ne'
    set r := y / Real.sqrt 3 with hr
    have hr0 : 0 < r := by positivity
    have a1 : r < x := by nlinarith
    have a2 : x + r < 1 := by nlinarith
    refine ⟨⟨(x - r, 2*r), by constructor <;> [skip; constructor] <;> simp only <;> linarith⟩, ?_⟩
    apply Complex.ext
    · rw [coordinate_re]; change x - r + 2*r/2 = x; ring
    · rw [coordinate_im]; change 2*r*(Real.sqrt 3/2) = y; linarith
  exact (lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono hsub)).ne'

theorem range_volume_finite : (volume : Measure ℂ) (range triangleCoordinate) ≠ ⊤ :=
  (isCompact_range coordinate_continuous).measure_lt_top.ne

theorem triangleArea_apply (s : Set Triangle) : triangleArea s =
    (volume (range triangleCoordinate))⁻¹ * volume (triangleCoordinate '' s) := by
  change ((volume : Measure ℂ).comap triangleCoordinate univ)⁻¹ *
    (volume : Measure ℂ).comap triangleCoordinate s = _
  rw [coordinate_embedding.comap_apply, coordinate_embedding.comap_apply, image_univ]

instance triangleArea_probability : IsProbabilityMeasure triangleArea :=
  ⟨by rw [triangleArea_apply, image_univ,
    ENNReal.inv_mul_cancel range_volume_pos range_volume_finite]⟩

theorem line_null (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (volume : Measure ℂ) {z | a * z.re + b * z.im = c} = 0 := by
  let S : AffineSubspace ℝ ℂ :=
    { carrier := {z | a * z.re + b * z.im = c}
      smul_vsub_vadd_mem' := by
        intro r p q s hp hq hs
        change a * p.re + b * p.im = c at hp
        change a * q.re + b * q.im = c at hq
        change a * s.re + b * s.im = c at hs
        change a * (r • (p - q) + s).re + b * (r • (p - q) + s).im = c
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          Complex.sub_re, Complex.sub_im, smul_eq_mul]
        linear_combination r * hp - r * hq + hs }
  refine Measure.addHaar_affineSubspace volume S fun hS => ?_
  have h1 : ∀ z : ℂ, a * z.re + b * z.im = c := fun z => by
    have : z ∈ S := hS ▸ AffineSubspace.mem_top ℝ ℂ z
    exact this
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 Complex.I
  simp at h2 h3 h4
  rcases h with h | h
  · exact h (by linarith)
  · exact h (by linarith)

theorem face_line_null : triangleArea {p | p.val.2 = 1/3} = 0 := by
  have h : (volume : Measure ℂ) (triangleCoordinate '' {p | p.val.2 = 1/3}) = 0 := by
    refine measure_mono_null ?_ (line_null 0 1 (Real.sqrt 3 / 6) (by simp))
    rintro _ ⟨p, hp, rfl⟩
    change p.val.2 = 1/3 at hp
    change 0 * _ + 1 * (triangleCoordinate p).im = _
    rw [coordinate_im, hp]; ring
  rw [triangleArea_apply, h, mul_zero]

theorem vertex_line_null : triangleArea {p | p.val.1 + p.val.2 = 1/3} = 0 := by
  have h : (volume : Measure ℂ) (triangleCoordinate '' {p | p.val.1 + p.val.2 = 1/3}) = 0 := by
    refine measure_mono_null ?_ (line_null (Real.sqrt 3) 1 (Real.sqrt 3 / 3) (by simp))
    rintro _ ⟨p, hp, rfl⟩
    change p.val.1 + p.val.2 = 1/3 at hp
    change _ * (triangleCoordinate p).re + 1 * (triangleCoordinate p).im = _
    rw [coordinate_im, coordinate_re]
    linear_combination Real.sqrt 3 * hp
  rw [triangleArea_apply, h, mul_zero]

#print axioms triangleArea_probability
#print axioms vertex_line_null
end CriticalFK.P84
