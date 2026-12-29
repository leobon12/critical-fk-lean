import CriticalFK.P149FiberCover
import IGBlueprint.Lib.N27_1_SlitSides
import IGBlueprint.Lib.N34_4BounceCorner
import Mathlib.Topology.Baire.Lemmas

/-! Embedded arcs and circles in the source sphere have empty interior.
The obstruction is elementary: an antipodal pair on a small circle has
the same value under every continuous real-valued function on a disk. -/

noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P149
open S07

theorem not_injOn_real_ball {f : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (ball c r)) : ¬ InjOn f (ball c r) := by
  intro hi
  let w : ℝ → ℂ := fun θ => ((r / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)
  have hw : ∀ θ, ‖w θ‖ = r / 2 := by
    intro θ
    simp [w, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hm₁ : ∀ θ, c + w θ ∈ ball c r := fun θ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
    linarith
  have hm₂ : ∀ θ, c - w θ ∈ ball c r := fun θ => by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hw]
    linarith
  have hwc : Continuous w := by fun_prop
  let g : ℝ → ℝ := fun θ => f (c + w θ) - f (c - w θ)
  have hg : Continuous g :=
    (hf.comp_continuous (continuous_const.add hwc) hm₁).sub
      (hf.comp_continuous (continuous_const.sub hwc) hm₂)
  have hwpi : w Real.pi = -w 0 := by
    simp only [w, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  have hgpi : g Real.pi = -g 0 := by
    simp only [g, hwpi, sub_neg_eq_add]
    ring
  obtain ⟨θ, _, hθ⟩ : ∃ θ ∈ uIcc 0 Real.pi, g θ = 0 := by
    apply intermediate_value_uIcc hg.continuousOn
    rw [hgpi, mem_uIcc]
    rcases le_total (g 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  have he : c + w θ = c - w θ := hi (hm₁ θ) (hm₂ θ) (sub_eq_zero.mp hθ)
  have hw0 : w θ = 0 := by linear_combination he / 2
  have := hw θ
  rw [hw0, norm_zero] at this
  linarith

/-- A compact set admitting a continuous injective real coordinate cannot
have an image with interior under an embedding into the sphere. -/
theorem compact_real_image_interior {X : Type} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → AuxiliarySphere}
    (hf : ContinuousOn f K) (hi : InjOn f K) (a : X → ℝ)
    (ha : ContinuousOn a K) (hai : InjOn a K) : interior (f '' K) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := OnePoint.denseRange_coe.exists_mem_open isOpen_interior
    (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.preimage OnePoint.continuous_coe).mem_nhds hz)
  have hsub : ∀ y ∈ ball z r, OnePoint.some y ∈ f '' K :=
    fun y hy => interior_subset (hball hy)
  letI : Nonempty X := ⟨(hsub z (mem_ball_self hr)).choose⟩
  let g : ℂ → X := fun y => Function.invFunOn f K (OnePoint.some y)
  have hg : ∀ y ∈ ball z r, g y ∈ K ∧ f (g y) = OnePoint.some y := by
    intro y hy
    exact ⟨Function.invFunOn_mem (hsub y hy), Function.invFunOn_eq (hsub y hy)⟩
  have hgc : ContinuousOn g (ball z r) :=
    IGBlueprint.Lib.N27_1.Q025.continuousOn_of_injective_lift hK hf hi
      (fun y hy => (hg y hy).1) OnePoint.continuous_coe.continuousOn
      (fun y hy => (hg y hy).2)
  apply not_injOn_real_ball hr (ha.comp hgc (fun y hy => (hg y hy).1))
  intro x hx y hy he
  apply OnePoint.coe_injective
  rw [← (hg x hx).2, ← (hg y hy).2]
  exact congrArg f (hai (hg x hx).1 (hg y hy).1 he)

theorem arc_image_interior {f : ℝ → AuxiliarySphere}
    (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1)) :
    interior (f '' Icc 0 1) = ∅ :=
  compact_real_image_interior isCompact_Icc hf hi id continuousOn_id (injOn_id _)

theorem circle_image_interior {f : ℂ → AuxiliarySphere} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (sphere c r)) (hi : InjOn f (sphere c r)) :
    interior (f '' sphere c r) = ∅ := by
  have hp : c + (r : ℂ) ∈ sphere c r := by
    simp [mem_sphere, dist_eq_norm, abs_of_pos hr]
  have hm : c - (r : ℂ) ∈ sphere c r := by
    simp [mem_sphere, dist_eq_norm, abs_of_pos hr]
  have hpm : c + (r : ℂ) ≠ c - (r : ℂ) := by
    intro he
    have he' := congrArg Complex.re he
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at he'
    linarith
  obtain ⟨u, v, hu, hv, _, huv⟩ :=
    IGBlueprint.Lib.N34_4.two_circle_arcs hr hp hm hpm
  have huS : MapsTo u (Icc 0 1) (sphere c r) := fun t ht =>
    huv ▸ Or.inl (mem_image_of_mem u ht)
  have hvS : MapsTo v (Icc 0 1) (sphere c r) := fun t ht =>
    huv ▸ Or.inr (mem_image_of_mem v ht)
  have huc := hf.comp hu.1 huS
  have hvc := hf.comp hv.1 hvS
  have hu0 := arc_image_interior huc (hi.comp hu.2.1 huS)
  have hv0 := arc_image_interior hvc (hi.comp hv.2.1 hvS)
  rw [← huv, image_union, ← image_comp, ← image_comp]
  rw [interior_union_isClosed_of_interior_empty
    (isCompact_Icc.image_of_continuousOn huc).isClosed hv0, hu0]

end CriticalFK.P149
