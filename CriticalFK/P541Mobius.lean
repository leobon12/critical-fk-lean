import CriticalFK.P515Ring
import CriticalFK.P30Conf
import CriticalFK.P30Ten1
import CriticalFK.S16DefsConformal
import CriticalFK.P703Quad

/-! P541: Möbius invariance of the extremal length on the sphere, for families of planar curves. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.P30 CriticalFK.P515

/-- A Möbius map read on the plane. -/
def mob (M : ST2.Sphere ≃ₜ ST2.Sphere) : C(ℂ, ST2.Sphere) :=
  ⟨fun z => M (pt z), M.continuous.comp isOpenEmbedding_pt.continuous⟩

theorem affine_EL {α β : ℂ} (hα : α ≠ 0) (Γ : Set (Curve ℂ)) :
    extremalLength volume ((fun γ : Curve ℂ => (⟨fun z => α * z + β, by fun_prop⟩ : C(ℂ, ℂ)).comp γ) '' Γ) =
      extremalLength volume Γ := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => α * z + β) univ := by fun_prop
  have hi : InjOn (fun z : ℂ => α * z + β) univ := fun x _ y _ h => by
    have h' : α * x + β = α * y + β := h
    exact mul_left_cancel₀ hα (add_right_cancel h')
  refine (holoChart isOpen_univ hd hi).extremalLength_eq exists_density_univ exists_density_univ ?_ ?_
  · intro γ hγ
    exact ⟨_, ⟨γ, hγ, rfl⟩, fun t _ _ => ⟨mem_univ _, (holoChart_g isOpen_univ hd hi (mem_univ _)).symm⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, fun t _ _ => ⟨mem_univ _, (holoChart_g isOpen_univ hd hi (mem_univ _)).symm⟩⟩

theorem EL_fwd (p : ℂ) (Δ : Set (Curve ℂ)) :
    extremalLength (X := ST2.Sphere) roundArea ((fun γ : Curve ℂ => (fwdC p).comp γ) '' Δ) =
      extremalLength volume Δ := by
  refine (chartG p).extremalLength_eq exists_density_univ exists_densityG ?_ ?_
  · intro γ hγ
    exact ⟨_, ⟨γ, hγ, rfl⟩, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, fun t _ _ => ⟨mem_univ _, rfl⟩⟩

/-- The standard chart as a continuous map. -/
def ptC : C(ℂ, ST2.Sphere) := ⟨pt, isOpenEmbedding_pt.continuous⟩

section
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem EL_ptC' (Δ : Set (Curve ℂ)) :
    extremalLength (X := ST2.Sphere) roundArea ((fun γ : Curve ℂ => ptC.comp γ) '' Δ) =
      extremalLength volume Δ := by
  refine sphChart.extremalLength_eq exists_density_univ exists_density_round ?_ ?_
  · intro γ hγ
    exact ⟨_, ⟨γ, hγ, rfl⟩, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, fun t _ _ => ⟨mem_univ _, rfl⟩⟩

end

theorem EL_ptC (Δ : Set (Curve ℂ)) :
    extremalLength (X := ST2.Sphere) roundArea ((fun γ : Curve ℂ => ptC.comp γ) '' Δ) =
      extremalLength volume Δ :=
  (P703.EL_metric _ _).symm.trans (EL_ptC' Δ)

/-- A Möbius map is an affine map followed by one of the two standard charts of the round sphere. -/
theorem exists_chart_of_mobius {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M) :
    ∃ (C : C(ℂ, ST2.Sphere)) (α β : ℂ), α ≠ 0 ∧ (C = ptC ∨ ∃ p, C = fwdC p) ∧
      ∀ z, M (pt z) = C (α * z + β) := by
  obtain ⟨a, b, c, d, hd, hm⟩ := hM
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := by rintro rfl; simp at hd
    have hd' : d ≠ 0 := by rintro rfl; simp at hd
    refine ⟨ptC, a / d, b / d, div_ne_zero ha hd', Or.inl rfl, fun z => ?_⟩
    rw [hm]
    change P10.frac a b 0 d (pt z) = pt (a / d * z + b / d)
    rw [P10.frac_pt, ite_eq_right (by simpa using hd')]
    refine congrArg pt ?_
    rw [zero_mul, zero_add]; field_simp
  · have hd' : b * c - a * d ≠ 0 := fun h => hd (by linear_combination -h)
    refine ⟨fwdC (a / c), c ^ 2 / (b * c - a * d), c * d / (b * c - a * d),
      div_ne_zero (pow_ne_zero 2 hc) hd', Or.inr ⟨_, rfl⟩, fun z => ?_⟩
    rw [hm]
    change P10.frac a b c d (pt z) = fwd (a / c) (c ^ 2 / (b * c - a * d) * z + c * d / (b * c - a * d))
    have e : c ^ 2 / (b * c - a * d) * z + c * d / (b * c - a * d) = c * (c * z + d) / (b * c - a * d) := by
      field_simp
    rw [P10.frac_pt, e, fwd]
    by_cases hz : c * z + d = 0
    · rw [ite_eq_left hz, ite_eq_left (by rw [hz]; simp)]
    · rw [ite_eq_right hz, ite_eq_right (div_ne_zero (mul_ne_zero hc hz) hd')]
      refine congrArg pt ?_
      rw [inv_div, div_add_div _ _ hc (mul_ne_zero hc hz), div_eq_div_iff hz (mul_ne_zero hc (mul_ne_zero hc hz))]
      ring

/-- **Möbius invariance.** -/
theorem EL_mobius {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M) (Γ : Set (Curve ℂ)) :
    extremalLength (X := ST2.Sphere) roundArea ((fun γ : Curve ℂ => (mob M).comp γ) '' Γ) =
      extremalLength volume Γ := by
  obtain ⟨C, α, β, hα, hC, h⟩ := exists_chart_of_mobius hM
  have e : (fun γ : Curve ℂ => (mob M).comp γ) '' Γ = (fun γ : Curve ℂ => C.comp γ) ''
      ((fun γ : Curve ℂ => (⟨fun z => α * z + β, by fun_prop⟩ : C(ℂ, ℂ)).comp γ) '' Γ) := by
    rw [image_image]
    refine image_congr fun γ _ => ContinuousMap.ext fun t => h _
  rw [e, ← affine_EL (β := β) hα Γ]
  rcases hC with rfl | ⟨p, rfl⟩
  · exact EL_ptC _
  · exact EL_fwd p _

/-- Crossings of pictures of planar sets are pictures of crossings. -/
theorem crossing_lift (U E F : Set ℂ) :
    crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F) =
      (fun γ : Curve ℂ => ptC.comp γ) '' crossingFamily U E F := by
  ext γ; constructor
  · rintro ⟨h0, h1, h2⟩
    have hr : ∀ t, γ t ∈ range (pt : ℂ → ST2.Sphere) := by
      intro t
      rcases eq_or_lt_of_le t.2.1 with h | h
      · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
        rw [this]; exact image_subset_range _ _ h0
      rcases eq_or_lt_of_le t.2.2 with h' | h'
      · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
        rw [this]; exact image_subset_range _ _ h1
      · exact image_subset_range _ _ (h2 t h h')
    have hne : ∀ t, γ t ≠ pole := fun t => by
      have := hr t; rw [range_pt] at this; exact this
    let p : Curve ℂ := ⟨fun t => val (γ t), continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := val) (f := γ) (continuousAt_val (hne t)) γ.continuous.continuousAt⟩
    have back : ∀ {W : Set ℂ} {t : Time}, γ t ∈ (pt '' W : Set ST2.Sphere) → p t ∈ W := by
      rintro W t ⟨z, hz, e⟩
      have : p t = z := by change val (γ t) = z; rw [← e]; rfl
      rwa [this]
    exact ⟨p, ⟨back h0, back h1, fun t a b => back (h2 t a b)⟩, ContinuousMap.ext fun t => pt_val (hne t)⟩
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    exact ⟨⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩, fun t a b => ⟨_, h2 t a b, rfl⟩⟩

theorem imageEL_mobius {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M) (U E F : Set ℂ) :
    S16.imageEL M (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) =
      extremalLength volume (crossingFamily U E F) := by
  rw [← EL_mobius hM, crossing_lift, S16.imageEL,
    S16.mappedFamily, image_image]
  exact P703.EL_metric _ _

end CriticalFK.P541
