import CriticalFK.P541Mobius
import CriticalFK.P30Ten2
import CriticalFK.P46PlanarCharts
import CriticalFK.I01StatementsConformalBridge

/-! P541: the rectangle germs of L8.2 (pp. 144--149) for the exact maps, read off from the convergence of the charts.
The profile of a rectangle is a constant which depends on the aspect ratio only, so the germ is trivial and the
rotation can be taken to be the identity. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.I01

/-- The extremal length of the plane rectangle of ratio L. -/
def flat (L : ℝ) : ℝ≥0∞ := extremalLength volume (crossingFamily (S16.rectangle 0 1 L 1)
  (S16.rectangleEnd 0 1 L 1 (-1)) (S16.rectangleEnd 0 1 L 1 1))

theorem rect_image (x : ℂ) (r : ℝ) (L : ℝ) (v : ℂ) :
    S16.rectangle x r L v = (fun z => (r : ℂ) * v * z + x) '' S16.rectangle 0 1 L 1 ∧
    ∀ σ, S16.rectangleEnd x r L v σ = (fun z => (r : ℂ) * v * z + x) '' S16.rectangleEnd 0 1 L 1 σ := by
  constructor
  · ext z; constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨_, ⟨s, hs, t, ht, rfl⟩, ?_⟩
      simp; ring
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      refine ⟨s, hs, t, ht, ?_⟩
      simp; ring
  · intro σ; ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
      simp; ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp; ring

/-- Crossings of affine pictures. -/
theorem crossing_affine {α : ℂ} (hα : α ≠ 0) (β : ℂ) (U E F : Set ℂ) :
    extremalLength volume (crossingFamily ((fun z => α * z + β) '' U) ((fun z => α * z + β) '' E)
      ((fun z => α * z + β) '' F)) = extremalLength volume (crossingFamily U E F) := by
  rw [← affine_EL (β := β) hα (crossingFamily U E F)]
  refine congrArg _ (Set.ext fun γ => ⟨?_, ?_⟩)
  · rintro ⟨h0, h1, h2⟩
    let p : Curve ℂ := ⟨fun t => α⁻¹ * (γ t - β), by fun_prop⟩
    have back : ∀ {W : Set ℂ} {t : Time}, γ t ∈ (fun z => α * z + β) '' W → p t ∈ W := by
      rintro W t ⟨z, hz, e⟩
      have : p t = z := by
        change α⁻¹ * (γ t - β) = z
        rw [← e]; field_simp; ring
      rwa [this]
    refine ⟨p, ⟨back h0, back h1, fun t a b => back (h2 t a b)⟩, ContinuousMap.ext fun t => ?_⟩
    change α * (α⁻¹ * (γ t - β)) + β = γ t
    field_simp; ring
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    exact ⟨⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩, fun t a b => ⟨_, h2 t a b, rfl⟩⟩

theorem imageEL_rect {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M) (x : ℂ) {r : ℝ} (hr : 0 < r) (L : ℝ)
    {v : ℂ} (hv : v ≠ 0) : S16.imageEL M (S16.rectangleFamily x r L v) = flat L := by
  have h := imageEL_mobius hM (S16.rectangle x r L v) (S16.rectangleEnd x r L v (-1)) (S16.rectangleEnd x r L v 1)
  refine Eq.trans h ?_
  rw [(rect_image x r L v).1, (rect_image x r L v).2, (rect_image x r L v).2]
  exact crossing_affine (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hv) x _ _ _

theorem axis_ne (i : Fin 4) : S16.axis i ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [P30.norm_axis i]; exact one_ne_zero)

/-- The profile of a convergent sequence. -/
theorem profile_eq {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M)
    (h : TendstoUniformly (fun n => f n) M atTop) (z : ℂ) (k N : ℕ) (i : Fin 4) :
    S16.rectangleProfile f z k N i = flat ((N : ℝ) + 1) := by
  have := P703.tendsto_imageEL h z (axis_ne i) (r := fun _ => 1 / ((k : ℝ) + 1)) (L := fun _ => (N : ℝ) + 1)
    (fun _ => by positivity) (fun _ => by positivity) (by positivity) (by positivity) tendsto_const_nhds tendsto_const_nhds
  rw [S16.rectangleProfile, this.limsup_eq, imageEL_rect hM z (by positivity) _ (axis_ne i)]

/-- The reading of one rectangle is a Borel function of the chart, on the homeomorphisms. -/
theorem measurable_imageEL {Ω : Type} [MeasurableSpace Ω] {F : Ω → ST2.Sphere ≃ₜ ST2.Sphere}
    (hF : @Measurable Ω C(ST2.Sphere, ST2.Sphere) inferInstance (borel _) fun ω => ⟨F ω, (F ω).continuous⟩)
    (x : ℂ) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) {v : ℂ} (hv : v ≠ 0) :
    Measurable fun ω => S16.imageEL (F ω) (S16.rectangleFamily x r L v) := by
  let _ : MeasurableSpace C(ST2.Sphere, ST2.Sphere) := borel _
  have _ : BorelSpace C(ST2.Sphere, ST2.Sphere) := ⟨rfl⟩
  let H : Set C(ST2.Sphere, ST2.Sphere) := {a | ∃ h : ST2.Sphere ≃ₜ ST2.Sphere, a = ⟨h, h.continuous⟩}
  let R : H → ℝ≥0∞ := fun a => S16.imageEL a.2.choose (S16.rectangleFamily x r L v)
  have hR : Continuous R := by
    rw [continuous_iff_seqContinuous]
    intro a b hab
    refine P703.tendsto_imageEL ?_ x hv (fun _ => hr) (fun _ => hL) hr hL tendsto_const_nhds tendsto_const_nhds
    have h1 := (continuous_subtype_val.tendsto b).comp hab
    have h2 : Tendsto (fun n => (⟨(a n).2.choose, (a n).2.choose.continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop
        (𝓝 ⟨b.2.choose, b.2.choose.continuous⟩) := by
      rw [← b.2.choose_spec]
      exact h1.congr fun n => (a n).2.choose_spec
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 h2
  have hFm : Measurable fun ω => (⟨⟨F ω, (F ω).continuous⟩, F ω, rfl⟩ : H) := hF.subtype_mk
  convert hR.measurable.comp hFm using 1
  funext ω
  have h3 : (⟨⟨F ω, (F ω).continuous⟩, F ω, rfl⟩ : H).2.choose = F ω := by
    have := (⟨⟨F ω, (F ω).continuous⟩, F ω, rfl⟩ : H).2.choose_spec
    ext p
    exact (DFunLike.congr_fun this p).symm
  change _ = S16.imageEL _ _
  rw [h3]

theorem rectangles_of_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {M : Ω → ST2.Sphere ≃ₜ ST2.Sphere}
    (hf : ∀ n, @Measurable Ω C(ST2.Sphere, ST2.Sphere) inferInstance (borel _)
      fun ω => ⟨f ω n, (f ω n).continuous⟩)
    (h : ∀ᵐ ω ∂P, ST2.IsMobius (M ω) ∧ TendstoUniformly (fun n => f ω n) (M ω) atTop) (z : ℂ) :
    S16.TrivialRotatingGerm P (fun ω => S16.rectangleProfile (f ω) z) := by
  have hall : ∀ᵐ ω ∂P, ∀ k N i, S16.rectangleProfile (f ω) z k N i = flat ((N : ℝ) + 1) :=
    h.mono fun ω hω k N i => profile_eq hω.1 hω.2 z k N i
  refine ⟨?_, fun B hB => ?_, id, measurable_id, by simp [Measure.AbsolutelyContinuous.refl],
    by simp [Measure.AbsolutelyContinuous.refl], hall.mono fun ω hω k N i => ?_⟩
  · refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun N => measurable_pi_iff.2 fun i => ?_
    exact Measurable.limsup fun n => measurable_imageEL (hf n) z (by positivity) (by positivity) (axis_ne i)
  · -- one coordinate block of the germ is almost surely constant
    rw [S16.rectangleGerm, MeasurableSpace.measurableSet_iInf] at hB
    obtain ⟨A, -, rfl⟩ := hB 0
    set c : ℕ → ℕ → Fin 4 → ℝ≥0∞ := fun k N _ => if (N + 2) * (0 + 1) ≤ k + 1 then flat ((N : ℝ) + 1) else 0
    have hc : ∀ᵐ ω ∂P, (fun k N i => if (N + 2) * (0 + 1) ≤ k + 1 then
        S16.rectangleProfile (f ω) z k N i else 0) = c := hall.mono fun ω hω => by
      funext k N i; simp only [hω, c]
    set g : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞ := fun ω k N i => if (N + 2) * (0 + 1) ≤ k + 1 then
        S16.rectangleProfile (f ω) z k N i else 0
    by_cases hA : c ∈ A
    · right
      have e : ∀ᵐ ω ∂P, ω ∈ g ⁻¹' A := hc.mono fun ω hω => by
        have h' : g ω = c := hω
        rw [mem_preimage, h']; exact hA
      exact (measure_congr (eventuallyEqSet_univ.2 e)).trans measure_univ
    · left
      have e : ∀ᵐ ω ∂P, ω ∉ g ⁻¹' A := hc.mono fun ω hω => by
        have h' : g ω = c := hω
        rw [mem_preimage, h']; exact hA
      exact (measure_congr (eventuallyEqSet_empty.2 e)).trans measure_empty
  · change S16.rectangleProfile (f ω) z k N i = S16.rectangleProfile (f ω) z k N (S16.quarterAxis i)
    rw [hω, hω]

/-- `I01.L8_2_rectangles` for one extraction, from the convergence of its coordinates. -/
theorem rectangles_of_converge {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ)
    (hx : IsEarlySpatialExtraction x T) (hb : ∀ᵐ ω ∂x.law, Function.Injective (x.marks ω))
    (h : ∀ᵐ ω ∂x.law, TendstoUniformly (fun j => x.coordinate ω j) (S16.prescribedNormalization (x.marks ω)) atTop)
    (z : ℂ) : S16.TrivialRotatingGerm x.law (fun ω => S16.rectangleProfile (x.coordinate ω) z) := by
  have := hx.1.2.1
  refine rectangles_of_tendsto (M := fun ω => S16.prescribedNormalization (x.marks ω)) hx.2.2.2.2.2 ?_ z
  filter_upwards [hb, h] with ω h1 h2
  exact ⟨P46.isMobius_symm _ (ST2.normalizingMap_spec h1).1, h2⟩

end CriticalFK.P541
