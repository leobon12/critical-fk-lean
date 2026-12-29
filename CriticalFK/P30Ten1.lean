import CriticalFK.P30Lin
import CriticalFK.P30Sph
import CriticalFK.P30QuadEL
import CriticalFK.P30Cont

/-! P30: rectangles as quadrilaterals; the reading of a homeomorphism of the sphere on a small
rectangle is the modulus of a planar quadrilateral; its limit along a uniformly convergent
sequence. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- The square onto the closed rectangle of length `L` and width one. -/
def zeta (L : ℝ) (v : ℂ) : C(Square, ℂ) :=
  ⟨fun s => rpt L v (((s.1 : ℝ) - 1 / 2) * L) ((s.2 : ℝ) - 1 / 2), by unfold rpt; fun_prop⟩

theorem zeta_apply (L : ℝ) (v : ℂ) (s : Square) :
    zeta L v s = ((((s.1 : ℝ) - 1 / 2) * L : ℝ) : ℂ) * v +
      (((s.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * (Complex.I * v) := rfl

theorem zeta_inj {L : ℝ} (hL : 0 < L) {v : ℂ} (hv : v ≠ 0) : Function.Injective (zeta L v) := by
  intro s t h
  rw [zeta_apply, zeta_apply] at h
  have h1 : ((((s.1 : ℝ) - 1 / 2) * L : ℝ) : ℂ) + (((s.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.I =
      ((((t.1 : ℝ) - 1 / 2) * L : ℝ) : ℂ) + (((t.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.I :=
    mul_right_cancel₀ hv (by linear_combination h)
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    zero_add] at hr hi
  have e1 : (s.1 : ℝ) = t.1 := by
    have := mul_right_cancel₀ hL.ne' hr; linarith
  exact Prod.ext (Subtype.ext e1) (Subtype.ext (by linarith))

theorem zeta_image {L : ℝ} (hL : 0 < L) (v x : ℂ) (r : ℝ) :
    (fun s => x + (r : ℂ) * zeta L v s) '' sqO = S16.rectangle x r L v ∧
    (fun s => x + (r : ℂ) * zeta L v s) '' sqS 2 = S16.rectangleEnd x r L v (-1) ∧
    (fun s => x + (r : ℂ) * zeta L v s) '' sqS 0 = S16.rectangleEnd x r L v 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext z; constructor
    · rintro ⟨s, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨_, ⟨by nlinarith, by nlinarith⟩, _, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      have h1 : a / L + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
        have : a / L * L = a := div_mul_cancel₀ a hL.ne'
        constructor <;> nlinarith [ha.1, ha.2]
      have h2 : b + 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      refine ⟨(⟨a / L + 1 / 2, h1.1.le, h1.2.le⟩, ⟨b + 1 / 2, h2.1.le, h2.2.le⟩),
        ⟨h1.1, h1.2, h2.1, h2.2⟩, ?_⟩
      simp only [zeta_apply, add_sub_cancel_right, div_mul_cancel₀ a hL.ne']
  · ext z; constructor
    · rintro ⟨s, h, rfl⟩
      have h' : (s.1 : ℝ) = 0 := h
      refine ⟨(s.2 : ℝ) - 1 / 2, ⟨by linarith [s.2.2.1], by linarith [s.2.2.2]⟩, ?_⟩
      simp only [zeta_apply, h']; congr 5; ring
    · rintro ⟨b, hb, rfl⟩
      refine ⟨(⟨0, by norm_num⟩, ⟨b + 1 / 2, by linarith [hb.1], by linarith [hb.2]⟩), rfl, ?_⟩
      simp only [zeta_apply, add_sub_cancel_right]; congr 5; ring
  · ext z; constructor
    · rintro ⟨s, h, rfl⟩
      have h' : (s.1 : ℝ) = 1 := h
      refine ⟨(s.2 : ℝ) - 1 / 2, ⟨by linarith [s.2.2.1], by linarith [s.2.2.2]⟩, ?_⟩
      simp only [zeta_apply, h']; congr 5; ring
    · rintro ⟨b, hb, rfl⟩
      refine ⟨(⟨1, by norm_num⟩, ⟨b + 1 / 2, by linarith [hb.1], by linarith [hb.2]⟩), rfl, ?_⟩
      simp only [zeta_apply, add_sub_cancel_right]; congr 5; ring

/-- The long crossings of a quadrilateral by its parametrization. -/
theorem crossings_true (q : Quadrilateral ℂ) :
    q.crossings true = crossingFamily (q.map '' sqO) (q.map '' sqS 2) (q.map '' sqS 0) := by
  have s0 : q.side true true = q.map '' sqS 0 := by simp [Quadrilateral.side, sqS]
  have s2 : q.side true false = q.map '' sqS 2 := by simp [Quadrilateral.side, sqS]
  rw [Quadrilateral.crossings, s0, s2]; rfl

theorem mapped_crossing (f : ST2.Sphere ≃ₜ ST2.Sphere) (U E F : Set ST2.Sphere) :
    S16.mappedFamily f (crossingFamily U E F) = crossingFamily (f '' U) (f '' E) (f '' F) := by
  ext η; constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨mem_image_of_mem f hγ.1, mem_image_of_mem f hγ.2.1,
      fun t h0 h1 => mem_image_of_mem f (hγ.2.2 t h0 h1)⟩
  · intro hη
    have back : ∀ {W : Set ST2.Sphere} {y : ST2.Sphere}, y ∈ f '' W → f.symm y ∈ W := by
      rintro W _ ⟨z, hz, rfl⟩; rwa [f.symm_apply_apply]
    refine ⟨⟨fun t => f.symm (η t), f.symm.continuous.comp η.continuous⟩,
      ⟨back hη.1, back hη.2.1, fun t h0 h1 => back (hη.2.2 t h0 h1)⟩, ?_⟩
    ext t; exact f.apply_symm_apply (η t)

/-- The reading of a homeomorphism on a rectangle whose image avoids the pole. -/
theorem imageEL_eq (f : ST2.Sphere ≃ₜ ST2.Sphere) {L : ℝ} (hL : 0 < L) (v x : ℂ) (r : ℝ)
    {q : Quadrilateral ℂ} (hq : ∀ s, pt (q.map s) = f (pt (x + (r : ℂ) * zeta L v s))) :
    S16.imageEL f (S16.rectangleFamily x r L v) = extremalLength volume (q.crossings true) := by
  obtain ⟨h1, h2, h3⟩ := zeta_image hL v x r
  have key : ∀ W : Set Square, (f '' (pt '' ((fun s => x + (r : ℂ) * zeta L v s) '' W)) :
      Set ST2.Sphere) = pt '' (q.map '' W) := fun W => by
    rw [image_image, image_image, image_image]
    exact image_congr fun s _ => (hq s).symm
  rw [S16.imageEL, S16.rectangleFamily, mapped_crossing, ← h1, ← h2, ← h3, key, key, key,
    extremalLength_pt, crossings_true]

/-- Composition with a map which is continuous along the compact limit. -/
theorem tendstoUniformly_comp {α β γ : Type*} [TopologicalSpace α] [CompactSpace α]
    [UniformSpace β] [UniformSpace γ] {F : ℕ → α → β} {f : α → β} (hf : Continuous f)
    (h : TendstoUniformly F f atTop) {G : β → γ} (hG : ∀ a, ContinuousAt G (f a)) :
    TendstoUniformly (fun n a => G (F n a)) (fun a => G (f a)) atTop := by
  intro u hu
  have h1 := (isCompact_range hf).uniformContinuousAt_of_continuousAt G
    (by rintro _ ⟨a, rfl⟩; exact hG a) hu
  filter_upwards [h _ h1] with n hn a
  exact hn a (mem_range_self a)

/-- **First limit**: along a uniformly convergent sequence of homeomorphisms. -/
theorem tendsto_reading {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) {L : ℝ} (hL : 0 < L) {v : ℂ} (hv : v ≠ 0)
    (x : ℂ) {r : ℝ} (hr : 0 < r) (hp : ∀ s, g (pt (x + (r : ℂ) * zeta L v s)) ≠ pole)
    {q : Quadrilateral ℂ} (hq : ∀ s, q.map s = val (g (pt (x + (r : ℂ) * zeta L v s)))) :
    Tendsto (fun n => S16.imageEL (f n) (S16.rectangleFamily x r L v)) atTop
      (𝓝 (extremalLength volume (q.crossings true))) := by
  let e : Square → ST2.Sphere := fun s => pt (x + (r : ℂ) * zeta L v s)
  have he : Continuous e := isOpenEmbedding_pt.continuous.comp (by fun_prop)
  have hei : Function.Injective e := fun s t h => by
    have h1 : x + (r : ℂ) * zeta L v s = x + (r : ℂ) * zeta L v t := isOpenEmbedding_pt.injective h
    exact zeta_inj hL hv (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
      (add_left_cancel h1))
  have hu : TendstoUniformly (fun n s => f n (e s)) (fun s => g (e s)) atTop := hfg.comp e
  have hge : Continuous fun s => g (e s) := g.continuous.comp he
  -- the pole is avoided from some index on
  have hav : ∀ᶠ n in atTop, ∀ s, f n (e s) ≠ pole := by
    obtain ⟨δ, hδ, hd⟩ := (isCompact_range hge).exists_thickening_subset_open
      (isClosed_singleton (x := (pole : ST2.Sphere))).isOpen_compl
      (by rintro _ ⟨s, rfl⟩; exact hp s)
    filter_upwards [Metric.tendstoUniformly_iff.1 hu δ hδ] with n hn s
    have : f n (e s) ∈ Metric.thickening δ (range fun s => g (e s)) :=
      Metric.mem_thickening_iff.2 ⟨_, mem_range_self s, by rw [dist_comm]; exact hn s⟩
    exact hd this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hav
  have hav' : ∀ n s, f (n + N) (e s) ≠ pole := fun n => hN _ (Nat.le_add_left _ _)
  have cq : ∀ (h : ST2.Sphere ≃ₜ ST2.Sphere), (∀ s, h (e s) ≠ pole) →
      Continuous fun s => val (h (e s)) := fun h hh => continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (f := fun s => h (e s)) (continuousAt_val (hh s))
      (h.continuous.comp he).continuousAt
  let Q : ℕ → Quadrilateral ℂ := fun n => ⟨⟨fun s => val (f (n + N) (e s)), cq _ (hav' n)⟩⟩
  have inj : ∀ (h : ST2.Sphere ≃ₜ ST2.Sphere), (∀ s, h (e s) ≠ pole) →
      Function.Injective fun s => val (h (e s)) := fun h hh s t hst => by
    have h1 : val (h (e s)) = val (h (e t)) := hst
    have := congrArg pt h1
    rw [pt_val (hh s), pt_val (hh t)] at this
    exact hei (h.injective this)
  have hqm : (q.map : Square → ℂ) = fun s => val (g (e s)) := funext hq
  have hlim : TendstoUniformly (fun n => ((Q n).map : Square → ℂ)) q.map atTop := by
    rw [hqm]
    have h1 := tendstoUniformly_comp hge hu (G := val) fun s => continuousAt_val (hp s)
    intro u hu'
    exact (tendsto_add_atTop_nat N).eventually (h1 u hu')
  have hqJ : q.Jordan := by rw [Quadrilateral.Jordan, hqm]; exact inj g hp
  have main := quad_continuity Q q (fun n => inj _ (hav' n)) hqJ hlim true
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  refine main.congr fun n => (imageEL_eq (f (n + N)) hL v x r (q := Q n) fun s => ?_).symm
  exact pt_val (hav' n s)

end CriticalFK.P30
