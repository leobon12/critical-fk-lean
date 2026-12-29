import CriticalFK.P515Ring
import CriticalFK.P30Ten1
import CriticalFK.S16DefsConformal

/-! P703: the extremal length of an embedded square on the sphere is continuous under uniform
convergence (from `P30.quad_continuity`, through a chart whose pole is off the square), and the
rectangle readings of S16 depend continuously on the map and on the size of the rectangle. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P703
open CriticalFK.S15 CriticalFK.P30 CriticalFK.P515

/-- Extremal length does not see which of the two metrics of the sphere is used. -/
theorem EL_metric (A : Measure ST2.Sphere) (Γ : Set (Curve ST2.Sphere)) :
    @extremalLength ST2.Sphere IGBlueprint.Lib.CurveBorel.sphMetric _ _ A Γ =
      extremalLength A Γ := by
  unfold extremalLength lineIntegral arcMeasure
  rw [hausdorff_metric]
  rfl

/-- The curves through the picture of the square, from the left side to the right side. -/
def through (a : C(Square, ST2.Sphere)) : Set (Curve ST2.Sphere) :=
  crossingFamily (a '' sqO) (a '' sqS 2) (a '' sqS 0)

/-- The square seen in the chart which omits `p`. -/
def pull (p : ℂ) (a : C(Square, ST2.Sphere)) (h : ∀ z, a z ≠ pt p) : C(Square, ℂ) :=
  ⟨fun z => bwd p (a z), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := bwd p) (f := a) (continuousAt_bwd (h z)) a.continuous.continuousAt⟩

theorem EL_pull {p : ℂ} {a : C(Square, ST2.Sphere)} (h : ∀ z, a z ≠ pt p) :
    extremalLength (X := ST2.Sphere) roundArea (through a) =
      extremalLength volume ((Quadrilateral.mk (pull p a h)).crossings true) := by
  rw [crossings_true]
  have e : ∀ z, fwd p (pull p a h z) = a z := fun z => fwd_bwd (h z)
  refine (chartG p).extremalLength_eq exists_density_univ exists_densityG (fun γ hγ => ?_)
    fun η hη => ?_
  · have key : ∀ {S : Set Square} {u : ℂ}, u ∈ pull p a h '' S → fwd p u ∈ a '' S := by
      rintro S _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (e z).symm⟩
    exact ⟨(fwdC p).comp γ, ⟨key hγ.1, key hγ.2.1, fun t h0 h1 => key (hγ.2.2 t h0 h1)⟩,
      fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · have hr : ∀ t, η t ∈ range a := by
      intro t
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · have : t = ⟨0, by norm_num⟩ := Subtype.ext h0.symm
        rw [this]; exact image_subset_range _ _ hη.1
      rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · have : t = ⟨1, by norm_num⟩ := Subtype.ext h1
        rw [this]; exact image_subset_range _ _ hη.2.1
      · exact image_subset_range _ _ (hη.2.2 t h0 h1)
    have hp : ∀ t, η t ≠ pt p := fun t => by
      obtain ⟨z, hz⟩ := hr t; rw [← hz]; exact h z
    have key : ∀ {S : Set Square} {y : ST2.Sphere}, y ∈ a '' S → bwd p y ∈ pull p a h '' S := by
      rintro S _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    exact ⟨⟨fun t => bwd p (η t), continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := bwd p) (f := η) (continuousAt_bwd (hp t))
        η.continuous.continuousAt⟩,
      ⟨key hη.1, key hη.2.1, fun t h0 h1 => key (hη.2.2 t h0 h1)⟩,
      fun t _ _ => ⟨mem_univ _, (fwd_bwd (hp t)).symm⟩⟩

/-- **Continuity of the extremal length of embedded squares on the sphere.** -/
theorem tendsto_through (a : ℕ → C(Square, ST2.Sphere)) (a₀ : C(Square, ST2.Sphere))
    (ha : ∀ n, Function.Injective (a n)) (h₀ : Function.Injective a₀) {p : ℂ}
    (hp : ∀ z, a₀ z ≠ pt p) (hlim : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n => extremalLength (X := ST2.Sphere) roundArea (through (a n))) atTop
      (𝓝 (extremalLength (X := ST2.Sphere) roundArea (through a₀))) := by
  have ho : IsOpen {b : C(Square, ST2.Sphere) | ∀ z, b z ≠ pt p} := by
    have h : {b : C(Square, ST2.Sphere) | ∀ z, b z ≠ pt p} =
        {b : C(Square, ST2.Sphere) | MapsTo b univ {pt p}ᶜ} := by
      ext b; simp [MapsTo]
    rw [h]
    exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_compl_singleton
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ho.mem_nhds hp))
  have hm : ∀ n z, a (n + N) z ≠ pt p := fun n => hN _ (Nat.le_add_left _ _)
  have inj : ∀ (b : C(Square, ST2.Sphere)) (h : ∀ z, b z ≠ pt p), Function.Injective b →
      (Quadrilateral.mk (pull p b h)).Jordan := fun b h hb x y e => hb (by
    have e' : bwd p (b x) = bwd p (b y) := e
    rw [← fwd_bwd (h x), ← fwd_bwd (h y), e'])
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  simp only [fun n => EL_pull (hm n), EL_pull hp]
  refine quad_continuity (fun n => ⟨pull p (a (n + N)) (hm n)⟩) ⟨pull p a₀ hp⟩
    (fun n => inj _ _ (ha _)) (inj _ _ h₀) ?_ true
  exact tendstoUniformly_comp a₀.continuous
    (ContinuousMap.tendsto_iff_tendstoUniformly.1 ((tendsto_add_atTop_iff_nat N).2 hlim))
    fun z => continuousAt_bwd (hp z)

/-- The picture of a rectangle under a homeomorphism, as an embedded square. -/
def pic (f : C(ST2.Sphere, ST2.Sphere)) (x : ℂ) (r L : ℝ) (v : ℂ) : C(Square, ST2.Sphere) :=
  f.comp ⟨fun s => pt (x + (r : ℂ) * zeta L v s), isOpenEmbedding_pt.continuous.comp (by fun_prop)⟩

theorem imageEL_pic (f : ST2.Sphere ≃ₜ ST2.Sphere) {L : ℝ} (hL : 0 < L) (v x : ℂ) (r : ℝ) :
    S16.imageEL f (S16.rectangleFamily x r L v) =
      extremalLength (X := ST2.Sphere) roundArea (through (pic ⟨f, f.continuous⟩ x r L v)) := by
  obtain ⟨h1, h2, h3⟩ := zeta_image hL v x r
  have key : ∀ W : Set Square, (f '' (pt '' ((fun s => x + (r : ℂ) * zeta L v s) '' W)) :
      Set ST2.Sphere) = pic ⟨f, f.continuous⟩ x r L v '' W := fun W => by
    rw [image_image, image_image]; rfl
  rw [S16.imageEL, S16.rectangleFamily, mapped_crossing, ← h1, ← h2, ← h3, key, key, key]
  exact EL_metric _ _

theorem pic_injective (f : ST2.Sphere ≃ₜ ST2.Sphere) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {v : ℂ}
    (hv : v ≠ 0) (x : ℂ) : Function.Injective (pic ⟨f, f.continuous⟩ x r L v) := fun s t h => by
  have h1 : f (pt (x + (r : ℂ) * zeta L v s)) = f (pt (x + (r : ℂ) * zeta L v t)) := h
  exact zeta_inj hL hv (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
    (add_left_cancel (isOpenEmbedding_pt.injective (f.injective h1))))

theorem exists_off (f : ST2.Sphere ≃ₜ ST2.Sphere) (x : ℂ) (r L : ℝ) (v : ℂ) :
    ∃ p : ℂ, ∀ s, pic ⟨f, f.continuous⟩ x r L v s ≠ pt p := by
  have hc : IsCompact (range fun s : Square => x + (r : ℂ) * zeta L v s) :=
    isCompact_range (by fun_prop)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have off : ∀ w : ℂ, R < ‖w‖ → ∀ s, pic ⟨f, f.continuous⟩ x r L v s ≠ f (pt w) := by
    intro w hw s e
    have e1 : f (pt (x + (r : ℂ) * zeta L v s)) = f (pt w) := e
    have e2 := isOpenEmbedding_pt.injective (f.injective e1)
    have e3 := hR ⟨s, rfl⟩
    simp only [e2, mem_closedBall_zero_iff] at e3
    linarith
  let w : ℝ → ℂ := fun t => ((|R| + t : ℝ) : ℂ)
  have hw : ∀ t : ℝ, 0 < t → R < ‖w t‖ := fun t ht => by
    simp only [w, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]
  have h12 : w 1 ≠ w 2 := fun e => by
    have := Complex.ofReal_injective e; linarith
  obtain ⟨t, ht, hp⟩ : ∃ t : ℝ, 0 < t ∧ f (pt (w t)) ≠ pole := by
    by_cases h : f (pt (w 1)) = pole
    · exact ⟨2, two_pos, fun e =>
        h12 (isOpenEmbedding_pt.injective (f.injective (h.trans e.symm)))⟩
    · exact ⟨1, one_pos, h⟩
  exact ⟨val (f (pt (w t))), fun s => by rw [pt_val hp]; exact off _ (hw t ht) s⟩

/-- **The rectangle readings are continuous in the map and in the size of the rectangle.** -/
theorem tendsto_imageEL {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) (x : ℂ) {v : ℂ} (hv : v ≠ 0)
    {r L : ℕ → ℝ} {r₀ L₀ : ℝ} (hr : ∀ n, 0 < r n) (hL : ∀ n, 0 < L n) (hr₀ : 0 < r₀)
    (hL₀ : 0 < L₀) (hrl : Tendsto r atTop (𝓝 r₀)) (hLl : Tendsto L atTop (𝓝 L₀)) :
    Tendsto (fun n => S16.imageEL (f n) (S16.rectangleFamily x (r n) (L n) v)) atTop
      (𝓝 (S16.imageEL g (S16.rectangleFamily x r₀ L₀ v))) := by
  obtain ⟨p, hp⟩ := exists_off g x r₀ L₀ v
  simp only [imageEL_pic g hL₀, fun n => imageEL_pic (f n) (hL n)]
  refine tendsto_through _ _ (fun n => pic_injective _ (hL n) (hr n) hv x)
    (pic_injective _ hL₀ hr₀ hv x) hp ?_
  have h1 : Tendsto (fun n => (⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop
      (𝓝 ⟨g, g.continuous⟩) := ContinuousMap.tendsto_iff_tendstoUniformly.2 hfg
  have h2 : Continuous fun q : ℝ × ℝ => (⟨fun s => pt (x + (q.1 : ℂ) * zeta q.2 v s),
      isOpenEmbedding_pt.continuous.comp (by fun_prop)⟩ : C(Square, ST2.Sphere)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine isOpenEmbedding_pt.continuous.comp ?_
    simp only [zeta_apply]
    fun_prop
  have h3 := (h2.tendsto (r₀, L₀)).comp (hrl.prodMk_nhds hLl)
  exact (ContinuousMap.continuous_comp'.tendsto (_, _)).comp (h3.prodMk_nhds h1)

end CriticalFK.P703
