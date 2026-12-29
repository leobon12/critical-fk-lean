import CriticalFK.P39Inside
import CriticalFK.P170Loops
import SupercriticalLQGUniqueness.Uniqueness.Objects.TubeLoops.Loop

/-! Elementary parametrization and separation facts used for Jordan-side stability. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P192
open ST3 InteractingSLE.WangWu QuantumZipper.CA.Topo

theorem loopOf_eq_of_range {f g : ParametrizedLoop}
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : range f = range g) :
    loopOf f = loopOf g := by
  let ef := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let eg := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  let e := (ef.trans (Homeomorph.setCongr hr)).trans eg.symm
  have he : g.comp ⟨e, e.continuous⟩ = f := by
    ext t
    have h := congrArg Subtype.val (eg.apply_symm_apply ((Homeomorph.setCongr hr) (ef t)))
    exact h
  apply Quot.sound
  apply le_antisymm _ (P12.frechet_nonneg f g)
  simpa only [he, dist_self] using P12.frechet_le f g e

def circleEquiv : LoopCircle ≃ₜ sphere (0 : ℂ) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans (Homeomorph.setCongr rfl)

def circleTour : ParametrizedLoop :=
  ⟨fun t => OnePoint.some (circleEquiv t : ℂ),
    OnePoint.continuous_coe.comp (continuous_subtype_val.comp circleEquiv.continuous)⟩

theorem circleTour_injective : Function.Injective circleTour :=
  OnePoint.coe_injective.comp (Subtype.val_injective.comp circleEquiv.injective)

theorem circleTour_range : range circleTour = OnePoint.some '' sphere (0 : ℂ) 1 := by
  change range ((OnePoint.some ∘ Subtype.val) ∘ circleEquiv) = _
  rw [circleEquiv.surjective.range_comp, range_comp, Subtype.range_coe]

def circleClock (t : unitInterval) : LoopCircle := (t : ℝ)

theorem circleClock_continuous : Continuous circleClock :=
  (AddCircle.continuous_mk' 1).comp continuous_subtype_val

theorem circleClock_surjective : Function.Surjective circleClock := by
  intro t
  have ht : t ∈ ((↑) : ℝ → LoopCircle) '' Icc 0 1 := by
    simpa using (show t ∈ ((↑) : ℝ → LoopCircle) '' Icc 0 (0 + 1) by
      rw [AddCircle.coe_image_Icc_eq]; trivial)
  obtain ⟨s, hs, hst⟩ := ht
  exact ⟨⟨s, hs⟩, hst⟩

theorem circleClock_closed : circleClock 0 = circleClock 1 := by
  change ((0 : ℝ) : LoopCircle) = ((1 : ℝ) : LoopCircle)
  rw [AddCircle.coe_zero, AddCircle.coe_period]

theorem circleTour_clock (t : unitInterval) :
    circleTour (circleClock t) = OnePoint.some (circleLoop 1 t) := by
  change OnePoint.some ((AddCircle.homeomorphCircle one_ne_zero) ((t : ℝ) : LoopCircle) : ℂ) = _
  simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    circleLoop, circleMap, Circle.coe_exp]

def planeValue (z : ST3.Sphere) : ℂ := z.elim 0 id

theorem coe_planeValue {z : ST3.Sphere} (hz : z ≠ OnePoint.infty) :
    OnePoint.some (planeValue z) = z := by
  cases z using OnePoint.rec with
  | infty => exact (hz rfl).elim
  | coe z => rfl

theorem planeValue_continuousAt {z : ST3.Sphere} (hz : z ≠ OnePoint.infty) :
    ContinuousAt planeValue z := by
  rw [← coe_planeValue hz]
  exact OnePoint.continuousAt_coe.mpr continuousAt_id

theorem planeValue_comp_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ST3.Sphere} (hf : Continuous f) (h : ∀ x, f x ≠ OnePoint.infty) :
    Continuous (planeValue ∘ f) :=
  continuous_iff_continuousAt.2 fun x => (planeValue_continuousAt (h x)).comp hf.continuousAt

theorem trace_map (e : ST3.Sphere ≃ₜ ST3.Sphere) (η : Loop) :
    (η.map e).trace = e '' η.trace := by
  rw [Loop.map, trace_loopOf]
  exact range_comp e (Quot.out η : ParametrizedLoop)

theorem simple_map (e : ST3.Sphere ≃ₜ ST3.Sphere) {η : Loop} (h : η.IsSimple) :
    (η.map e).IsSimple := by
  obtain ⟨f, rfl, hf⟩ := h
  exact ⟨_, (loop_map_wellDefined e f).symm, e.injective.comp hf⟩

theorem interior_map (e : ST3.Sphere ≃ₜ ST3.Sphere)
    (he : e OnePoint.infty = OnePoint.infty) {η : Loop}
    (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) :
    loopInterior (η.map e) = e '' loopInterior η := by
  unfold loopInterior
  rw [trace_map, image_compl_eq e.bijective, image_union,
    e.image_connectedComponentIn hi, image_compl_eq e.bijective, he]

theorem map_continuous (e : ST3.Sphere ≃ₜ ST3.Sphere) :
    Continuous (fun η : Loop => η.map e) :=
  (P12.Curve.map_uniformContinuous (X := LoopCircle) e).continuous

/-- The winding argument is applied only to a loop close to the unit circle.
It bounds the whole complementary component of each strictly interior point. -/
theorem near_circle_inside (L : C(unitInterval, ℂ)) (hc : L 0 = L 1)
    {w : ℂ} (hw : ‖w‖ < 1)
    (hL : ∀ t, ‖L t - circleLoop 1 t‖ < (1 - ‖w‖) / 2) :
    w ∈ jordanIn (range L) := by
  have hn (t : unitInterval) : ‖circleLoop 1 t‖ = 1 := by
    simp [circleLoop, norm_circleMap_zero]
  have hlo (t : unitInterval) : ‖w‖ < ‖L t‖ := by
    have := norm_sub_norm_le (circleLoop 1 t) (L t)
    rw [hn, norm_sub_rev] at this
    linarith [hL t]
  have hhi (t : unitInterval) : ‖L t‖ < 3 := by
    have := norm_sub_norm_le (L t) (circleLoop 1 t)
    rw [hn] at this
    linarith [hL t, norm_nonneg w]
  have hne (t : unitInterval) : L t ≠ 0 := by
    intro h
    have := hlo t
    rw [h, norm_zero] at this
    exact (not_lt_of_ge (norm_nonneg w)) this
  have hd : loopDeg L hne = 1 :=
    SupercriticalLQGUniqueness.Uniqueness.Objects.TubeLoops.loopDeg_eq_one_of_near_circle
      L hc hne zero_lt_one (fun t => (hL t).trans (by linarith [norm_nonneg w]))
  have hwt : w ∉ range L := by
    rintro ⟨t, rfl⟩
    exact lt_irrefl _ (hlo t)
  refine ⟨hwt, (isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset ?_⟩
  intro y hy
  by_contra hnball
  have hyo : 3 < ‖y‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hnball
  have ho := (isCompact_range L.continuous).isClosed.isOpen_compl.connectedComponentIn
    (x := w)
  have hp := ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hwt)
  obtain ⟨p, hp⟩ := hp.joinedIn _ (mem_connectedComponentIn hwt) y hy
  obtain ⟨z, ⟨t, rfl⟩, ⟨s, hs⟩⟩ :=
    SupercriticalLQGUniqueness.Uniqueness.Objects.TubeLoops.loop_sep L hc hne
      (by rw [hd]; exact one_ne_zero) hlo (fun t => (hhi t).trans hyo) p
  exact connectedComponentIn_subset _ _ (hp t) ⟨s, hs⟩

end CriticalFK.P192
