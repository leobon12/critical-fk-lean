import CriticalFK.P1858Match
import CriticalFK.P705Bit

/-! P1858: along sizes at which the uniformizations converge, area, area of the blue side and central loop converge. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S09 ST3 K13 P1832 P539

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- What is used of the central loop of the limit. -/
structure Centre (S : SphereMarked) : Prop where
  simple : S.2.1.IsSimple
  plane : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace
  null : (S.1.1.1.2 : Measure ST3.Sphere) S.2.1.trace = 0
  mark : S.1.2 0 ∉ S.2.1.trace
  bit : S.2.2 = false

/-- The place of the blue side of the central loop. -/
def bluePlace (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : Set ST3.Sphere :=
  x.primary.placement ω j '' S03.blueSide (ST1.representative (x.primary.finite j ω).2.1.1.1) (markedLoop (x.primary.finite j ω)).loop

def blueArea (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : Measure ST3.Sphere := placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j)

/-- **The area of the blue side**, before the change of chart. -/
theorem blue_weakly (h : x.SpatialComparison ω) (hS : Centre (x.sphere ω))
    (hb : ∀ᶠ j in atTop, (P705.FirstBlue (x.primary.finite j ω) ↔ I01.markBlue (x.sphere ω))) :
    FiniteWeakly (fun j => (blueArea x ω j).restrict (bluePlace x ω j))
      (((x.sphere ω).1.1.1.2 : Measure ST3.Sphere).restrict (S08.sideDomain (x.sphere ω).2.1 false)) := by
  obtain ⟨-, -, w, -, hm, ⟨η, h1, h2⟩, -⟩ := h
  set S := x.sphere ω with hSd
  set ν : Measure ST3.Sphere := (S.1.1.1.2 : Measure ST3.Sphere)
  have hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) := tendsto_iff_dist_tendsto_zero.2 h2
  have hinf := hl.eventually (P191.trace_open_plane.mem_nhds hS.plane)
  obtain ⟨b, hb0⟩ := side_exists hS.simple hS.plane hS.mark
  have hside := P705.mark_side hS.simple hS.plane (fun j => (h1 j).1) hl (hm 0) hb0
  have he : ∀ᶠ j in atTop, bluePlace x ω j = S08.sideDomain (loopOf (η j)) false := by
    filter_upwards [hinf, hside, hb] with j h3 h4 h5
    obtain ⟨c, hc⟩ := blue_side (z := x.primary.finite j ω) (h1 j) h3
    have e : P705.FirstBlue (x.primary.finite j ω) ↔ x.primary.placement ω j ((x.primary.finite j ω).2.1.1.2.val 0) ∈ S08.sideDomain (loopOf (η j)) c := by
      rw [← hc]; exact ((x.primary.placement ω j).injective.mem_set_image).symm
    rw [e, side_unique ⟨η j, rfl, (h1 j).1⟩ h3 h4] at h5
    unfold I01.markBlue at h5
    rw [hS.bit, side_unique hS.simple hS.plane hb0] at h5
    have hcf : c = false := by revert h5; cases b <;> cases c <;> simp
    rw [← hcf]; exact hc
  have hop : ∀ θ : P192.JordanLoop, IsOpen (S08.sideDomain θ.val false) := fun θ =>
    (P192.isOpen_jordan_side false).preimage (continuous_const.prodMk continuous_id)
  have hprob : ∀ j, IsProbabilityMeasure (blueArea x ω j) := fun j => by
    have := (P266.FiniteMeasureFacts_holds.1 _ (ST1.representative (x.finiteMarked j ω).1.2.1).1).1
    exact (Measure.isProbabilityMeasure_map_iff (x.primary.placement ω j).continuous.measurable.aemeasurable).2 this
  let θ₀ : P192.JordanLoop := ⟨S.2.1, hS.simple, hS.plane⟩
  refine P190.finiteWeakly_of_open (fun j => inferInstance) inferInstance ?_ fun U hU => ?_
  · simp only [Measure.real, Measure.restrict_apply_univ]
    refine (P191.side_areas (μ := blueArea x ω) w (fun j => ⟨η j, rfl, (h1 j).1⟩) hS.simple hS.plane hS.null hl false).congr' ?_
    exact he.mono fun j hj => by dsimp only; rw [hj]
  · rw [Measure.restrict_apply hU.measurableSet]
    refine le_of_forall_lt fun d hd => ?_
    obtain ⟨d', hd', hd''⟩ := exists_between hd
    obtain ⟨ε, hε, h3⟩ := P192.open_mass_lower (μ := blueArea x ω) w (fun θ : P192.JordanLoop => U ∩ S08.sideDomain θ.val false)
      ((hU.preimage continuous_snd).inter (P192.isOpen_jordan_side false)) θ₀ hd''
    refine hd'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [h3, he, hinf, Metric.tendsto_nhds.1 hl ε hε] with j h4 h5 h6 h7
    rw [Measure.restrict_apply hU.measurableSet, h5]
    exact (h4 ⟨loopOf (η j), ⟨η j, rfl, (h1 j).1⟩, h6⟩ h7).le

theorem uniform_iff (s : ℕ → ℕ) : (fun j w => ST4.uniformization (ST1.representative (x.primary.finite (s j) ω).2.1.1.1).1
    (x.primary.finite (s j) ω).2.1.1.2 ((x.primary.placement ω (s j)).symm w)) = fun j => (turn x ω (s j) : ST3.Sphere → ST3.Sphere) :=
  funext fun _ => funext fun _ => (unif_eq _ _).symm

/-- The scene of the finite map: area. -/
theorem area_eq (z : PalmSample) : (P704.areaOf (ST4.pushedArea (ST1.representative z.2.1.1.1).1 z.2.1.1.2)) = areaRead z := P1861.areaOf_eq _ _

theorem blue_limit (h : x.SpatialComparison ω) (hS : Centre (x.sphere ω))
    (hb : ∀ᶠ j in atTop, (P705.FirstBlue (x.primary.finite j ω) ↔ I01.markBlue (x.sphere ω))) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hu : TendstoUniformly (fun j => (turn x ω (s j) : ST3.Sphere → ST3.Sphere)) (frame (x.sphere ω).1) atTop) :
    Tendsto (fun j => (finiteScene (x.primary.finite (s j) ω)).1.2) atTop (𝓝 (limitScene (surfaceInput x ω)).1.2) := by
  have h1 := blue_weakly h hS hb
  have h2 : FiniteWeakly (fun j => (blueArea x ω (s j)).restrict (bluePlace x ω (s j)))
      (((x.sphere ω).1.1.1.2 : Measure ST3.Sphere).restrict (S08.sideDomain (x.sphere ω).2.1 false)) :=
    ⟨fun j => h1.1 _, h1.2.1, fun f hf hb => (h1.2.2 f hf hb).comp hs⟩
  have h3 := P352.area_transfer hu h2
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have h4 := h3.2.2 f f.continuous f.isBounded_range
  have hr : ∀ (g : ST3.Sphere ≃ₜ ST3.Sphere) (m : Measure ST3.Sphere) (A : Set ST3.Sphere), (m.restrict A).map g = (m.map g).restrict (g '' A) := by
    intro g m A
    rw [g.measurableEmbedding.restrict_map, preimage_image_eq _ g.injective]
  simp only [hr] at h4
  have e1 : ((limitScene (surfaceInput x ω)).1.2 : Measure ST3.Sphere) =
      (((x.sphere ω).1.1.1.2 : Measure ST3.Sphere).map (frame (x.sphere ω).1)).restrict
        (frame (x.sphere ω).1 '' S08.sideDomain (x.sphere ω).2.1 false) := by
    rw [← hS.bit]
    exact congrArg (fun m : Measure ST3.Sphere => m.restrict (frame (x.sphere ω).1 '' S08.sideDomain (x.sphere ω).2.1 (x.sphere ω).2.2))
      (P49.reembeddedArea_exact _ _)
  have e2 : ∀ j, ((finiteScene (x.primary.finite (s j) ω)).1.2 : Measure ST3.Sphere) =
      ((blueArea x ω (s j)).map (turn x ω (s j))).restrict (turn x ω (s j) '' bluePlace x ω (s j)) := by
    intro j
    have e3 : turn x ω (s j) '' bluePlace x ω (s j) = ST4.uniformization (ST1.representative (x.primary.finite (s j) ω).2.1.1.1).1
        (x.primary.finite (s j) ω).2.1.1.2 '' S03.blueSide (ST1.representative (x.primary.finite (s j) ω).2.1.1.1)
          (markedLoop (x.primary.finite (s j) ω)).loop := by
      unfold bluePlace
      rw [image_image]
      exact image_congr fun p _ => unif_back _ _ p
    rw [e3]
    refine Eq.trans ?_ (congrArg (fun m : Measure ST3.Sphere => m.restrict _) (areaRead_eq (x.primary.finite (s j) ω) (x.primary.placement ω (s j))))
    exact congrArg (fun m : ST1.AreaMeasure => (m : Measure ST3.Sphere).restrict _) (area_eq (x.primary.finite (s j) ω))
  rw [e1]
  simp only [e2]
  exact h4

theorem scene_central (h : x.SpatialComparison ω) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hu : TendstoUniformly (fun j => (turn x ω (s j) : ST3.Sphere → ST3.Sphere)) (frame (x.sphere ω).1) atTop) :
    Tendsto (fun j => (finiteScene (x.primary.finite (s j) ω)).2.1) atTop (𝓝 (limitScene (surfaceInput x ω)).2.1) := by
  obtain ⟨-, -, -, -, -, ⟨η, h1, h2⟩, -⟩ := h
  have hc : CentralNear (fun j => x.primary.finite (s j) ω) (x.sphere ω) :=
    ⟨fun j => x.primary.placement ω (s j), fun j => η (s j), fun j => h1 (s j), h2.comp hs, (uniform_iff (x := x) (ω := ω) s).symm ▸ hu⟩
  refine (central_limit hc).congr fun j => ?_
  exact (congrArg (fun o : Option NonconstantLoop => o.elim (loopOf (ContinuousMap.const _ (Classical.arbitrary _))) (·.val))
    (P1861.simpleLoop_ring (ST1.representative (x.primary.finite (s j) ω).2.1.1.1).1 (ST1.representative (x.primary.finite (s j) ω).2.1.1.1).2
      (x.primary.finite (s j) ω).2.1.1.2 (markedLoop (x.primary.finite (s j) ω)).loop)).symm

theorem scene_area (h : x.SpatialComparison ω) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hu : TendstoUniformly (fun j => (turn x ω (s j) : ST3.Sphere → ST3.Sphere)) (frame (x.sphere ω).1) atTop) :
    Tendsto (fun j => (finiteScene (x.primary.finite (s j) ω)).1.1) atTop (𝓝 (limitScene (surfaceInput x ω)).1.1) := by
  obtain ⟨c1, c2, c3, ⟨η, c4, c5⟩, c6, -⟩ := h
  have hN : Normalizes (fun j => x.primary.finite (s j) ω) (x.sphere ω) :=
    ⟨fun j => x.primary.placement ω (s j), fun j => c1 (s j), fun ε hε => hs.eventually (c2 ε hε),
      ⟨fun j => c3.1 (s j), c3.2.1, fun f hf hb => (c3.2.2 f hf hb).comp hs⟩,
      ⟨fun j => η (s j), fun j => c4 (s j), fun ε hε => hs.eventually (c5 ε hε)⟩, fun k => (c6 k).comp hs,
      (uniform_iff (x := x) (ω := ω) s).symm ▸ hu⟩
  refine (area_limit hN).congr fun j => ?_
  exact (area_eq _).symm

end CriticalFK.P1858
#print axioms CriticalFK.P1858.blue_limit
#print axioms CriticalFK.P1858.scene_central
#print axioms CriticalFK.P1858.scene_area
