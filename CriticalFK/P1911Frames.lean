import CriticalFK.P1911Nice
import CriticalFK.P1828Main
import CriticalFK.P534Charts

/-! P1911: **the picture in the own frame of the sphere and in almost every other frame** (`frames`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539 P534
open P1828 (Map Loops Tours)

variable {ℓ : ST2.State × Loop → ℝ} {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- The blue side of the marked loop goes to the bounded side, since the two sides of the limit have different areas. -/
theorem blue_inside (hN : Nice ℓ (H23.palmOf S))
    (hne : (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 false) ≠ (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 true))
    (hs : S.2.1.IsSimple) (hw : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST3.Sphere))
    {η : ℕ → ParametrizedLoop} (hη : ∀ j, Tours (z j) (H j) (markedLoop (z j)).loop (η j)) (hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1))
    (hf : ∀ side, Tendsto (fun j => markedFillingArea (markOf (z j)) side) atTop (𝓝 ((S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 side)).toReal)) :
    ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (markedLoop (z j)).loop = sideDomain (loopOf (η j)) false := by
  have pS : IsProbabilityMeasure (S.1.1.1.2 : Measure ST3.Sphere) := S.1.1.1.2.2
  have pj : ∀ j, IsProbabilityMeasure (placedArea (markOf (z j)).1 (H j)) := fun j => P191.placed_probability _ _
  obtain ⟨i, hi⟩ := hN.marked
  have hi : occurrenceLoop i = S.2.1 := hi
  have hpl : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace := hi ▸ hN.plane i
  have h0 : (S.1.1.1.2 : Measure ST3.Sphere) S.2.1.trace = 0 := hi ▸ hN.null i
  set a : Bool → ℝ := fun b => ((S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 b)).toReal with ha
  have hne' : a false ≠ a true := fun h => hne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
  have hsum : a true = 1 - a false := by
    have := congrArg ENNReal.toReal (P705.sides_sum hs hpl h0 true)
    rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
  have hb : Tendsto (fun j => P705.blueMass (z j)) atTop (𝓝 (a false)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hf false) ?_ (fun j => (P705.blue_between (z j)).1) fun j => (P705.blue_between (z j)).2
    have := (hf true).const_sub 1
    rwa [show 1 - ((S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 true)).toReal = a false by change 1 - a true = _; rw [hsum]; ring] at this
  have hs' := P191.side_areas hw (fun j => (⟨η j, rfl, (hη j).1⟩ : (loopOf (η j)).IsSimple)) hs hpl h0 hl true
  have hdiff := (hs'.sub hb).eventually (isOpen_ne.mem_nhds (show a true - a false ≠ 0 from sub_ne_zero.2 hne'.symm))
  filter_upwards [hl.eventually (P191.trace_open_plane.mem_nhds hpl), hdiff] with j h1 h2
  obtain ⟨c, hc⟩ := (hη j).side h1
  cases c
  · exact hc
  · exfalso
    refine h2 (sub_eq_zero.2 ?_)
    rw [← hc]
    exact congrArg ENNReal.toReal (P191.placed_apply _ (H j) _)

/-- The picture from the facts and the convergence. -/
theorem picture_of (hz : Tendsto (fun j => (z j).1) atTop atTop) (hN : Nice ℓ (H23.palmOf S))
    (hw : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST3.Sphere))
    (hF : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H)
    (hc : ∃ η : ℕ → ParametrizedLoop, (∀ j, Tours (z j) (H j) (markedLoop (z j)).loop (η j)) ∧
      Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) ∧
      ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (markedLoop (z j)).loop = sideDomain (loopOf (η j)) false) : Picture ℓ z S H :=
  ⟨hz, hN.loops, hN.plane, hN.null, hN.atoms, hN.sides, hN.length, hN.marked, hw, hF, hc⟩

/-- The marks of S read in the frame p. -/
def seen (S : SphereMarked) (p : Fin 3 → ST3.Sphere) : SphereMarked :=
  H23.markedOf (P623.movedPalm (H23.palmOf S) p) fun i => (ST2.normalizingMap p).symm (S.1.2 i)

theorem nice_flag {d : DecoratedPalmPoint} (h : Nice ℓ d) (m : Fin 3 → ST3.Sphere) : Nice ℓ (H23.palmOf (H23.markedOf d m)) :=
  ⟨h.loops, h.plane, h.null, h.atoms, h.sides, h.length, h.marked⟩

theorem limit_of {S : SphereMarked} (hm : ST2.DistinctMarks S.1.2) (hN : Nice ℓ (H23.palmOf S)) (hS : S.2.2 = false) : GoodLimit S :=
  ⟨hm, hN.loops.1, hN.plane, hN.null, fun i => (hN.length i).2 ▸ (hN.length i).1, hN.marked, hS⟩

/-- **The picture in another frame.** -/
theorem picture_moved (hP : Picture ℓ z S H) (hN : Nice ℓ (H23.palmOf S)) (hS : S.2.2 = false) (hm : ST2.DistinctMarks S.1.2) {p : Fin 3 → ST3.Sphere}
    (hp : ST2.DistinctMarks p) (hr : p 2 ∈ P1699.redSide (H23.palmOf S)) (hN' : Nice ℓ (P623.movedPalm (H23.palmOf S) p)) :
    Picture ℓ z (moved S p) fun j => movedPlace (H j) p := by
  have hred : p 2 ∈ sideDomain S.2.1 true := by
    have : P1699.redSide (H23.palmOf S) = sideDomain S.2.1 true := by change sideDomain S.2.1 (!S.2.2) = _; rw [hS]; rfl
    rwa [this] at hr
  obtain ⟨i, hi⟩ := hP.marked
  have hs : S.2.1.IsSimple := hi ▸ hP.disjoint.1 i
  have hpl : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace := hi ▸ hP.plane i
  set N := ST2.normalizingMap p with hNp
  have hinf : N (OnePoint.infty : ST3.Sphere) = p 2 := (ST2.normalizingMap_spec hp).2 2
  have hinf' : N.symm (p 2) = (OnePoint.infty : ST3.Sphere) := by rw [← hinf, Homeomorph.symm_apply_apply]
  have hm' : ST2.DistinctMarks (seen S p).1.2 := fun a b hab => hm (N.symm.injective hab)
  have ht : (ST2.normalizingMap (seen S p).1.2).trans N = ST2.normalizingMap S.1.2 := P49.normalizingMap_trans hp hm
  have hch : change S (seen S p) = N.symm := by
    ext q
    change ST2.normalizingMap (seen S p).1.2 ((ST2.normalizingMap S.1.2).symm q) = N.symm q
    rw [← ht]
    change ST2.normalizingMap (seen S p).1.2 ((ST2.normalizingMap (seen S p).1.2).symm (N.symm q)) = _
    rw [Homeomorph.apply_symm_apply]
  have hbit : (seen S p).2.2 = false := rfl
  have hG : GoodLimit S := limit_of hm hN hS
  have hG' : GoodLimit (seen S p) := limit_of hm' (S := seen S p) (nice_flag hN' _) hbit
  have ht' := congrArg Homeomorph.symm ht
  have hmapT : ∀ T : Set ST3.Sphere, sideDomain (S.2.1.map N.symm) true = N.symm '' sideDomain S.2.1 true := fun _ => by
    have h1 : (N.symm '' sideDomain S.2.1 true) = connectedComponentIn (N.symm '' S.2.1.traceᶜ) (N.symm (p 2)) := by
      have e1 : sideDomain S.2.1 true = connectedComponentIn S.2.1.traceᶜ (p 2) := connectedComponentIn_eq hred
      rw [e1]
      exact N.symm.image_connectedComponentIn (connectedComponentIn_subset _ _ hred)
    rw [h1, hinf', image_compl_eq N.symm.bijective, ← P38.loop_map_trace]
    rfl
  have hsides : ∀ b, (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 b) = ((seen S p).1.1.1.2 : Measure ST3.Sphere) (sideDomain (seen S p).2.1 b) := by
    have a1 : ((seen S p).1.1.1.2 : Measure ST3.Sphere) = (S.1.1.1.2 : Measure ST3.Sphere).map N.symm := P49.resampledState_area _ _
    have a2 : (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 true) = ((seen S p).1.1.1.2 : Measure ST3.Sphere) (sideDomain (seen S p).2.1 true) := by
      rw [a1]
      change _ = ((S.1.1.1.2 : Measure ST3.Sphere).map N.symm) (sideDomain (S.2.1.map N.symm) true)
      rw [hmapT univ]
      refine Eq.trans ?_ (N.symm.toMeasurableEquiv.map_apply _).symm
      exact congrArg (fun A => (S.1.1.1.2 : Measure ST3.Sphere) A) (preimage_image_eq (sideDomain S.2.1 true) N.symm.injective).symm
    intro b
    cases b
    · obtain ⟨i', hi'⟩ := hG'.central
      have pS : IsProbabilityMeasure (S.1.1.1.2 : Measure ST3.Sphere) := S.1.1.1.2.2
      have pS' : IsProbabilityMeasure ((seen S p).1.1.1.2 : Measure ST3.Sphere) := (seen S p).1.1.1.2.2
      rw [P705.sides_sum hs hpl (hi ▸ hP.null i) false, P705.sides_sum (hi' ▸ hG'.simple i') (hi' ▸ hG'.planar i') (hi' ▸ hG'.null i') false]
      exact congrArg (1 - ·) a2
    · exact a2
  have hSS : SameSurface S (seen S p) := by
    refine ⟨?_, ?_, hsides⟩
    · refine Prod.ext (P49.resampledState_comp S.1.1.1 hp hm).symm ?_
      change ST3.mapCollection _ _ = ST3.mapCollection _ (ST3.mapCollection _ _)
      rw [← P38.mapCollection_trans]
      exact congrArg (fun f => ST3.mapCollection f S.1.1.2) ht'.symm
    · change ST3.Loop.map _ _ = ST3.Loop.map _ (ST3.Loop.map _ _)
      rw [← P38.loop_map_trans]
      exact congrArg (fun f => ST3.Loop.map f S.2.1) ht'.symm
  obtain ⟨-, -, m3, m4⟩ := move_spatial (x := fun j => (markOf (z j)).1) (H := H) hG hG' hSS
  have w' := m3 hP.area
  have f' := m4 hP.loops
  rw [hch] at w' f'
  refine picture_of (S := moved S p) hP.size (nice_flag hN' _) w' f' ?_
  obtain ⟨η, h1, h2, h3⟩ := hP.central
  have hT : ∀ j, Tours (z j) (movedPlace (H j) p) (markedLoop (z j)).loop (P539.moved N.symm (η j)) := fun j => moved_spec N.symm (h1 j)
  have hl : Tendsto (fun j => loopOf (P539.moved N.symm (η j))) atTop (𝓝 (moved S p).2.1) := by
    simp only [moved_loop]
    exact ((P192.map_continuous N.symm).tendsto S.2.1).comp h2
  refine ⟨_, hT, hl, ?_⟩
  obtain ⟨i', hi'⟩ := hN'.marked
  have hpl' : (OnePoint.infty : ST3.Sphere) ∉ (moved S p).2.1.trace := hi' ▸ hN'.plane i'
  filter_upwards [h3, hl.eventually (P191.trace_open_plane.mem_nhds hpl'), P705.mark_side hs hpl (fun j => (h1 j).1) h2 (tendsto_const_nhds (x := p 2)) hred,
    h2.eventually (P191.trace_open_plane.mem_nhds hpl)] with j h4 h5 h6 h7
  obtain ⟨c, hc⟩ := (hT j).side h5
  cases c
  · exact hc
  · exfalso
    have h8 : (OnePoint.infty : ST3.Sphere) ∈ sideDomain (loopOf (P539.moved N.symm (η j))) true := mem_connectedComponentIn h5
    rw [← hc] at h8
    obtain ⟨w, hw, hw'⟩ := h8
    have h9 : H j w = p 2 := N.symm.injective ((show N.symm (H j w) = _ from hw').trans hinf'.symm)
    have h10 : p 2 ∈ sideDomain (loopOf (η j)) false := by rw [← h4, ← h9]; exact mem_image_of_mem _ hw
    exact disjoint_left.1 (P495.sideDomains_twoSides ⟨η j, rfl, (h1 j).1⟩ h7).disj h10 h6

/-- The finite maps have the prescribed size. -/
theorem size_ae {k : ℕ} {P : ℝ} : ∀ᵐ y ∂exactPalmLaw k P, y.1 = k := by
  have m : MeasurableSet {y : PalmSample | y.1 = k} := (P191.measurable_sigma_out (fun y : PalmSample => y.1) fun _ => measurable_const) (measurableSet_singleton k)
  have h : exactPalmLaw k P ≪ (((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) := by
    unfold exactPalmLaw S15.weightedPrototype
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have h2 : ∀ᵐ y : PalmSample ∂((finiteLaw k).prod (Measure.count : Measure (ST1.Flag (ST4.size k)))).map (Sigma.mk k), y.1 = k := by
    rw [ae_map_iff (P191.measurable_sigma_in k).aemeasurable m]
    exact ae_of_all _ fun _ => rfl
  exact h.ae_le h2

/-- **The picture, for almost every sample, in the own frame and in almost every other one.** -/
theorem frames (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {x : RawSurfaceData Ω}
    (hn : StrictMono n) (hx : UnitBare n x) (hℓ : P1758.IsLength ℓ) (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i)) :
    ∀ᵐ ω ∂x.primary.law, (∀ j, (x.primary.finite j ω).1 = n j) ∧
      Picture ℓ (fun j => x.primary.finite j ω) (x.sphere ω) (x.primary.placement ω) ∧
      ∀ᵐ p ∂P1699.redMarks (H23.palmOf (x.sphere ω)), ST2.DistinctMarks p ∧
        Picture ℓ (fun j => x.primary.finite j ω) (moved (x.sphere ω) p) fun j => movedPlace (x.primary.placement ω j) p := by
  have hsm := hx.small
  have hs : x.primary.law.map x.sphere ≪ sphereMarkedLaw := hsm.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hfin := hx.primary.2.2.1
  have a1 : ∀ᵐ ω ∂x.primary.law, ∀ j, (x.primary.finite j ω).1 = n j := ae_all_iff.2 fun j => by
    refine ae_of_ae_map (f := x.primary.finite j) (p := fun y => y.1 = n j) (hfin j).1.aemeasurable ?_
    rw [(hfin j).2]; exact size_ae
  have a2 : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false := by
    have h6 : ∀ᵐ z ∂x.primary.law.map x.sphere, z.2.2 = false :=
      hsm.ae_le (ae_restrict_mem ((by fun_prop : Measurable fun z : SphereMarked => z.2.2) (measurableSet_singleton false)))
    exact ae_of_ae_map hx.sphere.aemeasurable h6
  filter_upwards [a1, a2, hx.spatial, ae_of_ae_map hx.sphere.aemeasurable (hs.ae_le (nice_moved h9 hL hC hℓ hp)),
    ae_of_ae_map hx.sphere.aemeasurable (hs.ae_le (P705.good_marked hC h9))] with ω b1 b2 b3 ⟨b4, b5, b6⟩ b7
  obtain ⟨i, hi⟩ := b7.2.1
  have hz : Tendsto (fun j => (x.primary.finite j ω).1) atTop atTop := by simp only [b1]; exact hn.tendsto_atTop
  obtain ⟨η, c1, c2, -⟩ := b3.central
  have c2' : Tendsto (fun j => loopOf (η j)) atTop (𝓝 (x.sphere ω).2.1) := tendsto_iff_dist_tendsto_zero.2 c2
  have hne := (b7.2.2 i).2.2
  rw [hi] at hne
  have hP : Picture ℓ (fun j => x.primary.finite j ω) (x.sphere ω) (x.primary.placement ω) :=
    picture_of hz b5 b3.area b3.loops ⟨η, c1, c2', blue_inside b5 hne b4.simple b3.area c1 c2' b3.filling⟩
  refine ⟨b1, hP, b6.mono fun p hp' => ⟨hp'.1, picture_moved hP b5 b2 b7.1.1 hp'.1 hp'.2.1 hp'.2.2⟩⟩

end CriticalFK.P1911
