import CriticalFK.P2083Blue
import CriticalFK.P513Sphere
import CriticalFK.P1433Swap

/-! P2083, part 3: **both colours have positive chance.** The old ∞ is itself an area sample of the new sphere (`pole_sample`), and the colour of the first mark says whether the old ∞ and the new 0
are on different sides of the loop. So what holds almost surely for (sphere, loop, colour) holds for both colours of every loop of almost every sphere (`both_colours`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10 I01 P705
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open ST2 (State Sphere threeAreaMarks stateAndMarks resampledState normalizingMap DistinctMarks)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem marks_meas : Measurable fun s : State => (threeAreaMarks (s.2 : Measure Sphere)).map (fun p => (s,p)) := P513.resampling.kernel_measurable

/-- Almost sure for state with marks: state first, then marks. -/
theorem marks_ae {p : State × (Fin 3 → Sphere) → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂stateAndMarks ST2.Pcrit, p x) ↔ ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ q ∂threeAreaMarks (s.2 : Measure Sphere), p (s,q) := by
  constructor
  · intro h
    exact (Measure.ae_ae_of_ae_bind marks_meas.aemeasurable h).mono fun s hs => ae_of_ae_map measurable_prodMk_left.aemeasurable hs
  · intro h
    refine P189.ae_bind marks_meas.aemeasurable hp.compl (fun x hx => not_not.1 hx) (h.mono fun s hs => ?_)
    rw [Measure.map_apply measurable_prodMk_left hp.compl]
    exact ae_iff.1 hs

theorem mark_law (μ : ST2.SphereProbability) (i : Fin 3) : (threeAreaMarks (μ : Measure Sphere)).map (fun q => q i) = (μ : Measure Sphere) := by
  rw [P49.threeAreaMarks_eq_pi]
  exact (measurePreserving_eval (fun _ : Fin 3 => (μ : Measure Sphere)) i).map_eq

/-- **The old ∞ is an area sample of the new sphere.** -/
theorem pole_sample {A : Set (State × Sphere)} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂stateAndMarks ST2.Pcrit, (resampledState x.1 x.2,S16.prescribedNormalization x.2 (OnePoint.infty : Sphere)) ∈ A) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ u ∂(s.2 : Measure Sphere), (s,u) ∈ A := by
  have hr := P513.resampling
  have mR : Measurable fun x : State × (Fin 3 → Sphere) => resampledState x.1 x.2 := P46.measurable_resampledState
  have mN : Measurable fun x : (Fin 3 → Sphere) × Sphere => S16.prescribedNormalization x.1 x.2 := P49.measurable_normalizingMap_inverse
  have mQ : Measurable fun x : State × (Fin 3 → Sphere) => (resampledState x.1 x.2,S16.prescribedNormalization x.2 (OnePoint.infty : Sphere)) :=
    mR.prodMk (mN.comp (measurable_snd.prodMk measurable_const))
  have hst : (stateAndMarks ST2.Pcrit).map (fun x => resampledState x.1 x.2) = (ST2.Pcrit : Measure State) := hr.stationary
  have h1 := (marks_ae (hA.preimage mQ)).1 h
  conv at h1 => rw [← hst]
  have h2 := ae_of_ae_map mR.aemeasurable h1
  have h3 := Measure.ae_ae_of_ae_bind marks_meas.aemeasurable h2
  have hd := Measure.ae_ae_of_ae_bind marks_meas.aemeasurable hr.distinct
  let κ : Kernel State Sphere := ⟨fun s => (s.2 : Measure Sphere),P49.state_area_measurable⟩
  have iκ : IsMarkovKernel κ := ⟨fun s => inferInstanceAs (IsProbabilityMeasure (s.2 : Measure Sphere))⟩
  have mB : MeasurableSet {s : State | (s.2 : Measure Sphere) (Prod.mk s ⁻¹' Aᶜ) = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ) hA.compl) (measurableSet_singleton 0)
  have key : ∀ᵐ x ∂stateAndMarks ST2.Pcrit, resampledState x.1 x.2 ∈ {s : State | (s.2 : Measure Sphere) (Prod.mk s ⁻¹' Aᶜ) = 0} := by
    refine (marks_ae (p := fun x => resampledState x.1 x.2 ∈ {s : State | (s.2 : Measure Sphere) (Prod.mk s ⁻¹' Aᶜ) = 0}) (mB.preimage mR)).2 ?_
    filter_upwards [h3,hd] with s a b
    have a' := ae_of_ae_map measurable_prodMk_left.aemeasurable a
    have b' := ae_of_ae_map measurable_prodMk_left.aemeasurable b
    have i3 : IsProbabilityMeasure (threeAreaMarks (s.2 : Measure Sphere)) := marks_probability s
    let D : Set ((Fin 3 → Sphere) × (Fin 3 → Sphere)) := {t | (resampledState s t.2,S16.prescribedNormalization t.2 (t.1 2)) ∈ A}
    have mD : MeasurableSet D := hA.preimage ((mR.comp (measurable_const.prodMk measurable_snd)).prodMk (mN.comp (measurable_snd.prodMk ((measurable_pi_apply 2).comp measurable_fst))))
    have c1 : ∀ᵐ y ∂threeAreaMarks (s.2 : Measure Sphere), ∀ᵐ x ∂threeAreaMarks (s.2 : Measure Sphere), (y,x) ∈ D := by
      filter_upwards [a',b'] with y c d
      change ∀ᵐ x ∂threeAreaMarks ((resampledState s y).2 : Measure Sphere), _ at c
      rw [P49.resampledState_area, P49.threeAreaMarks_map] at c
      have mm : Measurable fun (p : Fin 3 → Sphere) i => (normalizingMap y).symm (p i) := measurable_pi_iff.2 fun i => (normalizingMap y).symm.continuous.measurable.comp (measurable_pi_apply i)
      filter_upwards [ae_of_ae_map mm.aemeasurable c, b'] with x e f
      have d' : DistinctMarks y := d
      have f' : DistinctMarks x := f
      change (resampledState (resampledState s y) (fun i => (normalizingMap y).symm (x i)),S16.prescribedNormalization (fun i => (normalizingMap y).symm (x i)) (OnePoint.infty : Sphere)) ∈ A at e
      rw [P49.resampledState_comp s d' f'] at e
      have e2 : S16.prescribedNormalization (fun i => (normalizingMap y).symm (x i)) (OnePoint.infty : Sphere) = S16.prescribedNormalization x (y 2) := by
        apply (normalizingMap x).injective
        have g1 : normalizingMap x (S16.prescribedNormalization x (y 2)) = y 2 := (normalizingMap x).apply_symm_apply _
        rw [g1, ← P49.normalizingMap_trans d' f', Homeomorph.trans_apply]
        have g2 : normalizingMap (fun i => (normalizingMap y).symm (x i)) (S16.prescribedNormalization (fun i => (normalizingMap y).symm (x i)) (OnePoint.infty : Sphere)) =
          (OnePoint.infty : Sphere) := Homeomorph.apply_symm_apply _ _
        rw [g2]
        exact (ST2.normalizingMap_spec d').2 2
      rw [e2] at e
      exact e
    have c2 : ∀ᵐ t ∂(threeAreaMarks (s.2 : Measure Sphere)).prod (threeAreaMarks (s.2 : Measure Sphere)), t ∈ D := (Measure.ae_prod_iff_ae_ae mD).2 c1
    have c3 : ∀ᵐ x ∂threeAreaMarks (s.2 : Measure Sphere), ∀ᵐ y ∂threeAreaMarks (s.2 : Measure Sphere), (y,x) ∈ D := by
      have := (Measure.measurePreserving_swap (μ := threeAreaMarks (s.2 : Measure Sphere)) (ν := threeAreaMarks (s.2 : Measure Sphere))).quasiMeasurePreserving.ae c2
      exact Measure.ae_ae_of_ae_prod this
    filter_upwards [c3] with x hx
    have mf := (S16.prescribedNormalization x).continuous.measurable
    have e1 : ((resampledState s x).2 : Measure Sphere) = (s.2 : Measure Sphere).map (S16.prescribedNormalization x) := P49.resampledState_area s x
    have mA' : MeasurableSet (Prod.mk (resampledState s x) ⁻¹' Aᶜ) := measurable_prodMk_left hA.compl
    change ((resampledState s x).2 : Measure Sphere) (Prod.mk (resampledState s x) ⁻¹' Aᶜ) = 0
    rw [e1, Measure.map_apply mf mA', ← mark_law s.2 2, Measure.map_apply (measurable_pi_apply 2) (mf mA')]
    exact ae_iff.1 hx
  rw [← hst]
  have k2 : ∀ᵐ s ∂(stateAndMarks ST2.Pcrit).map (fun x => resampledState x.1 x.2), s ∈ {s : State | (s.2 : Measure Sphere) (Prod.mk s ⁻¹' Aᶜ) = 0} := (ae_map_iff mR.aemeasurable mB).2 key
  exact k2.mono fun s hs => (measure_eq_zero_iff_ae_notMem.1 hs).mono fun u hu => not_not.1 hu

/-- Colour of 0, when the old ∞ is u: 0 and u are on different sides of L. -/
def apart (L : Loop) (u : Sphere) : Prop := pt 0 ∉ connectedComponentIn L.traceᶜ u

/-- The colour of the first mark. -/
theorem mark_apart {y : S09.SphereSample} (hy : GoodSample y) (i : Occurrence y.1.2) :
    markBlue (y,occurrenceLoop i,false) ↔ apart ((occurrenceLoop i).map (S16.prescribedNormalization y.2)) (S16.prescribedNormalization y.2 (OnePoint.infty : Sphere)) := by
  obtain ⟨h1,h2,h3,-⟩ := hy.2 i
  have h0 : S16.prescribedNormalization y.2 (y.2 0) = pt 0 := by rw [← gaugeMap_marks]; exact gauge_first hy.1
  have hT := P495.sideDomains_twoSides h1 h2
  change y.2 0 ∈ S08.sideDomain (occurrenceLoop i) false ↔ _
  unfold apart
  rw [P38.loop_map_trace, ← h0, ← image_compl_eq (S16.prescribedNormalization y.2).bijective, ← (S16.prescribedNormalization y.2).image_connectedComponentIn h2,
    (S16.prescribedNormalization y.2).injective.mem_set_image]
  change _ ↔ y.2 0 ∉ S08.sideDomain (occurrenceLoop i) true
  have hd := hT.disj
  have hu : y.2 0 ∈ S08.sideDomain (occurrenceLoop i) false ∨ y.2 0 ∈ S08.sideDomain (occurrenceLoop i) true := hT.union.ge h3
  exact ⟨fun a b => hd.le_bot ⟨a,b⟩,fun a => hu.resolve_right a⟩

/-- **Both colours.** -/
theorem both_colours (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) {Q : Set (P701.Target × (Loop × Bool))} (hQ : MeasurableSet Q)
    (h : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ i : Occurrence y.1.2, (gaugeTarget .marks y,(gaugeLoop .marks (y,occurrenceLoop i,false),decide (markBlue (y,occurrenceLoop i,false)))) ∈ Q) :
    ∀ᵐ T ∂P701.sphereLoops, ∀ (i : Occurrence T.2) (b : Bool), (T,(occurrenceLoop i,b)) ∈ Q := by
  have hr := P513.resampling
  have ij : IsProbabilityMeasure (stateAndMarks ST2.Pcrit) := hr.joint_probability
  have mN : Measurable fun x : (Fin 3 → Sphere) × Sphere => S16.prescribedNormalization x.1 x.2 := P49.measurable_normalizingMap_inverse
  have mR : Measurable fun x : State × (Fin 3 → Sphere) => resampledState x.1 x.2 := P46.measurable_resampledState
  -- the property of new sphere, loops and old ∞
  let B : Set ((P701.Target × Sphere) × Loop) := {x | (x.1.1,(x.2,decide (apart x.2 x.1.2))) ∈ Q}
  have mB : MeasurableSet B := by
    have m1 : MeasurableSet {x : (P701.Target × Sphere) × Loop | apart x.2 x.1.2} :=
      (P589.Colours.component_measurable (L := fun x : (P701.Target × Sphere) × Loop => x.2) (p := fun x => x.1.2) (q := fun _ => (pt 0 : Sphere)) measurable_snd measurable_fst.snd measurable_const).compl
    have m2 : Measurable fun x : (P701.Target × Sphere) × Loop => decide (apart x.2 x.1.2) := measurable_to_bool (by convert m1 using 1; ext x; simp)
    exact hQ.preimage (measurable_fst.fst.prodMk (measurable_snd.prodMk m2))
  let κ : Kernel (P701.Target × Sphere) Loop := P170.countingKernel.comap (fun x => x.1.2) measurable_fst.snd
  let G : Set (P701.Target × Sphere) := {x | κ x (Prod.mk x ⁻¹' Bᶜ) = 0}
  have mG : MeasurableSet G := (Kernel.measurable_kernel_prodMk_left (κ := κ) mB.compl) (measurableSet_singleton 0)
  have gG : ∀ x : P701.Target × Sphere, x ∈ G ↔ ∀ i : Occurrence x.1.2, (x,occurrenceLoop i) ∈ B := fun x => by
    refine (measure_eq_zero_iff_ae_notMem.trans ((P189.ae_counting (p := fun L => L ∉ Prod.mk x ⁻¹' Bᶜ)).trans (forall_congr' fun i => ?_)))
    exact not_not
  -- on the samples
  let N : (State × (Fin 3 → Sphere)) × LoopCollection → (State × (Fin 3 → Sphere)) × LoopCollection := fun q => (q.1,ST3.mapCollection (S16.prescribedNormalization q.1.2) q.2)
  have mNN : Measurable N := measurable_fst.prodMk (P513.measurable_normalizedLoops.comp (measurable_fst.snd.prodMk measurable_snd))
  have ht : ((stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure LoopCollection)).map N = (stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure LoopCollection) :=
    P352.decoration_transfer hC _ (stateAndMarks ST2.Pcrit) (fun q => S16.prescribedNormalization q.2) (fun q => P513.prescribed_mobius q.2) mNN
  let E : (State × (Fin 3 → Sphere)) × LoopCollection → P701.Target × Sphere := fun q => ((resampledState q.1.1 q.1.2,q.2),S16.prescribedNormalization q.1.2 (OnePoint.infty : Sphere))
  have mE : Measurable E := ((mR.comp measurable_fst).prodMk measurable_snd).prodMk (mN.comp (measurable_fst.snd.prodMk measurable_const))
  have k1 : ∀ᵐ q ∂(stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure LoopCollection), E (N q) ∈ G := by
    have mm : Measurable fun q : (State × (Fin 3 → Sphere)) × LoopCollection => ((q.1.1,q.2),q.1.2) := by fun_prop
    have h1 := h.and (good_sample hC h9)
    rw [P513.sampling_eq] at h1
    refine (ae_of_ae_map mm.aemeasurable h1).mono fun q hq => (gG _).2 fun j => ?_
    obtain ⟨hq,hg⟩ := hq
    let y : S09.SphereSample := ((q.1.1,q.2),q.1.2)
    obtain ⟨e,he⟩ := ST3.mapCollection_spec (S16.prescribedNormalization q.1.2) q.2
    have h2 := hq (e.symm j)
    have h3 : (occurrenceLoop (e.symm j)).map (S16.prescribedNormalization q.1.2) = occurrenceLoop j := by rw [← he, e.apply_symm_apply]
    have h4 := mark_apart hg (e.symm j)
    have h5 : gaugeTarget .marks y = (E (N q)).1 := by simp [gaugeTarget, y, E, N]
    have h6 : gaugeLoop .marks (y,occurrenceLoop (e.symm j),false) = occurrenceLoop j := by
      change (occurrenceLoop (e.symm j)).map (gaugeMap .marks y) = _
      rw [gaugeMap_marks]; exact h3
    have h7 : decide (markBlue (y,occurrenceLoop (e.symm j),false)) = decide (apart (occurrenceLoop j) (E (N q)).2) := by
      refine decide_eq_decide.2 (h4.trans ?_)
      change apart ((occurrenceLoop (e.symm j)).map (S16.prescribedNormalization q.1.2)) _ ↔ _
      rw [h3]
    change (gaugeTarget .marks y,(gaugeLoop .marks (y,occurrenceLoop (e.symm j),false),decide (markBlue (y,occurrenceLoop (e.symm j),false)))) ∈ Q at h2
    rw [h5, h6, h7] at h2
    exact h2
  have k2 : ∀ᵐ q ∂(stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure LoopCollection), E q ∈ G := by
    rw [← ht]; exact (ae_map_iff mNN.aemeasurable (mG.preimage mE)).2 k1
  -- the old ∞ is an area sample
  have k3 : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ u ∂(s.2 : Measure Sphere), ((s,Γ),u) ∈ G := by
    have h1 := (Measure.measurePreserving_swap (μ := (ST3.cle4Law : Measure LoopCollection)) (ν := stateAndMarks ST2.Pcrit)).quasiMeasurePreserving.ae k2
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with Γ hΓ
    exact pole_sample (A := {x : State × Sphere | ((x.1,Γ),x.2) ∈ G}) (mG.preimage (by fun_prop : Measurable fun x : State × Sphere => ((x.1,Γ),x.2))) hΓ
  let κ' : Kernel P701.Target Sphere := ⟨fun T => (T.1.2 : Measure Sphere),P49.state_area_measurable.comp measurable_fst⟩
  have iκ : IsMarkovKernel κ' := ⟨fun T => inferInstanceAs (IsProbabilityMeasure (T.1.2 : Measure Sphere))⟩
  have mH : MeasurableSet {T : P701.Target | (T.1.2 : Measure Sphere) (Prod.mk T ⁻¹' Gᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left (κ := κ') mG.compl) (measurableSet_singleton 0)
  have k4 : ∀ᵐ T ∂P701.sphereLoops, (T.1.2 : Measure Sphere) (Prod.mk T ⁻¹' Gᶜ) = 0 := by
    have h1 : ∀ᵐ t ∂(ST3.cle4Law : Measure LoopCollection).prod (ST2.Pcrit : Measure State), t.swap ∈ {T : P701.Target | (T.1.2 : Measure Sphere) (Prod.mk T ⁻¹' Gᶜ) = 0} :=
      (Measure.ae_prod_iff_ae_ae (mH.preimage measurable_swap)).2 (k3.mono fun Γ hΓ => hΓ.mono fun s hs => ae_iff.1 hs)
    have h2 := (Measure.measurePreserving_swap (μ := (ST2.Pcrit : Measure State)) (ν := (ST3.cle4Law : Measure LoopCollection))).quasiMeasurePreserving.ae h1
    exact h2
  -- both sides have positive area
  have k5 := base_of_sample (p := fun T => ∀ i : Occurrence T.2, (occurrenceLoop i).IsSimple ∧ (OnePoint.infty : Sphere) ∉ (occurrenceLoop i).trace ∧
    ∀ b, 0 < (T.1.2 : Measure Sphere) (S08.sideDomain (occurrenceLoop i) b)) (by
      filter_upwards [P192.loops_two_sided h9, good_sample hC h9] with y a b i
      exact ⟨(b.2 i).1,(b.2 i).2.1,(P192.two_sided_facts (a i)).2.2⟩)
  have k6 : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, (pt 0 : Sphere) ∉ (occurrenceLoop i).trace := by
    have h1 : ∀ᵐ y ∂S09.sphereSamplingLaw, gaugeTarget .marks y ∈ {T : P701.Target | (P170.countingKernel T.2) {L | (pt 0 : Sphere) ∈ L.trace} = 0} := by
      filter_upwards [good_sample hC h9] with y hy
      refine measure_eq_zero_iff_ae_notMem.2 ((P189.ae_counting (p := fun L => L ∉ {L : Loop | (pt 0 : Sphere) ∈ L.trace})).2 fun j => ?_)
      obtain ⟨e,he⟩ := P1827.gauge_loops .marks y
      have h3 : occurrenceLoop j = (occurrenceLoop (e.symm j)).map (gaugeMap .marks y) := by rw [← he, e.apply_symm_apply]
      change (pt 0 : Sphere) ∉ (occurrenceLoop j).trace
      rw [h3, P38.loop_map_trace, ← gauge_first hy.1, (gaugeMap .marks y).injective.mem_set_image]
      exact (hy.2 _).2.2.1
    have mT : MeasurableSet {L : Loop | (pt 0 : Sphere) ∈ L.trace} := P170.measurableSet_trace.preimage (measurable_id.prodMk measurable_const)
    have mS : MeasurableSet {T : P701.Target | (P170.countingKernel T.2) {L | (pt 0 : Sphere) ∈ L.trace} = 0} :=
      ((Measure.measurable_coe mT).comp (P170.countingKernel.measurable.comp measurable_snd)) (measurableSet_singleton 0)
    have hg : Measurable (gaugeTarget .marks) := P589.gaugeTarget_measurable _
    have h2 := (ae_map_iff hg.aemeasurable mS).2 h1
    rw [P701.normalized_eq, P513.normalized_law hC] at h2
    exact h2.mono fun T hT => (P189.ae_counting (p := fun L => L ∉ {L : Loop | (pt 0 : Sphere) ∈ L.trace})).1 (measure_eq_zero_iff_ae_notMem.1 hT)
  filter_upwards [k4,k5,k6] with T a b c i d
  obtain ⟨b1,b2,b3⟩ := b i
  have hT := P495.sideDomains_twoSides b1 b2
  have a' : ∀ᵐ u ∂(T.1.2 : Measure Sphere), (T,u) ∈ G := (measure_eq_zero_iff_ae_notMem.1 a).mono fun u hu => not_not.1 hu
  have pick : ∀ e : Bool, ∃ u ∈ S08.sideDomain (occurrenceLoop i) e, (T,u) ∈ G := fun e => by
    by_contra hc
    push Not at hc
    exact (b3 e).ne' (measure_mono_null (fun u hu => hc u hu) (ae_iff.1 a'))
  have fin : ∀ (u : Sphere) (e : Bool), (T,u) ∈ G → (apart (occurrenceLoop i) u ↔ e = true) → (T,(occurrenceLoop i,e)) ∈ Q := fun u e hu he => by
    have h1 : (T,(occurrenceLoop i,decide (apart (occurrenceLoop i) u))) ∈ Q := (gG _).1 hu i
    have h2 : decide (apart (occurrenceLoop i) u) = e := by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact he
    rwa [h2] at h1
  obtain ⟨u,hu,gu⟩ := pick false
  obtain ⟨v,hv,gv⟩ := pick true
  have eu : connectedComponentIn (occurrenceLoop i).traceᶜ u = S08.sideDomain (occurrenceLoop i) false := hT.compA hu
  have ev : connectedComponentIn (occurrenceLoop i).traceᶜ v = S08.sideDomain (occurrenceLoop i) true := hT.symm.compA hv
  have h1 := fin u d gu
  have h2 := fin v d gv
  unfold apart at h1 h2
  rw [eu] at h1
  rw [ev] at h2
  have h0 : (pt 0 : Sphere) ∈ S08.sideDomain (occurrenceLoop i) false ∨ (pt 0 : Sphere) ∈ S08.sideDomain (occurrenceLoop i) true := hT.union.ge (c i)
  have hd : (pt 0 : Sphere) ∈ S08.sideDomain (occurrenceLoop i) false → (pt 0 : Sphere) ∉ S08.sideDomain (occurrenceLoop i) true := fun a b => hT.disj.le_bot ⟨a,b⟩
  cases d
  · simp only [Bool.false_eq_true, iff_false, not_not] at h1 h2
    exact h0.elim h1 h2
  · simp only [iff_true] at h1 h2
    exact h0.elim (fun g => h2 (hd g)) fun g => h1 fun k => hd k g

end CriticalFK.P2083
#print axioms CriticalFK.P2083.both_colours
