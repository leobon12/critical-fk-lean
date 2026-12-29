import CriticalFK.P2083Law
import CriticalFK.P1990Plan

/-! P2083, part 5: the class of the signs. `Q0` is one measure on triples (J, J', number), the same for all surfaces of both kinds: loops of CLE4, J and J' independent draws given
the loops, a wall of J' by counting measure for which J and J' have the same colours. Main claim (`signs_below`, `signs_above`): the law of (real field, triple) has the null sets of
the product of the law of the real field and `Q0`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10 I01 P705 P1622 K13
open ST2 (Sphere)
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

theorem zero_off (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, (pt 0 : Sphere) ∉ (occurrenceLoop i).trace := by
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
  exact h2.mono fun T hT => P189.ae_counting.1 (measure_eq_zero_iff_ae_notMem.1 hT)

theorem paint_ac (H : P1761.WallInputs) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ L b, (loopKernel Γ).map (paintField L b) ≪ loopKernel Γ := by
  obtain ⟨-,h⟩ := kernel_move H.cle H.six up_measurable up_law measurable_id measurable_id (fun _ => rfl) (loops_raise H)
  filter_upwards [h] with Γ e L b
  have mp : Measurable (paintField L b) := (paintField_measurable H.six).comp (measurable_prodMk_left (x := (L,b)))
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h1 : loopKernel Γ (up ⁻¹' N) = 0 := by rw [← Measure.map_apply up_measurable hN, e]; exact h0
  rw [Measure.map_apply mp hN]
  refine measure_mono_null (fun J hJ => ?_) (measure_union_null h0 h1)
  rcases paintField_cases L b J with h | h
  · exact .inl (by rwa [mem_preimage, h] at hJ)
  · exact .inr (by rwa [mem_preimage, h] at hJ)

/-- Numbered twins. -/
def number (n : ℕ) (t : Twin) : P1990.Marks := (t.2.1,(t.2.2,n))
theorem number_measurable (n : ℕ) : Measurable (number n) := by unfold number; fun_prop
def FitSet (n : ℕ) : Set Twin := {t | Fit t.2.1 t.2.2 n}
theorem fitSet_measurable (h6 : S10.P6_1) (n : ℕ) : MeasurableSet (FitSet n) := (fit_measurable h6 n).preimage measurable_snd

/-- **The class of the signs.** -/
def Q0 : Measure P1990.Marks := Measure.sum fun n => (twins.restrict (FitSet n)).map (number n)

instance Q0_sfinite : SFinite Q0 := by unfold Q0; infer_instance

theorem Q0_null (h6 : S10.P6_1) {N : Set P1990.Marks} (hN : MeasurableSet N) : Q0 N = 0 ↔ ∀ᵐ t ∂twins, ∀ n, Fit t.2.1 t.2.2 n → number n t ∉ N := by
  rw [Q0, Measure.sum_apply _ hN, ENNReal.tsum_eq_zero, ae_all_iff]
  refine forall_congr' fun n => ?_
  rw [Measure.map_apply (number_measurable n) hN, measure_eq_zero_iff_ae_notMem, ae_restrict_iff' (fitSet_measurable h6 n)]
  rfl

/-- Null sets of (real field) × (class of the signs), read in the chart. -/
def Clean (κ : SurfaceKind) (A : Set (PlaneField × P1990.Marks)) : Prop :=
  ∀ᵐ T ∂P701.sphereLoops, ∀ᵐ r ∂P701.heightLaw κ, ∀ᵐ t ∂(loopKernel T.2).prod (loopKernel T.2), ∀ n, Fit t.1 t.2 n → (realOf T r,(t.1,(t.2,n))) ∉ A

theorem clean_set (h6 : S10.P6_1) {A : Set (PlaneField × P1990.Marks)} (hA : MeasurableSet A) :
    MeasurableSet {z : (P701.Target × ℝ) × (AuxiliaryField × AuxiliaryField) | ∀ n, Fit z.2.1 z.2.2 n → (realOf z.1.1 z.1.2,(z.2.1,(z.2.2,n))) ∉ A} := by
  rw [show {z : (P701.Target × ℝ) × (AuxiliaryField × AuxiliaryField) | ∀ n, Fit z.2.1 z.2.2 n → (realOf z.1.1 z.1.2,(z.2.1,(z.2.2,n))) ∉ A} =
    ⋂ n, {z | Fit z.2.1 z.2.2 n → (realOf z.1.1 z.1.2,(z.2.1,(z.2.2,n))) ∉ A} by ext; simp]
  refine MeasurableSet.iInter fun n => MeasurableSet.imp ((fit_measurable h6 n).preimage measurable_snd) ?_
  exact (hA.preimage (f := fun z : (P701.Target × ℝ) × (AuxiliaryField × AuxiliaryField) => ((realOf z.1.1 z.1.2,(z.2.1,(z.2.2,n))) : PlaneField × P1990.Marks))
    ((realOf_measurable.comp measurable_fst).prodMk (by fun_prop))).compl

/-- For a measurable set of (p, t): "almost no t" is measurable in p. -/
theorem pairs_set {B : Type} [MeasurableSpace B] {c : B → LoopCollection} (hc : Measurable c) {G : Set (B × (AuxiliaryField × AuxiliaryField))} (hG : MeasurableSet G) :
    MeasurableSet {p : B | ∀ᵐ t ∂(loopKernel (c p)).prod (loopKernel (c p)), (p,t) ∈ G} := by
  have h1 : Measurable fun p : B => ((loopKernel ×ₖ loopKernel).comap c hc) p (Prod.mk p ⁻¹' Gᶜ) := Kernel.measurable_kernel_prodMk_left hG.compl
  convert h1 (measurableSet_singleton 0) using 1
  ext p
  rw [mem_preimage, Kernel.comap_apply, Kernel.prod_apply]
  rfl

theorem field_meas : Measurable fun s : ST2.State => ST2.localField 2 s.1 := (P11.measurable_localField 2).comp continuous_fst.measurable
instance realLaw_prob (κ : SurfaceKind) : IsProbabilityMeasure (P701.realLaw κ) := by
  have hu : IsProbabilityMeasure P701.unitRealLaw := (Measure.isProbabilityMeasure_map_iff field_meas.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (Lib.N25_2.measurable_shiftMap).aemeasurable).2 inferInstance

def reading (p : ST2.State × ℝ) : PlaneField := shift (ST2.localField 2 p.1.1) p.2
theorem reading_measurable : Measurable reading := Lib.N25_2.measurable_shiftMap.comp ((field_meas.comp measurable_fst).prodMk measurable_snd)
theorem reading_law (κ : SurfaceKind) : P701.realLaw κ = ((ST2.Pcrit : Measure ST2.State).prod (P701.heightLaw κ)).map reading := by
  have hs : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have := Measure.map_prod_map (ST2.Pcrit : Measure ST2.State) (P701.heightLaw κ) field_meas measurable_id
  rw [Measure.map_id] at this
  rw [P701.realLaw, P701.unitRealLaw, this, Measure.map_map hs (field_meas.prodMap measurable_id)]; rfl

/-- For a measurable set of pairs, "almost every b" is measurable. -/
theorem most {B D : Type} [MeasurableSpace B] [MeasurableSpace D] (ν : Measure B) [SFinite ν] {E : Set (D × B)} (hE : MeasurableSet E) : MeasurableSet {d | ∀ᵐ b ∂ν, (d,b) ∈ E} :=
  (measurable_measure_prodMk_left (ν := ν) hE.compl) (measurableSet_singleton 0)

def Off (A : Set (PlaneField × P1990.Marks)) : Set (PlaneField × Twin) := {z | ∀ n, Fit z.2.2.1 z.2.2.2 n → (z.1,number n z.2) ∉ A}
theorem off_measurable (h6 : S10.P6_1) {A : Set (PlaneField × P1990.Marks)} (hA : MeasurableSet A) : MeasurableSet (Off A) := by
  rw [show Off A = ⋂ n, {z | Fit z.2.2.1 z.2.2.2 n → (z.1,number n z.2) ∉ A} by ext; simp [Off]]
  exact MeasurableSet.iInter fun n => MeasurableSet.imp ((fit_measurable h6 n).preimage measurable_snd.snd)
    (hA.preimage (f := fun z : PlaneField × Twin => (z.1,number n z.2)) (measurable_fst.prodMk ((number_measurable n).comp measurable_snd))).compl

/-- For the sphere s, the height r and the loops: almost no pair of fields meets A. -/
def Free (A : Set (PlaneField × P1990.Marks)) : Set ((ST2.State × LoopCollection) × ℝ) :=
  {p | ∀ᵐ t ∂(loopKernel p.1.2).prod (loopKernel p.1.2), ∀ n, Fit t.1 t.2 n → (realOf p.1 p.2,(t.1,(t.2,n))) ∉ A}
theorem free_measurable (h6 : S10.P6_1) {A : Set (PlaneField × P1990.Marks)} (hA : MeasurableSet A) : MeasurableSet (Free A) := pairs_set measurable_fst.snd (clean_set h6 hA)

theorem off_free (h6 : S10.P6_1) {A : Set (PlaneField × P1990.Marks)} (hA : MeasurableSet A) (p : ST2.State × ℝ) :
    (∀ᵐ t ∂twins, (reading p,t) ∈ Off A) ↔ ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ((p.1,Γ),p.2) ∈ Free A := by
  have m3 : MeasurableSet {t : Twin | (reading p,t) ∈ Off A} := measurable_prodMk_left (x := reading p) (off_measurable h6 hA)
  rw [twins, Measure.ae_compProd_iff m3]
  refine eventually_congr (Eventually.of_forall fun Γ => ?_)
  rw [Kernel.prod_apply]; rfl

theorem clean_iff (h6 : S10.P6_1) (κ : SurfaceKind) {A : Set (PlaneField × P1990.Marks)} (hA : MeasurableSet A) :
    ((P701.realLaw κ).prod Q0) A = 0 ↔ Clean κ A := by
  have m1 := free_measurable h6 hA
  have e1 : ((P701.realLaw κ).prod Q0) A = 0 ↔ ∀ᵐ h ∂P701.realLaw κ, ∀ᵐ t ∂twins, (h,t) ∈ Off A := by
    rw [Measure.measure_prod_null hA]
    exact eventually_congr (Eventually.of_forall fun h => Q0_null h6 (measurable_prodMk_left hA))
  have e2 : (∀ᵐ h ∂P701.realLaw κ, ∀ᵐ t ∂twins, (h,t) ∈ Off A) ↔ ∀ᵐ p ∂(ST2.Pcrit : Measure ST2.State).prod (P701.heightLaw κ), ∀ᵐ t ∂twins, (reading p,t) ∈ Off A := by
    rw [reading_law]
    exact ae_map_iff reading_measurable.aemeasurable (most twins (off_measurable h6 hA))
  have m4 : MeasurableSet {z : (ST2.State × ℝ) × LoopCollection | ((z.1.1,z.2),z.1.2) ∈ Free A} := m1.preimage (f := fun z : (ST2.State × ℝ) × LoopCollection => ((z.1.1,z.2),z.1.2)) (by fun_prop)
  rw [e1, e2, eventually_congr (Eventually.of_forall (off_free h6 hA))]
  refine (Measure.ae_prod_iff_ae_ae (most (ST3.cle4Law : Measure LoopCollection) m4)).trans ?_
  have e3 : Clean κ A ↔ ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ᵐ r ∂P701.heightLaw κ, ((s,Γ),r) ∈ Free A :=
    Measure.ae_prod_iff_ae_ae (most (P701.heightLaw κ) m1)
  rw [e3]
  refine eventually_congr (Eventually.of_forall fun s => ?_)
  exact Measure.ae_ae_comm (p := fun (r : ℝ) (Γ : LoopCollection) => ((s,Γ),r) ∈ Free A) (m1.preimage (f := fun z : ℝ × LoopCollection => ((s,z.2),z.1)) (by fun_prop))

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- Real field and marks. -/
def signs (e : P1990.Stand) : PlaneField × P1990.Marks := (e.1.1,P1990.marks e)
theorem signs_measurable : Measurable signs := measurable_fst.fst.prodMk P1990.marks_measurable

theorem signs_shown (r : Explored) : signs (P1990.stand r) = (realOf (shown r).1.1 (shown r).1.2.2,((shown r).2.1,((shown r).2.2,r.2.1.1.2.2.1))) := by
  unfold shown; rw [P1853.seen_target]; rfl

theorem kernel_ac (H : P1761.WallInputs) : ∀ᵐ T ∂P701.sphereLoops, ∀ (L : Loop) (b : Bool) (r : ℝ), P1853.seenKernel (T,(L,b),r) = (loopKernel T.2).map (paintField L b) ∧
    (loopKernel T.2).map (paintField L b) ≪ loopKernel T.2 := by
  have h1 : ∀ᵐ T ∂P701.sphereLoops, ∀ L b, (loopKernel T.2).map (paintField L b) ≪ loopKernel T.2 := Measure.quasiMeasurePreserving_snd.ae (paint_ac H)
  filter_upwards [seen_paint H.cle H.six,h1] with T a b L c r using ⟨a L c r,b L c⟩

/-- **Below.** -/
theorem signs_below (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    (P1990.standLaw x q).map signs ≪ (P701.realLaw κ).prod Q0 := by
  have hC := H.cle
  have h6 := H.six
  have i1 := seenKernel_markov hC h6
  have i3 := K13.surface_finite hx
  have i4 : IsFiniteMeasure ((inputLaw x).map K13.seen) := Measure.isFiniteMeasure_map _ _
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h1 := (clean_iff h6 κ hA).1 h0
  have mG := clean_set h6 hA
  let G := {z : (P701.Target × ℝ) × (AuxiliaryField × AuxiliaryField) | ∀ n, Fit z.2.1 z.2.2 n → (realOf z.1.1 z.1.2,(z.2.1,(z.2.2,n))) ∉ A}
  have m1 : MeasurableSet {p : P701.Target × ℝ | ∀ᵐ t ∂(loopKernel p.1.2).prod (loopKernel p.1.2), (p,t) ∈ G} := pairs_set measurable_fst.snd mG
  have h2 : ∀ᵐ p ∂P701.sphereLoops.prod (P701.heightLaw κ), (∀ᵐ t ∂(loopKernel p.1.2).prod (loopKernel p.1.2), (p,t) ∈ G) := (Measure.ae_prod_iff_ae_ae m1).2 h1
  have h3 : ∀ᵐ p ∂P701.sphereLoops.prod (P701.heightLaw κ), _ := Measure.quasiMeasurePreserving_fst.ae (kernel_ac H)
  have hm : Measurable fun u : MarkedTarget => (u.1,u.2.2) := by fun_prop
  have h4 := ae_of_ae_map hm.aemeasurable ((seen_below hC hx).ae_le (h2.and h3))
  have mG' : MeasurableSet {z : MarkedTarget × (AuxiliaryField × AuxiliaryField) | ((z.1.1,z.1.2.2),z.2) ∈ G} := mG.preimage (by fun_prop)
  have h5 : ∀ᵐ z ∂(inputLaw x).map K13.seen ⊗ₘ (P1853.seenKernel ×ₖ P1853.seenKernel), ((z.1.1,z.1.2.2),z.2) ∈ G := by
    refine (Measure.ae_compProd_iff mG').2 (h4.mono fun u hu => ?_)
    obtain ⟨e,a⟩ := hu.2 u.2.1.1 u.2.1.2 u.2.2
    rw [Kernel.prod_apply, show P1853.seenKernel u = _ from e]
    exact (a.prod a).ae_le hu.1
  rw [← stand_seen hC h6 hx hq] at h5
  have h6' := ae_of_ae_map shown_measurable.aemeasurable h5
  rw [P1990.standLaw, Measure.map_map signs_measurable P1990.stand_measurable, Measure.map_apply (signs_measurable.comp P1990.stand_measurable) hA, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h6',fit_ae H h9 hx hq] with r a b
  change signs (P1990.stand r) ∉ A
  rw [signs_shown]
  exact a _ b.1

/-- **Above.** -/
theorem signs_above (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    (P701.realLaw κ).prod Q0 ≪ (P1990.standLaw x q).map signs := by
  have hC := H.cle
  have h6 := H.six
  have i1 := seenKernel_markov hC h6
  have i3 := K13.surface_finite hx
  have i4 : IsFiniteMeasure ((inputLaw x).map K13.seen) := Measure.isFiniteMeasure_map _ _
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => (clean_iff h6 κ hA).2 ?_
  rw [P1990.standLaw, Measure.map_map signs_measurable P1990.stand_measurable, Measure.map_apply (signs_measurable.comp P1990.stand_measurable) hA, measure_eq_zero_iff_ae_notMem] at h0
  let G : Set (MarkedTarget × (AuxiliaryField × AuxiliaryField)) :=
    {z | ∀ n, IsFirst z.2.2 n → (wallAt z.2.2 n).loop = z.1.2.1.1 → (realOf z.1.1 z.1.2.2,(z.2.1,(z.2.2,n))) ∉ A}
  have mG : MeasurableSet G := by
    rw [show G = ⋂ n, {z | IsFirst z.2.2 n → (wallAt z.2.2 n).loop = z.1.2.1.1 → (realOf z.1.1 z.1.2.2,(z.2.1,(z.2.2,n))) ∉ A} by ext; simp [G]]
    refine MeasurableSet.iInter fun n => MeasurableSet.imp ((isFirst_measurable h6 n).preimage measurable_snd.snd) (MeasurableSet.imp ?_ ?_)
    · exact measurableSet_eq_fun (P209.measurable_loop.comp ((wallAt_measurable h6 n).comp measurable_snd.snd)) (by fun_prop)
    · exact (hA.preimage (f := fun z : MarkedTarget × (AuxiliaryField × AuxiliaryField) => ((realOf z.1.1 z.1.2.2,(z.2.1,(z.2.2,n))) : PlaneField × P1990.Marks))
        ((realOf_measurable.comp (measurable_fst.fst.prodMk measurable_fst.snd.snd)).prodMk (by fun_prop))).compl
  have h1 : ∀ᵐ r ∂K13.jointInput x q, shown r ∈ G := by
    filter_upwards [h0,fit_ae H h9 hx hq] with r a b n hn hl
    have := b.2 n hn hl
    subst this
    change signs (P1990.stand r) ∉ A at a
    rwa [signs_shown] at a
  have h2 := (ae_map_iff shown_measurable.aemeasurable mG).2 h1
  rw [stand_seen hC h6 hx hq] at h2
  have h3 := Measure.ae_ae_of_ae_compProd h2
  have mU : MeasurableSet {u : MarkedTarget | ∀ᵐ t ∂(P1853.seenKernel ×ₖ P1853.seenKernel) u, (u,t) ∈ G} := (Kernel.measurable_kernel_prodMk_left mG.compl) (measurableSet_singleton 0)
  have h4 := seen_above hC h9 hx mU h3
  have ht : ∀ᵐ T ∂P701.sphereLoops, ∀ᵐ t ∂(loopKernel T.2).prod (loopKernel T.2), (P209.Nice t.1 ∧ loopsOf t.1 = T.2) ∧ P209.Nice t.2 ∧ loopsOf t.2 = T.2 := by
    have h0 : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ᵐ t ∂(loopKernel Γ).prod (loopKernel Γ), (P209.Nice t.1 ∧ loopsOf t.1 = Γ) ∧ P209.Nice t.2 ∧ loopsOf t.2 = Γ := by
      refine (Measure.ae_ae_of_ae_compProd (twins_ae hC h6 (ae_nice h6))).mono fun Γ h => ?_
      rwa [Kernel.prod_apply] at h
    exact Measure.quasiMeasurePreserving_snd.ae h0
  unfold Clean
  filter_upwards [h4,ht,zero_off hC h9,kernel_ac H] with T a b c d
  have ico : Countable (Occurrence T.2) := ST3.occurrence_countable T.2
  have a' : ∀ᵐ r ∂P701.heightLaw κ, ∀ (i : Occurrence T.2) (e : Bool), (T,(occurrenceLoop i,e),r) ∈ {u : MarkedTarget | ∀ᵐ t ∂(P1853.seenKernel ×ₖ P1853.seenKernel) u, (u,t) ∈ G} :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun e => a i e
  refine a'.mono fun r hr => ?_
  have h5 : ∀ᵐ t ∂(loopKernel T.2).prod (loopKernel T.2), ∀ (i : Occurrence T.2) (e : Bool), ((T,(occurrenceLoop i,e),r),(paintField (occurrenceLoop i) e t.1,paintField (occurrenceLoop i) e t.2)) ∈ G := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun e => ?_
    have mp : Measurable (paintField (occurrenceLoop i) e) := (paintField_measurable h6).comp (measurable_prodMk_left (x := (occurrenceLoop i,e)))
    have h6' := hr i e
    rw [mem_ofPred_eq, Kernel.prod_apply, (d (occurrenceLoop i) e r).1, Measure.map_prod_map _ _ mp mp] at h6'
    exact ae_of_ae_map (mp.prodMap mp).aemeasurable h6'
  filter_upwards [h5,b] with t f g n hn
  obtain ⟨⟨n1,l1⟩,n2,l2⟩ := g
  obtain ⟨o,-,-⟩ := first_occurs n2 hn.1
  obtain ⟨W',o2,e2⟩ := wall_transfer n1 n2 (l1.trans l2.symm) o
  obtain ⟨i,hi⟩ : ∃ i : Occurrence T.2, occurrenceLoop i = (wallAt t.2 n).loop := by rw [← l2]; exact wall_occurrence n2 o
  have h0' : (pt 0 : Sphere) ∉ (wallAt t.2 n).loop.trace := hi ▸ c i
  have hb : blue (wallAt t.2 n).loop (pt 0) t.1 ↔ blue (wallAt t.2 n).loop (pt 0) t.2 := by
    have h7 := hn.2
    rw [← e2] at h7 h0' ⊢
    exact blue_turn n1 n2 o2 o e2 (n1.noPole false W' o2) h0' h7
  have h8 := f i (decide (blue (wallAt t.2 n).loop (pt 0) t.2))
  rw [hi] at h8
  have p1 : paintField (wallAt t.2 n).loop (decide (blue (wallAt t.2 n).loop (pt 0) t.2)) t.1 = t.1 := ite_eq_left (by rw [decide_eq_true_iff]; exact hb)
  have p2 : paintField (wallAt t.2 n).loop (decide (blue (wallAt t.2 n).loop (pt 0) t.2)) t.2 = t.2 := ite_eq_left (by rw [decide_eq_true_iff])
  rw [p1, p2] at h8
  exact h8 n hn.1 rfl

end Surface

/-- **`P1990.Gap1`.** -/
theorem apart_core (H : P1761.WallInputs) (h9 : S08.P5_9) : P1990.Gap1 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q hq
  have im := hq.markov
  have a := signs_below H h9 hx.1 hq
  have b := signs_above H h9 hx.1 hq
  have ip := P1990.stand_prob H.cle H.six hx.1 (q := q)
  have ic : IsProbabilityMeasure ((P1990.standLaw x q).map signs) := (Measure.isProbabilityMeasure_map_iff signs_measurable.aemeasurable).2 ip
  have e1 : ((P1990.standLaw x q).map signs).map Prod.fst = (P1990.standLaw x q).map fun e => e.1.1 := Measure.map_map measurable_fst signs_measurable
  have e2 : ((P1990.standLaw x q).map signs).map Prod.snd = (P1990.standLaw x q).map P1990.marks := Measure.map_map measurable_snd signs_measurable
  have s1 : SFinite ((P1990.standLaw x q).map fun e => e.1.1) := inferInstance
  have s2 : SFinite ((P1990.standLaw x q).map P1990.marks) := inferInstance
  have c1 := a.map measurable_fst
  have c2 := a.map measurable_snd
  have d1 := b.map measurable_fst
  have d2 := b.map measurable_snd
  rw [e1] at c1 d1
  rw [e2] at c2 d2
  rw [Measure.map_fst_prod] at c1 d1
  rw [Measure.map_snd_prod, measure_univ, one_smul] at c2 d2
  have hQ : Q0 univ ≠ 0 := fun h => by
    have h0 : Q0 = 0 := Measure.measure_univ_eq_zero.1 h
    rw [h0, Measure.prod_zero] at a
    exact (IsProbabilityMeasure.ne_zero _) (Measure.absolutelyContinuous_zero_iff.1 a)
  have c1' : ((P1990.standLaw x q).map fun e => e.1.1) ≪ P701.realLaw κ := c1.trans Measure.smul_absolutelyContinuous
  have d1' : P701.realLaw κ ≪ (P1990.standLaw x q).map fun e => e.1.1 := (Measure.absolutelyContinuous_smul hQ).trans d1
  exact ⟨a.trans (d1'.prod d2),(c1'.prod c2).trans b⟩

end CriticalFK.P2083
#print axioms CriticalFK.P2083.apart_core
