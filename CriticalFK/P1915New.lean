import CriticalFK.P1915Pair

/-! P1915: the painted auxiliary field of a surface input, for two new marks: it is the painted field for the old marks, moved to the
chart of the new marks (`draw_new`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P705
open P1872 (loopsOf)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩

theorem duo_fst {V D : Type} [MeasurableSpace V] [MeasurableSpace D] (Λ : Measure V) [IsProbabilityMeasure Λ] (κ : Kernel V D) [IsMarkovKernel κ] :
    (Λ ⊗ₘ κ).map Prod.fst = Λ := Measure.fst_compProd _ _

theorem duo_ae {V D : Type} [MeasurableSpace V] [MeasurableSpace D] (Λ : Measure V) [IsProbabilityMeasure Λ] (κ : Kernel V D) [IsMarkovKernel κ]
    {p : V × D → Prop} (hm : MeasurableSet {q | p q}) (h : ∀ᵐ v ∂Λ, ∀ᵐ d ∂κ v, p (v,d)) : ∀ᵐ q ∂Λ ⊗ₘ κ, p q := (Measure.ae_compProd_iff hm).2 h

/-! ### Surface inputs -/

def stateOf (v : SurfaceInput) : ST2.State := v.2.1.1.1.1.1
def marksOf (v : SurfaceInput) : Mk := v.2.1.1.1.2
theorem stateOf_measurable : Measurable stateOf := by unfold stateOf; fun_prop
theorem marksOf_measurable : Measurable marksOf := by unfold marksOf; fun_prop

/-- The target of a surface input. -/
def tau (v : SurfaceInput) : MarkedTarget := markedTarget v.2.1.1 v.2.1.2

/-- The input with the new marks. -/
def newInput (q : SurfaceInput × Duo) : SurfaceInput := withMarks q.1 (newTriple (marksOf q.1) q.2)

/-- Input and two new marks. -/
def withDuo (Λ : Measure SurfaceInput) : Measure (SurfaceInput × Duo) := Λ ⊗ₘ two.comap stateOf stateOf_measurable

theorem withMarks_measurable : Measurable fun q : SurfaceInput × Mk => withMarks q.1 q.2 := by unfold withMarks; fun_prop

theorem duo_exchange {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ] (hf : I01.FreeMarks Λ) :
    (withDuo Λ).map (fun q => (newInput q,(marksOf q.1 0,marksOf q.1 1))) = withDuo Λ :=
  exchange stateOf_measurable marksOf_measurable withMarks_measurable (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hf

/-- The marked sphere of the input lies in the class of the critical sphere. -/
def InClass (Λ : Measure SurfaceInput) : Prop := ∀ p : S09.SphereMarked → Prop, (∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → p z) →
  ∀ᵐ v ∂Λ, p v.2.1.1

theorem newInput_measurable : Measurable newInput :=
  withMarks_measurable.comp (measurable_fst.prodMk (newTriple_measurable.comp ((marksOf_measurable.comp measurable_fst).prodMk measurable_snd)))

theorem new_ae {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ] (hf : I01.FreeMarks Λ) {p : SurfaceInput → Prop} (hp : ∀ᵐ v ∂Λ, p v) :
    ∀ᵐ q ∂withDuo Λ, p q.1 ∧ p (newInput q) := by
  have h1 : (withDuo Λ).map Prod.fst = Λ := duo_fst Λ _
  have hm : Measurable fun q : SurfaceInput × Duo => (newInput q,(marksOf q.1 0,marksOf q.1 1)) :=
    newInput_measurable.prodMk (((measurable_pi_apply 0).comp (marksOf_measurable.comp measurable_fst)).prodMk
      ((measurable_pi_apply 1).comp (marksOf_measurable.comp measurable_fst)))
  have h2 : ∀ᵐ q ∂withDuo Λ, p q.1 := by rw [← h1] at hp; exact ae_of_ae_map measurable_fst.aemeasurable hp
  refine h2.and ?_
  have h3 := h2
  rw [← duo_exchange hf] at h3
  exact ae_of_ae_map hm.aemeasurable h3

/-- Same side in the sphere, same side in the chart. -/
theorem same_side {L : ST3.Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (f : ST3.Sphere ≃ₜ ST3.Sphere)
    {p q : ST3.Sphere} (hp : p ∉ L.trace) (hq : q ∉ L.trace) (c : Bool) :
    (p ∈ S08.sideDomain L c ↔ q ∈ S08.sideDomain L c) ↔ f q ∈ connectedComponentIn (L.map f).traceᶜ (f p) := by
  have T := P495.sideDomains_twoSides hs hi
  rw [P38.loop_map_trace, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn hp, f.injective.mem_set_image]
  have hd (z) : z ∈ S08.sideDomain L false → z ∉ S08.sideDomain L true := fun h h' => T.disj.le_bot ⟨h, h'⟩
  rcases T.union.ge hp with h | h
  · rw [T.compA h]
    rcases T.union.ge hq with k | k <;> have := hd p <;> have := hd q <;> cases c <;> tauto
  · rw [T.symm.compA h]
    rcases T.union.ge hq with k | k <;> have := hd p <;> have := hd q <;> cases c <;> tauto

/-- What is known of an input and two new marks. -/
structure Fine (q : SurfaceInput × Duo) : Prop where
  old : ST2.DistinctMarks (marksOf q.1)
  new : ST2.DistinctMarks (newTriple (marksOf q.1) q.2)
  moved : (draw (tau q.1)).map (pullm (coords (marksOf q.1) q.2)) = draw (tau (newInput q))

/-- **The painted field for the new marks.** -/
theorem draw_new (H : P1761.WallInputs) (M : P1758.MapInputs) (h9 : S08.P5_9) {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ]
    (hf : I01.FreeMarks Λ) (hc : InClass Λ) : ∀ᵐ q ∂withDuo Λ, Fine q := by
  have h2 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  have a1 : ∀ᵐ v ∂Λ, P705.GoodMarked v.2.1.1 ∧ Ok (gaugeTarget .marks v.2.1.1.1) := by
    refine hc (fun z => P705.GoodMarked z ∧ Ok (gaugeTarget .marks z.1)) ?_
    filter_upwards [P705.good_marked H.cle h9, P1827.gauge_ae H.cle .marks (base_ok H)] with z a b _
    exact ⟨a, b⟩
  have a2 : ∀ᵐ v ∂Λ, ∀ᵐ J ∂K2 (gaugeTarget .marks v.2.1.1.1).2, loopsOf J = (gaugeTarget .marks v.2.1.1.1).2 ∧ P209.Nice J := by
    refine hc (fun z => ∀ᵐ J ∂K2 (gaugeTarget .marks z.1).2, loopsOf J = (gaugeTarget .marks z.1).2 ∧ P209.Nice J) ?_
    have := P1827.gauge_ae H.cle .marks (p := fun t => ∀ᵐ J ∂K2 t.2, loopsOf J = t.2 ∧ P209.Nice J)
      (Measure.quasiMeasurePreserving_snd.ae (K2_ae H h2))
    exact this.mono fun z hz _ => hz
  have a3 : ∀ᵐ q ∂withDuo Λ, (coords (marksOf q.1) q.2,(tau q.1).1.2) ∈ Pairs' := by
    have b1 := hc (fun z => ∀ᵐ p ∂two z.1.1.1, (coords z.1.2 p,(gaugeTarget .marks z.1).2) ∈ Pairs')
      ((P192.marked_of_sample (pairs_ae H M)).mono fun z hz _ => hz)
    have m1 : Measurable fun q : SurfaceInput × Duo => coords (marksOf q.1) q.2 :=
      coords_measurable.comp ((marksOf_measurable.comp measurable_fst).prodMk measurable_snd)
    have m2 : Measurable fun v : SurfaceInput => v.2.1.1.1 := by fun_prop
    have m3 : Measurable fun v : SurfaceInput => (tau v).1.2 := ((P589.gaugeTarget_measurable .marks).comp m2).snd
    exact duo_ae Λ _ ((m1.prodMk (m3.comp measurable_fst)) (pairs'_measurable H)) b1
  filter_upwards [new_ae hf a1, new_ae hf a2, a3] with q ⟨⟨g1, o1⟩, g2, o2⟩ ⟨n1, _⟩ hp
  have d1 : ST2.DistinctMarks (marksOf q.1) := g1.1.1
  have d2 : ST2.DistinctMarks (newTriple (marksOf q.1) q.2) := g2.1.1
  refine ⟨d1, d2, ?_⟩
  have hne := coords_ne d1 d2
  obtain ⟨p1, p2⟩ := hp hne
  obtain ⟨i, hi⟩ := g1.2.1
  set L := q.1.2.1.1.2.1 with hL
  have s1 : L.IsSimple := hi ▸ (g1.1.2 i).1
  have s2 : (OnePoint.infty : ST3.Sphere) ∉ L.trace := hi ▸ (g1.1.2 i).2.1
  have s3 : marksOf q.1 0 ∉ L.trace := hi ▸ (g1.1.2 i).2.2.1
  have s4 : q.2.1 ∉ L.trace := hi ▸ (g2.1.2 i).2.2.1
  set f := S16.prescribedNormalization (marksOf q.1) with hfd
  have e0 : f (marksOf q.1 0) = pt 0 := normal_mark d1 0
  have e1 : pt (coords (marksOf q.1) q.2).1 = f q.2.1 := pt_coords_fst d1 d2
  have eL : (tau q.1).2.1.1 = L.map f := congrArg L.map (gaugeMap_marks _)
  have eΓ : (tau q.1).1.2 = ST3.mapCollection f q.1.2.1.1.1.1.2 := by simp [tau, markedTarget, gaugeTarget, hfd, marksOf]
  refine target_moved H hne o1 o2 ?_ ?_ p1 p2 n1 ?_ ?_ ?_ ?_
  · rw [eΓ]
    have : (tau (newInput q)).1.2 = ST3.mapCollection (S16.prescribedNormalization (newTriple (marksOf q.1) q.2)) q.1.2.1.1.1.1.2 := by
      simp [tau, markedTarget, gaugeTarget, newInput, withMarks]
    rw [this]; exact loops_new d1 d2 _
  · rw [eL]
    have : (tau (newInput q)).2.1.1 = L.map (S16.prescribedNormalization (newTriple (marksOf q.1) q.2)) := congrArg L.map (gaugeMap_marks _)
    rw [this]; exact loop_new d1 d2 _
  · obtain ⟨u, hu⟩ := P1827.gauge_loops .marks q.1.2.1.1.1
    exact ⟨u i, (hu i).trans (congrArg (fun K : ST3.Loop => K.map _) hi)⟩
  · rw [eL, ← e0, P38.loop_map_trace, f.injective.mem_set_image]; exact s3
  · rw [eL, e1, P38.loop_map_trace, f.injective.mem_set_image]; exact s4
  · rw [eL, e1, ← e0, ← same_side s1 s2 f s3 s4 q.1.2.1.1.2.2]
    change decide (marksOf q.1 0 ∈ S08.sideDomain L _) = decide (q.2.1 ∈ S08.sideDomain L _) ↔ _
    exact decide_eq_decide

end CriticalFK.P1915
#print axioms CriticalFK.P1915.draw_new
