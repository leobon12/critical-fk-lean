import CriticalFK.P208CountedExtension
import CriticalFK.P208MarkedIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem loopIntensity_counting_law (hb : S10.U6_1b) (p : Bool) :
    auxiliaryLaw.compProd (loopIntensity p) = Measure.sum (fun n : ℕ =>
      ((preliminaryLaw p).restrict {x | (x.2 n).isSome}).map
        (fun x => (x.1, selectedWall x.2 n))) := by
  rw [(hb p).2.2.2.1.2, wallCampbell,
    Measure.map_sum (measurable_fst.fst.prodMk measurable_snd).aemeasurable]
  congr 1
  funext n
  have hf : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
  have hg : Measurable (fun x : PalmSample => (x.1.1, x.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  rw [Measure.map_map hg hf]
  rfl

def markedSelected (B : Window) (k : ℕ × ℕ) : Set WallSample :=
  {x | (arcEnumeration B (selectedWall x.2 k.2) k.1).isSome} ∩
    {x | (x.2 k.2).isSome}

theorem measurable_markedSelected {B : Window}
    (he : ArcEnumerator B (arcEnumeration B)) (k : ℕ × ℕ) :
    MeasurableSet (markedSelected B k) := by
  exact (((measurable_id.prodMk ((measurable_selectedWall k.2).comp measurable_snd)))
    (P206.measurable_arcSelected he k.1)).inter (measurable_wallSelected k.2)

/-- The marked count is the double sum over loop slots and proper-arc slots.
Both auxiliary indices disappear in the observation. -/
theorem markedArcIntensity_counting_law (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B) :
    auxiliaryLaw.compProd (markedArcIntensity p B) = Measure.sum (fun k : ℕ × ℕ =>
      ((preliminaryLaw p).restrict (markedSelected B k)).map
        (fun x => (x.1, (selectedWall x.2 k.2, arcAt B (selectedWall x.2 k.2) k.1)))) := by
  have he := (hl.1 p B hB).1
  have hforget : Measurable (fun x : ArcSample => (x.1.1.1, (x.1.2, x.2))) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  rw [(hl.1 p B hB).2.2.2.1.2, arcCampbell,
    Measure.map_sum hforget.aemeasurable,
    ← Measure.sum_sum (fun n m =>
      ((preliminaryLaw p).restrict (markedSelected B (n, m))).map
        (fun x => (x.1, (selectedWall x.2 m, arcAt B (selectedWall x.2 m) n))))]
  congr 1
  funext n
  have hgraph : Measurable (fun x : PalmSample => (x, arcAt B x.2 n)) :=
    measurable_id.prodMk ((P206.measurable_arcAt he n).comp measurable_snd)
  have hread : Measurable (fun x : PalmSample => (x.1.1, (x.2, arcAt B x.2 n))) :=
    measurable_fst.fst.prodMk
      (measurable_snd.prodMk ((P206.measurable_arcAt he n).comp measurable_snd))
  rw [Measure.map_map hforget hgraph]
  simp only [Function.comp_def]
  rw [wallCampbell, Measure.restrict_sum _ (P206.measurable_arcSelected he n),
    Measure.map_sum hread.aemeasurable]
  congr 1
  funext m
  have hwall : Measurable (fun x : WallSample => (x, selectedWall x.2 m)) :=
    measurable_id.prodMk ((measurable_selectedWall m).comp measurable_snd)
  rw [Measure.restrict_map hwall (P206.measurable_arcSelected he n),
    Measure.restrict_restrict
      (hwall (P206.measurable_arcSelected he n)),
    Measure.map_map hread hwall]
  rfl

/-- A loop-intensity assertion holds for every listed wall in a conditional
sample, including after an independent conditional observation is retained. -/
theorem ae_conditional_walls_of (hb : S10.U6_1b) (p : Bool)
    {C : Type*} [MeasurableSpace C] (η : Kernel AuxiliaryField C) [IsSFiniteKernel η]
    (R : AuxiliaryField → Wall → C → Prop)
    (h : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity p).prod η), R x.1 x.2.1 x.2.2) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod η),
      ∀ W, Occurs x.2.1 W → R x.1 W x.2.2 := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  have hc := ae_counted_extension (preliminaryLaw p) auxiliaryLaw
    (loopIntensity p) η Prod.fst measurable_fst
    (fun n x => selectedWall x.2 n)
    (fun n => (measurable_selectedWall n).comp measurable_snd)
    (fun n => {x | (x.2 n).isSome}) measurable_wallSelected
    (loopIntensity_counting_law hb p) R h
  have hc' : ∀ᵐ x ∂(preliminaryLaw p).compProd (η.comap Prod.fst measurable_fst),
      ∀ W, Occurs x.1.2 W → R x.1.1 W x.2 := by
    filter_upwards [hc] with x hx
    rintro W ⟨n, hn⟩
    simpa [selectedWall, hn] using hx n (by simp [hn])
  rw [← (hb p).2.1.2] at hc'
  have hlaw := observation_extension_law
    (auxiliaryLaw.compProd (wallKernel p)) auxiliaryLaw (wallKernel p) η
    measurable_id (by rw [Measure.map_id])
  rw [← hlaw]
  exact MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff.mpr hc'

/-- The analogous transfer retains each proper component and its parent wall. -/
theorem ae_conditional_markedArcs_of (hb : S10.U6_1b) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B)
    {C : Type*} [MeasurableSpace C] (η : Kernel AuxiliaryField C) [IsSFiniteKernel η]
    (R : AuxiliaryField → (Wall × ArcData) → C → Prop)
    (h : ∀ᵐ x ∂auxiliaryLaw.compProd ((markedArcIntensity p B).prod η),
      R x.1 x.2.1 x.2.2) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod η),
      ∀ W, Occurs x.2.1 W → ∀ a : ArcData,
        ProperArc B W a.arc → a.level = W.level → R x.1 (W, a) x.2.2 := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsSFiniteKernel (markedArcIntensity p B) := (hl.1 p B hB).2.2.2.1.1
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  have he := (hl.1 p B hB).1
  have hc := ae_counted_extension (preliminaryLaw p) auxiliaryLaw
    (markedArcIntensity p B) η Prod.fst measurable_fst
    (fun (k : ℕ × ℕ) x => (selectedWall x.2 k.2, arcAt B (selectedWall x.2 k.2) k.1))
    (fun k => ((measurable_selectedWall k.2).comp measurable_snd).prodMk
      ((P206.measurable_arcAt he k.1).comp
        ((measurable_selectedWall k.2).comp measurable_snd)))
    (markedSelected B) (measurable_markedSelected he)
    (markedArcIntensity_counting_law hl p B hB) R h
  have hv : ∀ᵐ x ∂(preliminaryLaw p).compProd (η.comap Prod.fst measurable_fst),
      ValidSystem p x.1.2 := by
    exact ae_compProd_fst_of_ae _ (((hb p).1.2.2.1).mono (fun _ hx => hx.1))
  have hc' : ∀ᵐ x ∂(preliminaryLaw p).compProd (η.comap Prod.fst measurable_fst),
      ∀ W, Occurs x.1.2 W → ∀ a : ArcData,
        ProperArc B W a.arc → a.level = W.level → R x.1.1 (W, a) x.2 := by
    filter_upwards [hc, hv] with x hx hv
    intro W hW a ha hlevel
    obtain ⟨m, hm⟩ := hW
    obtain ⟨n, hn⟩ := (he.2 W (hv.1 W ⟨m, hm⟩).1).1 a.arc |>.mp ha
    have hmem : x.1 ∈ markedSelected B (n, m) := by
      simp [markedSelected, selectedWall, hm, hn]
    have heq : arcAt B W n = a := by cases a; simp_all [arcAt]
    simpa [selectedWall, hm, heq] using hx (n, m) hmem
  rw [← (hb p).2.1.2] at hc'
  have hlaw := observation_extension_law
    (auxiliaryLaw.compProd (wallKernel p)) auxiliaryLaw (wallKernel p) η
    measurable_id (by rw [Measure.map_id])
  rw [← hlaw]
  exact MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff.mpr hc'

theorem ae_conditional_swap {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} [SFinite μ]
    {κ : Kernel A B} [IsSFiniteKernel κ] {η : Kernel A C} [IsSFiniteKernel η]
    {R : A → B → C → Prop}
    (h : ∀ᵐ x ∂μ.compProd (κ.prod η), R x.1 x.2.1 x.2.2) :
    ∀ᵐ x ∂μ.compProd (η.prod κ), R x.1 x.2.2 x.2.1 := by
  rw [← Kernel.map_prod_swap κ η, Measure.compProd_map measurable_swap]
  exact ((MeasurableEquiv.refl A).prodCongr
    (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)).measurableEmbedding.ae_map_iff.mpr h

/-- Double Campbell null sets transfer to all counted pairs in two
conditionally independent preliminary samples. No determination is used. -/
theorem ae_conditional_pairs_of_doubleLaw (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) (B : Window) (hB : CoordinateBall B)
    (R : AuxiliaryField → Wall → Wall → ArcData → Prop)
    (h : ∀ᵐ x ∂doubleLaw p q B, R x.1 x.outer x.inner x.observed) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → ∀ a : ArcData,
        ProperArc B V a.arc → a.level = V.level → R x.1 W V a := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsMarkovKernel (wallKernel q) := (hb q).2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := (hl.1 q B hB).2.2.2.1.1
  have ho := ae_conditional_walls_of hb p (markedArcIntensity q B)
    (fun J W va => R J W va.1 va.2) h
  have hi := ae_conditional_markedArcs_of hb hl q B hB (wallKernel p)
    (fun J va S => ∀ W, Occurs S W → R J W va.1 va.2)
    (ae_conditional_swap (R := fun (J : AuxiliaryField) (S : WallSystem)
      (va : Wall × ArcData) => ∀ W, Occurs S W → R J W va.1 va.2) ho)
  have hi' := ae_conditional_swap (R := fun (J : AuxiliaryField) (T S : WallSystem) =>
    ∀ V, Occurs T V → ∀ a : ArcData, ProperArc B V a.arc → a.level = V.level →
      ∀ W, Occurs S W → R J W V a) hi
  filter_upwards [hi'] with x hx
  intro W V hW hV a ha hlevel
  exact hx V hV a ha hlevel W hW

end CriticalFK.P208
