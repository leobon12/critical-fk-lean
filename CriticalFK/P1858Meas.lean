import CriticalFK.P1832Hist
import CriticalFK.P1587Places
import CriticalFK.P38LocalCollection
import CriticalFK.P704Core

/-! P1858: the scene of the limit is a Borel function of the embedded input. The loops with sign s are the loops whose trace is the frontier of a
cell with this sign; the frontier is read from the codes of the cells. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 K13 P1832 P1587
open P591 (placesOf)

abbrev Sph := ST1.Sphere

/-- The code of the frontier of the set with code w. -/
def edge (w : ℕ → Bool) : ℕ → Bool := fun i => w i && decide (∃ i', w i' = false ∧ (I01.ballUnion i' ∩ I01.ballUnion i).Nonempty)

theorem fill_closed (w : ℕ → Bool) : IsClosed (fill w) := by
  have h : fill w = ⋂ i ∈ {i | w i = false}, (I01.ballUnion i)ᶜ := by
    ext z
    simp only [fill, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h i hi hz => by simp [h i hz] at hi, fun h i hz => by
      by_contra hn; exact h i (by simpa using hn) hz⟩
  rw [h]
  exact isClosed_biInter fun i _ => (P591.ballUnion_open i).isClosed_compl

theorem edge_fill (w : ℕ → Bool) : fill (edge w) = frontier (fill w) := by
  rw [(fill_closed w).frontier_eq]
  ext z
  have h1 : z ∉ interior (fill w) ↔ ∀ i, z ∈ I01.ballUnion i → ∃ i', w i' = false ∧ (I01.ballUnion i' ∩ I01.ballUnion i).Nonempty := by
    constructor
    · intro h i hi
      by_contra hn
      push Not at hn
      refine h (mem_interior.2 ⟨_, fun y hy j hj => ?_, P591.ballUnion_open i, hi⟩)
      by_contra hw
      exact (hn j (by simpa using hw)).subset ⟨hj, hy⟩
    · intro h hz
      obtain ⟨i, hi, hi'⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) isOpen_interior (singleton_subset_iff.2 hz)
      obtain ⟨j, hj, y, hy, hy'⟩ := h i (hi rfl)
      have := interior_subset (hi' hy') j hy
      rw [hj] at this; cases this
  constructor
  · intro h
    refine ⟨fun i hi => ?_, h1.2 fun i hi => ?_⟩
    · have := h i hi; simp only [edge, Bool.and_eq_true] at this; exact this.1
    · have := h i hi; simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  · rintro ⟨h2, h3⟩ i hi
    simp only [edge, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h2 i hi, h1.1 h3 i hi⟩

theorem edge_measurable : Measurable edge := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun w : ℕ → Bool => decide (∃ i', w i' = false ∧ (I01.ballUnion i' ∩ I01.ballUnion i).Nonempty) := by
    refine measurable_to_bool ?_
    have : (fun w : ℕ → Bool => decide (∃ i', w i' = false ∧ (I01.ballUnion i' ∩ I01.ballUnion i).Nonempty)) ⁻¹' {true} =
        ⋃ i', ⋃ (_ : (I01.ballUnion i' ∩ I01.ballUnion i).Nonempty), {w : ℕ → Bool | w i' = false} := by
      ext w; simp [and_comm]
    rw [this]
    exact .iUnion fun i' => .iUnion fun _ => measurableSet_eq_fun (measurable_pi_apply i') measurable_const
  exact (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2)).comp ((measurable_pi_apply i).prodMk h)

theorem places_inj {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (h : placesOf A = placesOf B) : A = B := by
  have key : ∀ {A B : Set Sph}, IsClosed B → placesOf A = placesOf B → A ⊆ B := by
    intro A B hB h z hz
    by_contra hn
    obtain ⟨i, hi, hi'⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hB.isOpen_compl (singleton_subset_iff.2 hn)
    have h1 : placesOf A i = true := decide_eq_true ⟨z, hz, hi rfl⟩
    rw [h] at h1
    obtain ⟨y, hy, hy'⟩ := of_decide_eq_true h1
    exact hi' hy' hy
  exact (key hB h).antisymm (key hA h.symm)

/-- The places of the frontier of a cell in the chart `marks`. -/
def rimPlaces (a : S12.Address) (v : Input) : ℕ → Bool := placesOf (frontier (frame v.2.1.1.1 '' placed v a))

theorem rimPlaces_measurable (a : S12.Address) : Measurable (rimPlaces a) := by
  have h1 : Measurable fun w : ℕ → Bool => placesOf (fill w) := by
    refine measurable_pi_iff.2 fun l => measurable_to_bool ?_
    convert fill_measurable l using 1
    ext w; simp [placesOf]
  have h2 : Measurable fun v : Input => v.2.2 a := (measurable_pi_apply a).comp measurable_snd.snd
  have h3 : rimPlaces a = fun v : Input => P591.gaugeRead .marks (v.2.1.1.1,placesOf (fill (edge (v.2.2 a)))) := by
    funext v
    rw [← P591.gaugeRead_eq, edge_fill, Homeomorph.image_frontier]
    rfl
  rw [h3]
  exact (P591.gaugeRead_measurable _).comp (measurable_snd.fst.fst.fst.prodMk ((h1.comp edge_measurable).comp h2))

theorem tracePlaces_measurable : Measurable fun L : ST3.Loop => placesOf L.trace := by
  refine measurable_pi_iff.2 fun l => measurable_to_bool ?_
  refine (ST3.loopOf_continuous.measurable.measurableSet_preimage_iff_of_surjective
    (show Function.Surjective ST3.loopOf from Quot.mk_surjective)).mp ?_
  have h : ST3.loopOf ⁻¹' ((fun L : ST3.Loop => placesOf L.trace l) ⁻¹' {true}) =
      ⋃ t, {η : ST3.ParametrizedLoop | η t ∈ I01.ballUnion l} := by
    ext η
    simp only [mem_preimage, mem_singleton_iff, placesOf, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq, ST3.trace_loopOf]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨_, ⟨t, rfl⟩, h⟩⟩
  rw [h]
  exact (isOpen_iUnion fun t => (P591.ballUnion_open l).preimage (continuous_eval_const t)).measurableSet

/-- The sign bits of a node are s. -/
theorem signBit_measurable (a : S12.Address) (s : Bool) : MeasurableSet {v : Input | ∃ p, nodeAt v a = some p ∧ signOf p = (true,s)} := by
  have h : {v : Input | ∃ p, nodeAt v a = some p ∧ signOf p = (true,s)} =
      (fun v : Input => v.1 a) ⁻¹' (Sum.inr '' ((fun p : S12.PrimaryNode => (p.2.1,p.2.2.1)) ⁻¹' {(true,s)})) := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, nodeAt, signOf, mem_image, mem_singleton_iff]
    cases v.1 a <;> simp
  rw [h]
  have h2 : Measurable fun p : S12.PrimaryNode => (p.2.1,p.2.2.1) := by fun_prop
  exact ((measurable_pi_apply a).comp measurable_fst) (measurableSet_inr_image.2 (h2 (measurableSet_singleton _)))

theorem hasSign_measurable (s : Bool) : MeasurableSet {p : Input × ST3.Loop | HasSign p.1 s p.2.trace} := by
  have h : {p : Input × ST3.Loop | HasSign p.1 s p.2.trace} = ⋃ a : S12.Address,
      (Prod.fst ⁻¹' {v : Input | ∃ p, nodeAt v a = some p ∧ signOf p = (true,s)} ∩ {p | rimPlaces a p.1 = placesOf p.2.trace}) := by
    ext ⟨v, L⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, HasSign]
    refine exists_congr fun a => ⟨fun ⟨p, h1, h2, h3⟩ => ⟨⟨p, h1, h2⟩, congrArg placesOf h3⟩, fun ⟨⟨p, h1, h2⟩, h3⟩ => ⟨p, h1, h2, ?_⟩⟩
    exact places_inj isClosed_frontier (P170.trace_isCompact L).isClosed h3
  rw [h]
  exact .iUnion fun a => (measurable_fst (signBit_measurable a s)).inter
    (measurableSet_eq_fun ((rimPlaces_measurable a).comp measurable_fst) (tracePlaces_measurable.comp measurable_snd))

theorem target_eq (v : Input) : framed v.2.1.1.1 = I01.gaugeTarget .marks v.2.1.1.1 := rfl

theorem framed_measurable : Measurable fun v : Input => framed v.2.1.1.1 :=
  (P589.gaugeTarget_measurable .marks).comp measurable_snd.fst.fst.fst

theorem signed_measurable (s : Bool) : Measurable fun v : Input => signed v s := by
  have hs : ∀ v : Input, MeasurableSet {L : ST3.Loop | HasSign v s L.trace} := fun v =>
    (measurable_prodMk_left (x := v)) (hasSign_measurable s)
  have h1 : ∀ v, signed v s = P13.recoverCollection ((P13.counting (loops v)).restrict {L : ST3.Loop | HasSign v s L.trace}) := fun v => by
    rw [← P38.counting_filterCollection (hs v), P13.recoverCollection_counting]
    exact P38.collection_ext fun a => rfl
  rw [funext h1]
  refine P13.recoverCollection_measurable.comp (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  have hl : Measurable fun v : Input => loops v := framed_measurable.snd
  let κ : Kernel Input ST3.Loop := P170.countingKernel.comap loops hl
  have h2 := Kernel.measurable_kernel_prodMk_left (κ := κ) ((hasSign_measurable s).inter (measurable_snd hB))
  refine (congrArg Measurable (funext fun v => ?_)).mp h2
  change P13.counting (loops v) _ = ((P13.counting (loops v)).restrict {L : ST3.Loop | HasSign v s L.trace}) B
  rw [Measure.restrict_apply hB, inter_comm]
  rfl

theorem side_measurable : MeasurableSet {p : Input × Sph | p.2 ∈ frame p.1.2.1.1.1 '' S08.sideDomain p.1.2.1.1.2.1 p.1.2.1.1.2.2} := by
  have h : {p : Input × Sph | p.2 ∈ frame p.1.2.1.1.1 '' S08.sideDomain p.1.2.1.1.2.1 p.1.2.1.1.2.2} =
      (fun p : Input × Sph => ((p.1.2.1.1.2.1,p.1.2.1.1.2.2),ST2.normalizingMap p.1.2.1.1.1.2 p.2)) ⁻¹'
        {x : (ST3.Loop × Bool) × ST3.Sphere | x.2 ∈ S08.sideDomain x.1.1 x.1.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Homeomorph.image_eq_preimage_symm]
    rfl
  rw [h]
  refine Measurable.prodMk (by fun_prop) ?_ P170.measurableSet_side
  exact P48.measurable_normalizingMap.comp ((measurable_fst.snd.fst.fst.fst.snd).prodMk measurable_snd)

/-- **The scene is a Borel function of the input.** -/
theorem limitScene_measurable : Measurable limitScene := by
  have h1 : Measurable fun v : Input => (framed v.2.1.1.1).1.2 :=
    (show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable).comp framed_measurable.fst
  have h2 : Measurable fun v : Input => (framed v.2.1.1.1).1.2.toFiniteMeasure.restrict
      (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2) := by
    refine Measurable.subtype_mk (h := fun v : Input => ((framed v.2.1.1.1).1.2.toFiniteMeasure.restrict _).2)
      (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
    let κ : Kernel Input Sph := ⟨fun v => ((framed v.2.1.1.1).1.2 : Measure Sph), P48.measurable_probability_coe.comp h1⟩
    have : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure ((framed x.2.1.1.1).1.2 : Measure Sph))⟩
    have h3 := Kernel.measurable_kernel_prodMk_left (κ := κ) (side_measurable.inter (measurable_snd hB))
    refine (congrArg Measurable (funext fun v => ?_)).mp h3
    have e : ((((framed v.2.1.1.1).1.2.toFiniteMeasure.restrict (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2) :
        FiniteMeasure Sph)) : Measure Sph) B =
        ((framed v.2.1.1.1).1.2 : Measure Sph).restrict (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2) B := rfl
    refine Eq.trans ?_ e.symm
    rw [Measure.restrict_apply hB, inter_comm]
    rfl
  exact (h1.prodMk h2).prodMk (((P704.gaugeLoop_measurable .marks).comp measurable_snd.fst.fst).prodMk
    ((signed_measurable true).prodMk (signed_measurable false)))

end CriticalFK.P1858
#print axioms CriticalFK.P1858.limitScene_measurable
