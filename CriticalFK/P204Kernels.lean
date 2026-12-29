import CriticalFK.S10StatementsReconstruction
import CriticalFK.S10DefsDouble
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Constructing the arc intensities from a measurable component enumeration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P204

theorem measurable_option_getD {X : Type} [MeasurableSpace X] (d : X) :
    Measurable (fun o : Option X => o.getD d) := by
  intro A hA
  have hsome : MeasurableSet (some '' A : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
  have hnone : MeasurableSet ({none} : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases hd : d ∈ A
  · convert hsome.union hnone using 1
    ext o
    cases o <;> simp [hd]
  · convert hsome using 1
    ext o
    cases o <;> simp [hd]

theorem measurableSet_isSome {X : Type} [MeasurableSpace X] :
    MeasurableSet {o : Option X | o.isSome} := by
  have hnone : MeasurableSet ({none} : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  convert hnone.compl using 1
  ext o
  cases o <;> simp

theorem measurable_wall_level : Measurable S10.Wall.level :=
  measurable_snd.comp (measurable_snd.comp
    (comap_measurable (fun W : S10.Wall => (W.loop, W.leftPoint, W.level))))

theorem measurable_arcAt {B : Window}
    (h : Measurable (S10.arcEnumeration B)) (n : ℕ) :
    Measurable (fun W => S10.arcAt B W n) := by
  apply measurable_comap_iff.mpr
  exact ((measurable_option_getD _).comp ((measurable_pi_apply n).comp h)).prodMk
    measurable_wall_level

theorem measurableSet_arcSlot {B : Window}
    (h : Measurable (S10.arcEnumeration B)) (n : ℕ) :
    MeasurableSet {W : S10.Wall | (S10.arcEnumeration B W n).isSome} :=
  measurableSet_isSome.preimage ((measurable_pi_apply n).comp h)

theorem measurableEmbedding_graph {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} (hf : Measurable f) :
    MeasurableEmbedding (fun x => (x, f x)) := by
  apply MeasurableEmbedding.of_measurable_inverse (measurable_id.prodMk hf)
    (g := Prod.fst) _ measurable_fst (fun _ => rfl)
  have heq : Set.range (fun x => (x, f x)) = {x | f x.1 = x.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq, exists_eq_left]
  change MeasurableSet (Set.range (fun x => (x, f x)))
  rw [heq]
  exact measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd

theorem wall_measurableEq : MeasurableEq S10.Wall := by
  let := P12.loop_secondCountable
  let encode := fun W : S10.Wall => (W.loop, W.leftPoint, W.level)
  have hm : Measurable encode := comap_measurable _
  constructor
  convert measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd) using 1
  ext x
  rcases x with ⟨⟨L, z, k⟩, ⟨L', z', k'⟩⟩
  simp [Set.diagonal, encode]

/-- Counting a slot preserves the preliminary coupling's valid-wall event.
The graph embedding allows an arbitrary almost-everywhere predicate here. -/
theorem wallCampbell_valid_of (h : S10.U6_1b) (p : Bool) :
    ∀ᵐ x ∂S10.wallCampbell (S10.preliminaryLaw p), x.2.Valid := by
  let := wall_measurableEq
  rw [S10.wallCampbell, Measure.ae_sum_iff]
  intro n
  have hm : Measurable (fun x : S10.WallSample => S10.selectedWall x.2 n) :=
    (measurable_option_getD _).comp ((measurable_pi_apply n).comp measurable_snd)
  rw [(measurableEmbedding_graph hm).ae_map_iff]
  have hs : MeasurableSet {x : S10.WallSample | (x.2 n).isSome} :=
    measurableSet_isSome.preimage ((measurable_pi_apply n).comp measurable_snd)
  rw [ae_restrict_iff' hs]
  filter_upwards [(h p).1.2.2.1] with x hx hn
  apply (hx.1.1 (S10.selectedWall x.2 n) ?_).1
  refine ⟨n, ?_⟩
  cases he : x.2 n with
  | none => simp [he] at hn
  | some W => simp [S10.selectedWall, he]

theorem wallCampbell_enumeration_of (h : S10.U6_1b) (p : Bool) (B : Window)
    (hB : S10.ArcEnumerator B (S10.arcEnumeration B)) :
    ∀ᵐ x ∂S10.wallCampbell (S10.preliminaryLaw p),
      S10.ArcEnumeration B x.2 (S10.arcEnumeration B x.2) := by
  filter_upwards [wallCampbell_valid_of h p] with x hx
  exact hB.2 x.2 hx

theorem arcData_measurableEq : MeasurableEq S10.ArcData := by
  let encode := fun a : S10.ArcData => (a.arc, a.level)
  have hm : Measurable encode := comap_measurable _
  constructor
  convert measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd) using 1
  ext x
  rcases x with ⟨⟨a, k⟩, ⟨a', k'⟩⟩
  simp [Set.diagonal, encode]

/-- In the counting law every retained slot is a genuine proper arc, with
the selected wall's level. The `getD` defaults have no mass. -/
theorem arcCampbell_supported_of (h : S10.U6_1b) (p : Bool) (B : Window)
    (hB : S10.ArcEnumerator B (S10.arcEnumeration B)) :
    ∀ᵐ x ∂S10.arcCampbell p B,
      x.1.2.Valid ∧ S10.ProperArc B x.1.2 x.2.arc ∧ x.2.level = x.1.2.level := by
  let := arcData_measurableEq
  rw [S10.arcCampbell, Measure.ae_sum_iff]
  intro n
  have hm : Measurable (fun x : S10.PalmSample => S10.arcAt B x.2 n) :=
    (measurable_arcAt hB.1 n).comp measurable_snd
  have hs : MeasurableSet {x : S10.PalmSample | (S10.arcEnumeration B x.2 n).isSome} :=
    (measurableSet_arcSlot hB.1 n).preimage measurable_snd
  rw [(measurableEmbedding_graph hm).ae_map_iff, ae_restrict_iff' hs]
  filter_upwards [wallCampbell_valid_of h p] with x hx hn
  cases he : S10.arcEnumeration B x.2 n with
  | none => simp [he] at hn
  | some a =>
    have ha : S10.ProperArc B x.2 a := (hB.2 x.2 hx).1 a |>.mpr ⟨n, he⟩
    exact ⟨hx, by simpa [S10.arcAt, he] using ha, rfl⟩

/-- Restricting the observation coordinate commutes with forming the joint law. -/
theorem compProd_restrict_target {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {s : Set Y} (hs : MeasurableSet s) :
    μ.compProd (K.restrict hs) = (μ.compProd K).restrict (Prod.snd ⁻¹' s) := by
  ext A hA
  rw [Measure.compProd_apply hA, Measure.restrict_apply hA,
    Measure.compProd_apply (hA.inter (hs.preimage measurable_snd))]
  congr 1
  funext x
  rw [Kernel.restrict_apply, Measure.restrict_apply (hA.preimage measurable_prodMk_left)]
  rfl

/-- A measurable countable readout of an intensity has the expected joint law. -/
theorem counted_readout {X Y Z T : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (K : Kernel Y Z) [IsSFiniteKernel K]
    (q : X → Y × Z) (hq : Measurable q) (hK : ν.compProd K = μ.map q)
    (s : ℕ → Set Z) (hs : ∀ n, MeasurableSet (s n))
    (f : ℕ → Z → T) (hf : ∀ n, Measurable (f n)) :
    ν.compProd (Kernel.sum (fun n => (K.restrict (hs n)).map (f n))) =
      Measure.sum (fun n => (μ.restrict ((fun x => (q x).2) ⁻¹' s n)).map
        (fun x => ((q x).1, f n (q x).2))) := by
  rw [Measure.compProd_sum_right]
  congr 1
  funext n
  rw [Measure.compProd_map (hf n), compProd_restrict_target, hK,
    Measure.restrict_map hq ((hs n).preimage measurable_snd),
    Measure.map_map (measurable_id.prodMap (hf n)) hq]
  rfl

/-- The two intensity existence clauses require no SLE input once the
component enumerator is measurable. Only `U6_1b`'s loop-intensity clause is used. -/
theorem arc_intensities_of (h : S10.U6_1b) (p : Bool) (B : Window)
    (hB : Measurable (S10.arcEnumeration B)) :
    S10.IsArcIntensity p B (S10.arcIntensity p B) ∧
    IsSFiniteKernel (S10.arcIntensity p B) ∧
    S10.IsMarkedArcIntensity p B (S10.markedArcIntensity p B) ∧
    IsSFiniteKernel (S10.markedArcIntensity p B) := by
  have hloop := (h p).2.2.2.1
  let : IsSFiniteKernel (S10.loopIntensity p) := hloop.1
  let hs := measurableSet_arcSlot hB
  let f := fun n W => S10.arcAt B W n
  let K : Kernel S10.AuxiliaryField S10.ArcData :=
    Kernel.sum (fun n => ((S10.loopIntensity p).restrict (hs n)).map (f n))
  have hK : S10.IsArcIntensity p B K := by
    refine ⟨inferInstance, ?_⟩
    rw [S10.arcCampbell, Measure.map_sum (measurable_fst.fst.fst.prodMk measurable_snd).aemeasurable]
    rw [counted_readout _ _ _ _ (measurable_fst.fst.prodMk measurable_snd) hloop.2
      _ hs f (measurable_arcAt hB)]
    congr 1
    funext n
    have hmap : Measurable (fun x : S10.PalmSample => (x, S10.arcAt B x.2 n)) :=
      measurable_id.prodMk ((measurable_arcAt hB n).comp measurable_snd)
    rw [Measure.map_map (measurable_fst.fst.fst.prodMk measurable_snd) hmap]
    rfl
  have ha : S10.IsArcIntensity p B (S10.arcIntensity p B) :=
    Classical.epsilon_spec ⟨K, hK⟩
  let g := fun n W => (W, S10.arcAt B W n)
  let L : Kernel S10.AuxiliaryField (S10.Wall × S10.ArcData) :=
    Kernel.sum (fun n => ((S10.loopIntensity p).restrict (hs n)).map (g n))
  have hL : S10.IsMarkedArcIntensity p B L := by
    refine ⟨inferInstance, ?_⟩
    rw [S10.arcCampbell, Measure.map_sum
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)).aemeasurable]
    rw [counted_readout _ _ _ _ (measurable_fst.fst.prodMk measurable_snd) hloop.2
      _ hs g (fun n => measurable_id.prodMk (measurable_arcAt hB n))]
    congr 1
    funext n
    have hmap : Measurable (fun x : S10.PalmSample => (x, S10.arcAt B x.2 n)) :=
      measurable_id.prodMk ((measurable_arcAt hB n).comp measurable_snd)
    rw [Measure.map_map (measurable_fst.fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)) hmap]
    rfl
  have hm : S10.IsMarkedArcIntensity p B (S10.markedArcIntensity p B) :=
    Classical.epsilon_spec ⟨L, hL⟩
  exact ⟨ha, ha.1, hm, hm.1⟩

end CriticalFK.P204
