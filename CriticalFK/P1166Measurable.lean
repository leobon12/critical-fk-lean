import CriticalFK.P1166Loops
import CriticalFK.P1063Walls

/-! The unsigned observable is Borel in the collection and the loop, and the
unsigned counting measure of a sphere law only depends on the collection law.
Hence it is invariant under every map which preserves that law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203

local instance : MeasurableSpace LoopPoint := borel LoopPoint
local instance : BorelSpace LoopPoint := ⟨rfl⟩
local instance : MeasurableSpace LoopSequence := borel LoopSequence
local instance : BorelSpace LoopSequence := ⟨rfl⟩

/-- Read a function of the loop at a point of the pointed loop space. -/
def atPoint {β : Type*} (d : β) (φ : ST3.Loop → β) : LoopPoint → β
  | .none => d
  | .some V => φ V.val

theorem measurable_atPoint {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] (d : β)
    {φ : ST3.Loop → X → β} (hφ : Measurable fun x : ST3.Loop × X => φ x.1 x.2) :
    Measurable fun x : LoopPoint × X => atPoint d (fun V => φ V x.2) x.1 := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  let := P12.Pointed.secondCountable P12.loopWeight defaultWall.loop defaultWall_diameter
  have hw : LipschitzWith 2 P12.loopWeight.w :=
    LipschitzWith.of_dist_le_mul fun a b => P12.loopWeight.lip a b
  have : PolishSpace (P12.Pos P12.loopWeight) :=
    (isOpen_lt continuous_const hw.continuous).polishSpace
  have hs : LipschitzWith 2 (P12.Pointed.some : P12.Pos P12.loopWeight → LoopPoint) :=
    LipschitzWith.of_dist_le_mul fun a b => P12.Pointed.dist_some_le P12.loopWeight a b
  have he : MeasurableEmbedding (P12.Pointed.some : P12.Pos P12.loopWeight → LoopPoint) :=
    hs.continuous.measurableEmbedding fun _ _ h => P12.Pointed.some.inj h
  have h := (he.prodMap (MeasurableEmbedding.id (α := X))).measurable_extend
    (g := fun x : P12.Pos P12.loopWeight × X => φ x.1.val x.2) (g' := fun _ => d)
    (hφ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
    measurable_const
  convert h using 1
  funext x
  obtain ⟨p, y⟩ := x
  cases p with
  | none =>
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨⟨a, b⟩, h⟩
      cases congrArg Prod.fst h
  | some V =>
    exact ((he.prodMap (MeasurableEmbedding.id (α := X))).injective.extend_apply
      (fun x : P12.Pos P12.loopWeight × X => φ x.1.val x.2) (fun _ => d) (V, y)).symm

theorem measurable_slot (n : ℕ) : Measurable fun f : LoopSequence => f n := by
  have h : LipschitzWith 1 (fun f : LoopSequence => f n) :=
    LipschitzWith.of_dist_le_mul fun f g => by simpa using P12.seq_dist_apply_le f g n
  exact h.continuous.measurable

theorem sequenceCollection_surjective : Function.Surjective sequenceCollection := fun Γ => by
  obtain ⟨f, hf⟩ := P12.decode_surjective (P12.collectionEquiv Γ)
  exact ⟨f, by rw [sequenceCollection, hf, Equiv.symm_apply_apply]⟩

/-- A function of a collection and another variable is Borel as soon as it is
Borel in every listing of the collection. -/
theorem measurable_of_sequence {X β : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace β]
    {F : ST3.LoopCollection × X → β}
    (hF : Measurable fun x : LoopSequence × X => F (sequenceCollection x.1, x.2)) :
    Measurable F := by
  let := loopSequence_polish
  let := ST3.collection_polish
  exact ((measurable_sequenceCollection.prodMap measurable_id).measurable_comp_iff_of_surjective
    (sequenceCollection_surjective.prodMap Function.surjective_id)).1 hF

/-- Products over the collection are products over any of its listings. -/
theorem occurrence_tprod (f : LoopSequence) (φ : ST3.Loop → ℝ) :
    (∏' i : ST3.Occurrence (sequenceCollection f), φ (ST3.occurrenceLoop i)) =
      ∏' n, atPoint 1 φ (f n) := by
  let R := P12.decodeRep f
  have h := R.injective.tprod_eq (f := fun n => atPoint 1 φ (f n)) (fun n hn =>
    R.covers n fun h0 => hn (by change atPoint 1 φ (f n) = 1; rw [h0]; rfl))
  simp only [R.value] at h
  exact h

theorem occurrence_tsum (f : LoopSequence) (φ : ST3.Loop → ℝ≥0∞) :
    (∑' i : ST3.Occurrence (sequenceCollection f), φ (ST3.occurrenceLoop i)) =
      ∑' n, atPoint 0 φ (f n) := by
  let R := P12.decodeRep f
  have h := R.injective.tsum_eq (f := fun n => atPoint 0 φ (f n)) (fun n hn =>
    R.covers n fun h0 => hn (by change atPoint 0 φ (f n) = 0; rw [h0]; rfl))
  simp only [R.value] at h
  exact h

theorem multipliable_slots (χ : PlaneTest) {L : ST3.Loop} (hL : 0 < L.diameter)
    (f : LoopSequence) : Multipliable fun n => atPoint 1 (loopCos χ L) (f n) := by
  let R := P12.decodeRep f
  have h := R.injective.multipliable_iff (f := fun n => atPoint 1 (loopCos χ L) (f n))
    (fun n hn => by
      by_contra h1
      exact hn (R.covers n fun h0 => h1 (by rw [h0]; rfl)))
  refine h.1 ?_
  refine (multipliable_loopCos χ hL (sequenceCollection f)).congr fun i => ?_
  exact (congrArg (atPoint 1 (loopCos χ L)) (R.value i)).symm

theorem measurable_diameter : Measurable fun L : ST3.Loop => L.diameter :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ST3.diameter_lipschitz a b).continuous.measurable

theorem loop_standardBorel : StandardBorelSpace ST3.Loop := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  infer_instance

theorem measurable_loopChar (χ : PlaneTest) :
    Measurable fun x : ST3.LoopCollection × ST3.Loop => loopChar χ x.1 x.2 := by
  let := loop_standardBorel
  apply measurable_of_sequence
  have hp : MeasurableSet {x : LoopSequence × ST3.Loop | 0 < x.2.diameter} :=
    measurableSet_lt measurable_const (measurable_diameter.comp measurable_snd)
  have hs (n : ℕ) : Measurable fun x : LoopSequence × ST3.Loop =>
      atPoint 1 (loopCos χ x.2) (x.1 n) :=
    (measurable_atPoint (1 : ℝ) (φ := fun V L => loopCos χ L V) (measurable_loopCos χ)).comp
      (((measurable_slot n).comp measurable_fst).prodMk measurable_snd)
  let G : ℕ → LoopSequence × ST3.Loop → ℝ := fun N x =>
    if 0 < x.2.diameter then ∏ n ∈ Finset.range N, atPoint 1 (loopCos χ x.2) (x.1 n) else 0
  refine measurable_of_tendsto_metrizable (f := G) (fun N =>
    (Finset.measurable_fun_prod _ fun n _ => hs n).ite hp measurable_const) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨f, L⟩
  dsimp only [G, loopChar]
  split_ifs with hL
  · rw [occurrence_tprod]
    exact (multipliable_slots χ hL f).hasProd.tendsto_prod_nat
  · exact tendsto_const_nhds

/-- Sum over the occurrences of a collection. -/
def occurrenceSum (g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞) (Γ : ST3.LoopCollection) : ℝ≥0∞ :=
  ∑' i : ST3.Occurrence Γ, g (Γ, ST3.occurrenceLoop i)

theorem measurable_occurrenceSum {g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞} (hg : Measurable g) :
    Measurable (occurrenceSum g) := by
  let := loopSequence_polish
  let := ST3.collection_polish
  refine (measurable_sequenceCollection.measurable_comp_iff_of_surjective
    sequenceCollection_surjective).1 ?_
  have he : occurrenceSum g ∘ sequenceCollection = fun f : LoopSequence =>
      ∑' n, atPoint 0 (fun V => g (sequenceCollection f, V)) (f n) := by
    funext f
    exact occurrence_tsum f fun V => g (sequenceCollection f, V)
  rw [he]
  refine Measurable.tsum fun n => ?_
  exact (measurable_atPoint (0 : ℝ≥0∞) (φ := fun V f => g (sequenceCollection f, V))
    (hg.comp ((measurable_sequenceCollection.comp measurable_snd).prodMk measurable_fst))).comp
      ((measurable_slot n).prodMk measurable_id)

/-- The loops of a listed valid system are the occurrences of its collection. -/
theorem occurrenceSum_unmarked {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞) :
    occurrenceSum g (unmarked S) =
      ∑' n, if (S n).isSome then g (unmarked S, (selectedWall S n).loop) else 0 := by
  obtain ⟨f, hf⟩ := enumerates_sequence (valid_enumerates_unmarked hS)
  have hc : sequenceCollection f = unmarked S :=
    (unmarked_eq_of_enumerates (sequenceCollection_enumerates f hf)).symm
  rw [occurrenceSum, ← hc]
  refine (occurrence_tsum f fun V => g (sequenceCollection f, V)).trans ?_
  refine tsum_congr fun n => ?_
  have hn : f n = P12.Pointed.of P12.loopWeight (selectedWall S n).loop := congrFun hf n
  rw [hn]
  cases hs : S n with
  | none =>
    have h0 : ¬ 0 < P12.loopWeight.w (selectedWall S n).loop := by
      change ¬ 0 < (selectedWall S n).loop.diameter
      rw [selectedWall, hs, Option.getD_none, defaultWall_diameter]
      exact lt_irrefl _
    simp only [P12.Pointed.of, dite_eq_right h0, Option.isSome_none, Bool.false_eq_true, ite_false,
      atPoint]
  | some W =>
    have hw : selectedWall S n = W := by rw [selectedWall, hs, Option.getD_some]
    have h0 : 0 < P12.loopWeight.w (selectedWall S n).loop := by
      rw [hw]
      exact P38.simple_loop_positive_diameter (hS.1 W ⟨n, hs⟩).1.1
    simp only [P12.Pointed.of, dite_eq_left h0, Option.isSome_some, ite_true, atPoint]

/-- The unsigned Campbell integral is an integral against the collection law. -/
theorem lintegral_unsigned {p : Bool} {Q : Measure WallSample} (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    {g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (unmarked x.1.2, x.2.loop) ∂wallCampbell Q =
      ∫⁻ Γ, occurrenceSum g Γ ∂Q.map fun x => unmarked x.2 := by
  have hG : Measurable fun x : PalmSample => g (unmarked x.1.2, x.2.loop) :=
    hg.comp ((measurable_unmarked.comp measurable_fst.snd).prodMk
      (P206.measurable_wallCode.fst.comp measurable_snd))
  have hs (n : ℕ) : Measurable fun x : WallSample => (x, selectedWall x.2 n) :=
    measurable_id.prodMk ((P208.measurable_selectedWall n).comp measurable_snd)
  rw [lintegral_map (measurable_occurrenceSum hg) measurable_unmarked_sample, wallCampbell,
    lintegral_sum_measure]
  have h1 (n : ℕ) : ∫⁻ x, g (unmarked x.1.2, x.2.loop)
      ∂(Q.restrict {x | (x.2 n).isSome}).map (fun x => (x, selectedWall x.2 n)) =
      ∫⁻ x, (if (x.2 n).isSome then g (unmarked x.2, (selectedWall x.2 n).loop) else 0) ∂Q := by
    rw [lintegral_map hG (hs n), ← lintegral_indicator (P208.measurable_wallSelected n)]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 (n : ℕ) : Measurable fun x : WallSample =>
      if (x.2 n).isSome then g (unmarked x.2, (selectedWall x.2 n).loop) else 0 :=
    Measurable.ite (P208.measurable_wallSelected n) (hG.comp (hs n)) measurable_const
  simp_rw [h1]
  rw [← lintegral_tsum fun n => (h2 n).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hv] with x hx
  exact (occurrenceSum_unmarked hx g).symm

theorem occurrenceSum_map (f : ST3.Sphere ≃ₜ ST3.Sphere) (Γ : ST3.LoopCollection)
    (g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞) :
    occurrenceSum g (ST3.mapCollection f Γ) =
      occurrenceSum (fun x => g (ST3.mapCollection f x.1, x.2.map f)) Γ := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  unfold occurrenceSum
  rw [← e.tsum_eq]
  exact tsum_congr fun i => by rw [he]

theorem measurable_loop_map (f : ST3.Sphere ≃ₜ ST3.Sphere) :
    Measurable fun L : ST3.Loop => L.map f := by
  have h : Continuous fun L : ST3.Loop => L.map f := (P12.Curve.map_uniformContinuous f).continuous
  exact h.measurable

theorem lintegral_unsigned_map {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2) {f : ST3.Sphere ≃ₜ ST3.Sphere}
    (hf : (Q.map fun x => unmarked x.2).map (ST3.mapCollection f) = Q.map fun x => unmarked x.2)
    {g : ST3.LoopCollection × ST3.Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (ST3.mapCollection f (unmarked x.1.2), x.2.loop.map f) ∂wallCampbell Q =
      ∫⁻ x, g (unmarked x.1.2, x.2.loop) ∂wallCampbell Q := by
  have hm := (ST3.mapCollection_continuous f).measurable
  rw [lintegral_unsigned hv hg, ← hf, lintegral_map (measurable_occurrenceSum hg) hm,
    lintegral_unsigned hv (g := fun x => g (ST3.mapCollection f x.1, x.2.map f))
      (hg.comp ((hm.comp measurable_fst).prodMk ((measurable_loop_map f).comp measurable_snd)))]
  simp_rw [occurrenceSum_map]

end CriticalFK.P1166
