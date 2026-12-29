import CriticalFK.P1262Tight

/-! P1339: spaces whose finite laws can be read from one standard Borel code.
Closed under products, countable powers and adjoining a coproduct; contains the
J1 paths. No completeness of the J1 metric is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1339

/-- One measurable code in a standard Borel space; every finite law has a
measurable decoder which inverts the code almost everywhere. -/
def Readable (X : Type) [MeasurableSpace X] : Prop :=
  ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (_ : Nonempty C)
    (c : X → C), Measurable c ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ],
      ∃ G : C → X, Measurable G ∧ ∀ᵐ x ∂μ, G (c x) = x

theorem Readable.of_standard (X : Type) [MeasurableSpace X] [h : StandardBorelSpace X]
    [hn : Nonempty X] : Readable X :=
  ⟨X, inferInstance, h, hn, id, measurable_id, fun _ _ =>
    ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩⟩

theorem Readable.prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (hX : Readable X) (hY : Readable Y) : Readable (X × Y) := by
  obtain ⟨C, _, _, _, c, hc, hG⟩ := hX
  obtain ⟨D, _, _, _, d, hd, hH⟩ := hY
  refine ⟨C × D, inferInstance, inferInstance, inferInstance, Prod.map c d, hc.prodMap hd, ?_⟩
  intro μ _
  obtain ⟨G, mG, eG⟩ := hG (μ.map Prod.fst)
  obtain ⟨H, mH, eH⟩ := hH (μ.map Prod.snd)
  refine ⟨Prod.map G H, mG.prodMap mH, ?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable eG,
    ae_of_ae_map measurable_snd.aemeasurable eH] with x h1 h2
  exact Prod.ext h1 h2

theorem Readable.pi {ι : Type} [Countable ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (hX : ∀ i, Readable (X i)) : Readable (∀ i, X i) := by
  choose C m s n c hc hG using hX
  refine ⟨∀ i, C i, inferInstance, inferInstance, inferInstance, fun x i => c i (x i),
    measurable_pi_iff.2 fun i => (hc i).comp (measurable_pi_apply i), ?_⟩
  intro μ _
  choose G mG eG using fun i => hG i (μ.map fun x => x i)
  refine ⟨fun y i => G i (y i),
    measurable_pi_iff.2 fun i => (mG i).comp (measurable_pi_apply i), ?_⟩
  filter_upwards [ae_all_iff.2 fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (eG i)] with x hx
  exact funext hx

theorem Readable.sum {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (hX : Readable X) (hY : Readable Y) : Readable (X ⊕ Y) := by
  obtain ⟨C, _, _, _, c, hc, hG⟩ := hX
  obtain ⟨D, _, _, _, d, hd, hH⟩ := hY
  let c₀ : C := Classical.arbitrary C
  let d₀ : D := Classical.arbitrary D
  refine ⟨Bool × C × D, inferInstance, inferInstance, inferInstance,
    Sum.elim (fun x => (true, c x, d₀)) (fun y => (false, c₀, d y)),
    Measurable.sumElim (measurable_const.prodMk (hc.prodMk measurable_const))
      (measurable_const.prodMk (measurable_const.prodMk hd)), ?_⟩
  intro μ _
  have il : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h => measurableSet_inl_image.2 h⟩
  have ir : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h => measurableSet_inr_image.2 h⟩
  have f1 : IsFiniteMeasure (μ.comap (Sum.inl : X → X ⊕ Y)) :=
    ⟨by rw [il.comap_apply]; exact measure_lt_top _ _⟩
  have f2 : IsFiniteMeasure (μ.comap (Sum.inr : Y → X ⊕ Y)) :=
    ⟨by rw [ir.comap_apply]; exact measure_lt_top _ _⟩
  obtain ⟨G, mG, eG⟩ := hG (μ.comap Sum.inl)
  obtain ⟨H, mH, eH⟩ := hH (μ.comap Sum.inr)
  refine ⟨fun p => if p.1 = true then .inl (G p.2.1) else .inr (H p.2.2),
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_inl.comp (mG.comp (measurable_fst.comp measurable_snd)))
      (measurable_inr.comp (mH.comp (measurable_snd.comp measurable_snd))), ?_⟩
  rw [ae_iff, il.comap_apply] at eG
  rw [ae_iff, ir.comap_apply] at eH
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null eG eH)
  rintro (x | y) hz
  · exact Or.inl ⟨x, fun h => hz (by simp [h]), rfl⟩
  · exact Or.inr ⟨y, fun h => hz (by simp [h]), rfl⟩

/-- The J1 paths, by `P1262`. -/
theorem readable_path : Readable S08.VectorPath := by
  refine ⟨P1262.Code, inferInstance, inferInstance, inferInstance, P1262.code,
    P1262.measurable_code, ?_⟩
  intro μ _
  have hA : NullMeasurableSet {y : P1262.Code | IsCadlag (P1262.decode y)} (μ.map P1262.code) :=
    P463.null_cadlag _ P1262.measurable_decode
  obtain ⟨S, hS, mS, hSA⟩ := hA.exists_measurable_subset_ae_eq
  classical
  let G : P1262.Code → S08.VectorPath := fun y =>
    if h : y ∈ S then ⟨P1262.decode y, hS h⟩ else GMCTilings.stepPath 1 (fun _ => 0)
  refine ⟨G, ?_, ?_⟩
  · apply GMCTilings.CadlagPath.measurable_of_forall_eval
    intro t
    have he : (fun y => G y t) = fun y => if y ∈ S then P1262.decode y t
        else (GMCTilings.stepPath 1 (fun _ => 0) : S08.VectorPath) t := by
      funext y
      by_cases h : y ∈ S
      · simp only [G, dite_eq_left h, ite_eq_left h]
      · simp only [G, dite_eq_right h, ite_eq_right h]
    rw [he]
    exact Measurable.ite mS (P1262.measurable_decode.comp (measurable_id.prodMk measurable_const))
      measurable_const
  · filter_upwards [ae_of_ae_map P1262.measurable_code.aemeasurable hSA.mem_iff] with x hx
    have hxS : P1262.code x ∈ S := hx.2 (by
      rw [P1262.decode_code]; exact x.cadlag)
    simp only [G, dite_eq_left hxS]
    exact GMCTilings.CadlagPath.ext (P1262.decode_code x)

end CriticalFK.P1339
