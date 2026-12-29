import CriticalFK.P566Plan

/-! P1467: Borel selection of a bin and an endpoint datum from a local reading, with
pointwise correctness and a local conditional probability of every bin (Gap4 of P566). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace CriticalFK.P1467

/-- One measurable choice of the point together with its code, so that success is a Borel test. -/
theorem exists_coded {Z U W : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (ν : Measure Z) [IsFiniteMeasure ν] {Q : Set (Z × (U × W))} (hQ : MeasurableSet Q) :
    ∃ G : Z → U × W, Measurable G ∧ ∀ᵐ z ∂ν, (∃ u, (z, u) ∈ Q) → (z, G z) ∈ Q := by
  have hQ' : MeasurableSet (Prod.fst ⁻¹' Q : Set ((Z × (U × W)) × Unit)) := measurable_fst hQ
  obtain ⟨G, hG, h⟩ := IGBlueprint.Lib.N79_1Select.exists_select hQ' (fun _ : Unit => ν)
  refine ⟨G, hG, ?_⟩
  filter_upwards [h ()] with z hz
  rintro ⟨u, hu⟩
  obtain ⟨_, hw⟩ := hz ⟨u, (), hu⟩
  exact hw

/-- Almost every fibre is carried by a given conull Borel set and by its own field value. -/
theorem ae_fibre {X F : Type} [MeasurableSpace X] [MeasurableSpace F] [StandardBorelSpace F]
    (μ : Measure X) [IsProbabilityMeasure μ] {fields : X → F} (hf : Measurable fields)
    (K : Kernel F X) [IsMarkovKernel K]
    (hK : μ.map (fun ω => (fields ω, ω)) = (μ.map fields).compProd K)
    {N : Set X} (hN : MeasurableSet N) (hμN : ∀ᵐ ω ∂μ, ω ∈ N) :
    ∀ᵐ y ∂μ.map fields, ∀ᵐ ω ∂K y, ω ∈ N ∧ fields ω = y := by
  let _i := upgradeStandardBorel F
  have hS : MeasurableSet {p : F × X | p.2 ∈ N ∧ fields p.2 = p.1} :=
    (measurable_snd hN).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  have h : ∀ᵐ p ∂(μ.map fields).compProd K, p.2 ∈ N ∧ fields p.2 = p.1 := by
    rw [← hK]
    refine (ae_map_iff (hf.prodMk measurable_id).aemeasurable hS).2 ?_
    filter_upwards [hμN] with ω hω
    exact ⟨hω, rfl⟩
  exact Measure.ae_ae_of_ae_compProd h

theorem Gap4_of : CriticalFK.P566.Gap4 := by
  intro X F L Z Y W _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ fields loc read hfields hloc hread
    K hKm hK D hD J hJm hJ n hn C Q hQ hC T hT
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, hG, hsel⟩ := exists_coded (μ.map read) hQ
  obtain ⟨D₀, hD₀D, hD₀, hDae⟩ := hD.exists_measurable_subset_ae_eq
  -- a Borel conull set on which the graph describes `C`
  obtain ⟨N, hNC, hN, hNae⟩ : ∃ N : Set X,
      (∀ ω ∈ N, ∀ b v, C ω b v ↔ ∃ t, (read ω, ((b, v), t)) ∈ Q) ∧
        MeasurableSet N ∧ ∀ᵐ ω ∂μ, ω ∈ N := by
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hC)
    refine ⟨Nᶜ, fun ω hω => ?_, hN.compl, ?_⟩
    · by_contra h
      exact hω (hsub h)
    · exact measure_eq_zero_iff_ae_notMem.1 h0
  let S : Fin n → Set Z := fun b => {z | (z, G z) ∈ Q} ∩ {z | (G z).1.1 = b}
  have hS : ∀ b, MeasurableSet (S b) := fun b =>
    ((measurable_id.prodMk hG) hQ).inter
      ((measurable_fst.comp (measurable_fst.comp hG)) (measurableSet_singleton b))
  have hD₀iff : ∀ᵐ y ∂μ.map fields, y ∈ D → y ∈ D₀ := by
    filter_upwards [hDae.mem_iff] with y hy using hy.2
  refine ⟨fun ω => (G (read ω)).1.2, fun b => N ∩ fields ⁻¹' D₀ ∩ read ⁻¹' S b,
    measurable_snd.comp (measurable_fst.comp (hG.comp hread)), ?_, fun b => ⟨?_, ?_, ?_⟩⟩
  · refine measure_mono_ae ?_
    filter_upwards [hNae, ae_of_ae_map hfields.aemeasurable hD₀iff,
      ae_of_ae_map hread.aemeasurable hsel] with ω h1 h2 h3 hωT
    obtain ⟨hd, b, v, hv⟩ := hT ω hωT
    obtain ⟨t, ht⟩ := (hNC ω h1 b v).1 hv
    exact mem_iUnion.2 ⟨(G (read ω)).1.1, ⟨h1, h2 hd⟩, h3 ⟨_, ht⟩, rfl⟩
  · exact (hN.inter (hfields hD₀)).inter (hread (hS b))
  · refine ⟨fun l => J l (S b), J.measurable_coe (hS b), ?_⟩
    filter_upwards [hJ, hD₀iff, ae_fibre μ hfields K hK hN hNae] with y h1 h2 h3 hy
    rw [← h1 hy, Measure.map_apply hread (hS b)]
    refine measure_congr ?_
    filter_upwards [h3] with ω hω
    refine propext ⟨fun h => h.2, fun h => ⟨⟨hω.1, ?_⟩, h⟩⟩
    change fields ω ∈ D₀
    rw [hω.2]
    exact h2 hy
  · rintro ω ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨hD₀D h2, (hNC ω h1 b _).2 ⟨(G (read ω)).2, ?_⟩⟩
    have h4' : (G (read ω)).1.1 = b := h4
    rw [← h4']
    exact h3

end CriticalFK.P1467

#print axioms CriticalFK.P1467.Gap4_of
