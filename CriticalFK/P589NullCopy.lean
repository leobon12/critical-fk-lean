import CriticalFK.P266Geometry
import CriticalFK.I01StatementsActual8

/-! A null copy of the sample space allows testing the global Borel assertion
in variational measurability with any measurable family of homeomorphisms. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P589
open I01

theorem coordinate_exact {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (ω : Ω) (j : ℕ) (z : ST1.Sphere) :
    x.coordinate ω j z = ST4.uniformization
      (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2
        ((x.placement ω j).symm z) := by
  obtain ⟨f, hf⟩ := (ST4.uniformization_spec_of P266.uniformizationExists
    (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2).1.1
  have h : ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z,
      g z = ST4.uniformization (ST1.representative (x.finite j ω).1.1).1
        (x.finite j ω).1.2 ((x.placement ω j).symm z) :=
    ⟨(x.placement ω j).symm.trans f, fun z => congrFun hf _⟩
  rw [SpatialData.coordinate, dif_pos h]
  exact h.choose_spec z

def nullExtension {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : SpatialData (Ω ⊕ Ω) where
  index := x.index
  law := x.law.map Sum.inl
  finite j := Sum.elim (x.finite j) (x.finite j)
  limit := Sum.elim x.limit x.limit
  placement s j := match s with
    | .inl ω => x.placement ω j
    | .inr ω => (x.placement ω j).trans ((x.coordinate ω j).trans (H ω j).symm)

theorem nullExtension_coordinate_left {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (ω : Ω) (j : ℕ) :
    (nullExtension x H).coordinate (.inl ω) j = x.coordinate ω j := rfl

theorem nullExtension_coordinate_right {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (ω : Ω) (j : ℕ) :
    (nullExtension x H).coordinate (.inr ω) j = H ω j := by
  ext z
  rw [coordinate_exact]
  change ST4.uniformization (ST1.representative (x.finite j ω).1.1).1
    (x.finite j ω).1.2 ((x.placement ω j).symm
      ((x.coordinate ω j).symm (H ω j z))) = H ω j z
  rw [← coordinate_exact, Homeomorph.apply_symm_apply]

theorem nullExtension_isExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (hx : IsSpatialExtraction x)
    (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere) :
    IsSpatialExtraction (nullExtension x H) := by
  haveI : IsProbabilityMeasure x.law := hx.2.1
  refine ⟨hx.1, ?_, ?_, hx.2.2.2.1.sumElim hx.2.2.2.1, ?_, ?_⟩
  · change IsProbabilityMeasure (x.law.map Sum.inl)
    infer_instance
  · intro j
    refine ⟨(hx.2.2.1 j).1.sumElim (hx.2.2.1 j).1, ?_⟩
    change (x.law.map Sum.inl).map (Sum.elim (x.finite j) (x.finite j)) = _
    rw [Measure.map_map ((hx.2.2.1 j).1.sumElim (hx.2.2.1 j).1) measurable_inl]
    exact (hx.2.2.1 j).2
  · change (x.law.map Sum.inl).map (Sum.elim x.limit x.limit) = _
    rw [Measure.map_map (hx.2.2.2.1.sumElim hx.2.2.2.1) measurable_inl]
    exact hx.2.2.2.2.1
  · have hi : MeasurableEmbedding (@Sum.inl Ω Ω) :=
      ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩
    exact hi.ae_map_iff.mpr hx.2.2.2.2.2

theorem nullExtension_forward_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω)
    (hx : ∀ j, Measurable (fun ω =>
      (⟨x.coordinate ω j, (x.coordinate ω j).continuous⟩ : C(_, _))))
    (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere)
    (hH : ∀ j, Measurable (fun ω => (⟨H ω j, (H ω j).continuous⟩ : C(_, _))))
    (j : ℕ) : Measurable (fun s =>
      (⟨(nullExtension x H).coordinate s j,
        ((nullExtension x H).coordinate s j).continuous⟩ : C(_, _))) := by
  apply measurable_fun_sum
  · exact hx j
  · simpa only [Function.comp_def, nullExtension_coordinate_right] using hH j

theorem variational_arbitrary_chart {Ω : Type} [MeasurableSpace Ω]
    (hv : VariationalMeasurability_repaired) (x : SpatialData Ω)
    (hx : IsSpatialExtraction x)
    (hf : ∀ j, Measurable (fun ω =>
      (⟨x.coordinate ω j, (x.coordinate ω j).continuous⟩ : C(_, _))))
    (H : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere)
    (hH : ∀ j, Measurable (fun ω => (⟨H ω j, (H ω j).continuous⟩ : C(_, _))))
    (j q k : ℕ) : Measurable (fun ω =>
      (placedLength (fun i => ⟨(H ω i).symm, (H ω i).symm.continuous⟩)
        (fun _ => 1)).value j q k) := by
  let y := nullExtension x H
  have hm := ((measurable_pi_apply (Nat.pair q k)).comp
    (hv (Ω ⊕ Ω) y (nullExtension_isExtraction x hx H)
      (nullExtension_forward_measurable x hf H hH) j).1).comp
        (measurable_inr : Measurable (@Sum.inr Ω Ω))
  convert hm using 1
  funext ω
  simp only [Function.comp_def, Nat.unpair_pair]
  have he : (placedLength (fun i => ⟨(H ω i).symm, (H ω i).symm.continuous⟩)
      (fun _ => 1)) = variationalArray y (.inr ω) := by
    unfold placedLength variationalArray
    congr 1
    · funext i
      simp
    · funext i a b
      simp only [placedCurve, y, nullExtension_coordinate_right]
  rw [he]

end CriticalFK.P589
