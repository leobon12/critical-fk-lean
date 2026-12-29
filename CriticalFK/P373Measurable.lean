import CriticalFK.P373Event

/-! P373: the shortcut event is null-measurable. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

variable {O : Window} {Ω : Type} {W : ℕ → Type}

/-- Shortcuts in one direction, with the internal distance replaced by its Borel version. -/
def shortcuts (E : PassageData Ω O W) (D : Ω → P02.Distance O) (M U : Set O) (d δ : ℝ)
    (c₁ : ℝ≥0) (q : ℕ → O) (e : Fin 4) : Set (Ω × Par O) :=
  {p | (p.2.1 ∈ Subtype.val '' M ∧ ∀ z ∈ (HalfRectangle.mk p.2.1 d e).carrier,
      Metric.closedBall z δ ⊆ Subtype.val '' U) ∧
    (p.2.2.1.1 ∈ (HalfRectangle.mk p.2.1 d e).face false ∧
      p.2.2.2.1.1 ∈ (HalfRectangle.mk p.2.1 d e).face true) ∧
    (∀ m, ∀ᶠ j in atTop, ∃ w : W j, EndWalk E p.1 j (wide O e d p.2.1 m) p.2.2.1 p.2.2.2.1
      p.2.2.2.2 (loss m) (loss m) w) ∧
    (p.2.2.2.2 : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * chains U q (D p.1) p.2.2.1 p.2.2.2.1}

theorem measurableSet_faces (d : ℝ) (e : Fin 4) (b : Bool) :
    MeasurableSet {p : ℂ × ℂ | p.2 ∈ (HalfRectangle.mk p.1 d e).face b} := by
  have ha : Continuous fun p : ℂ × ℂ => al e (p.2 - p.1) := (continuous_al e).comp (by fun_prop)
  have hb : Continuous fun p : ℂ × ℂ => |ac e (p.2 - p.1)| :=
    ((continuous_ac e).comp (by fun_prop)).abs
  change MeasurableSet {p : ℂ × ℂ | (0 ≤ al e (p.2 - p.1) ∧ al e (p.2 - p.1) ≤ d ∧
    |ac e (p.2 - p.1)| ≤ d) ∧ al e (p.2 - p.1) = if b then d else 0}
  exact (((isClosed_le continuous_const ha).inter ((isClosed_le ha continuous_const).inter
    (isClosed_le hb continuous_const))).inter (isClosed_eq ha continuous_const)).measurableSet

theorem measurableSet_shortcuts [MeasurableSpace Ω] {E : PassageData Ω O W}
    {D : Ω → P02.Distance O} {M U : Set O} (d δ : ℝ) (c₁ : ℝ≥0) (q : ℕ → O) (e : Fin 4)
    (hE : MeasurableReader E) (hD : Measurable D) (hM : IsCompact M) (hU : IsOpen U)
    (hC : IsCompact (HalfRectangle.mk 0 d e).carrier) :
    MeasurableSet (shortcuts E D M U d δ c₁ q e) := by
  have hz : Measurable fun p : Ω × Par O => p.2.1 := by fun_prop
  have hx : Measurable fun p : Ω × Par O => p.2.2.1 := by fun_prop
  have hy : Measurable fun p : Ω × Par O => p.2.2.2.1 := by fun_prop
  have ht : Measurable fun p : Ω × Par O => p.2.2.2.2 := by fun_prop
  refine .inter (.inter ?_ ?_) (.inter (.inter ?_ ?_) (.inter ?_ ?_))
  · exact hz (hM.image continuous_subtype_val).isClosed.measurableSet
  · exact hz (isOpen_room _ (O.2.isOpenMap_subtype_val U hU) d δ e hC).measurableSet
  · exact (hz.prodMk (measurable_subtype_coe.comp hx)) (measurableSet_faces d e false)
  · exact (hz.prodMk (measurable_subtype_coe.comp hy)) (measurableSet_faces d e true)
  · change MeasurableSet {p : Ω × Par O | ∀ m, ∀ᶠ j in atTop, ∃ w : W j,
      EndWalk E p.1 j (wide O e d p.2.1 m) p.2.2.1 p.2.2.2.1 p.2.2.2.2 (loss m) (loss m) w}
    simp only [eventually_atTop, ofPred_forall, ofPred_exists]
    refine .iInter fun m => .iUnion fun J => .iInter fun j => .iInter fun _ => ?_
    have := hE.1 j
    exact .iUnion fun w => measurableSet_endWalk hE e d m j w
  · exact measurableSet_le ht.coe_nnreal_ennreal
      ((measurable_chains U q (hD.comp measurable_fst) hx hy).const_mul _)

/-- On samples with a local length metric the two descriptions agree. -/
theorem mem_event_iff {E : PassageData Ω O W} {D : Ω → P02.Distance O} {M U : Set O} {d δ : ℝ}
    {c₁ : ℝ≥0} {q : ℕ → O} (hq : DenseRange q) (hU : IsOpen U) (hd : 0 < d) (hδ : 0 < δ)
    {ω : Ω} (hω : P02.IsLocalLengthMetric (D ω)) :
    ω ∈ ShortcutEvent E D M U d δ c₁ ↔
      ω ∈ ⋃ e, Prod.fst '' shortcuts E D M U d δ c₁ q e := by
  have key : ∀ (z : ℂ) (e : Fin 4), (∀ p ∈ (HalfRectangle.mk z d e).carrier,
      Metric.closedBall p δ ⊆ Subtype.val '' U) →
      (HalfRectangle.mk z d e).carrier ⊆ range (Subtype.val : O → ℂ) := fun z e h p hp =>
    image_subset_range _ _ (h p hp (Metric.mem_closedBall_self hδ.le))
  have hr : range (Subtype.val : O → ℂ) = (O : Set ℂ) := Subtype.range_coe
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨z, d', e⟩, x, y, t, ⟨hw, -, -, ⟨c, hc, hcz⟩, hroom⟩, hx, hy, hcert, hle⟩
    obtain rfl : d' = d := hw
    have hO := key z e hroom
    refine ⟨e, (ω, z, x, y, t), ⟨⟨⟨c, hc, hcz⟩, hroom⟩, ⟨hx, hy⟩, ?_, ?_⟩, rfl⟩
    · exact (realized_iff hd.le (hr ▸ hO) ω x y t).1 ((certificate_iff E ω _ x y t).1 hcert).2.2.2
    · change (t : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * chains U q (D ω) x y
      rw [← internal_eq_chains hω hU hq]; exact hle
  · rintro ⟨e, ⟨ω', z, x, y, t⟩, ⟨⟨⟨c, hc, hcz⟩, hroom⟩, ⟨hx, hy⟩, hreal, hle⟩, rfl⟩
    have hO := key z e hroom
    refine ⟨⟨z, d, e⟩, x, y, t, ⟨rfl, hd, hδ, ⟨c, hc, hcz⟩, hroom⟩, hx, hy, ?_, ?_⟩
    · exact (certificate_iff E ω' _ x y t).2
        ⟨(Topology.IsInducing.subtypeVal.isCompact_preimage_iff hO).2 (isCompact_carrier _),
          (mem_face.1 hx).1, (mem_face.1 hy).1, (realized_iff hd.le (hr ▸ hO) ω' x y t).2 hreal⟩
    · change (t : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * chains U q (D ω') x y at hle
      rw [internal_eq_chains hω hU hq]; exact hle

/-- The shortcut event is null-measurable. No hypotheses. -/
theorem shortcut_event_measurable_of : S17.shortcut_event_measurable := by
  intro Ω _ _ O W μ E D M U d δ c₁ hμ hE hD hloc hM hU _ hd hδ
  rcases isEmpty_or_nonempty O with hO | hO
  · have : ShortcutEvent E D M U d δ c₁ = ∅ := by
      ext ω
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨_, x, _⟩
      exact hO.elim x
    rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  have : StandardBorelSpace O := O.2.measurableSet.standardBorel
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq O
  have h1 : NullMeasurableSet (⋃ e, Prod.fst '' shortcuts E D M U d δ c₁ q e) μ :=
    NullMeasurableSet.iUnion fun e => LQGMetric.UMeasurableSet.image_fst
      (measurableSet_shortcuts d δ c₁ q e hE hD hM hU (isCompact_carrier _)) μ inferInstance
  refine h1.congr ?_
  filter_upwards [hloc] with ω hω
  exact propext (mem_event_iff hq hU hd hδ hω).symm

end CriticalFK.P373
