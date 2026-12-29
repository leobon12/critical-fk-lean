import CriticalFK.P1622Rel
import CriticalFK.P192Push
import CriticalFK.P701Kernel
import CriticalFK.P701Zoom
import CriticalFK.P701Weyl

/-! P1622: the assembly, first part: tools, and the passage from couplings of inputs to couplings of samples (`sample_family`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621 P598

instance fields_standard : StandardBorelSpace Fields := by
  have h1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have h2 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  infer_instance
instance fields_nonempty : Nonempty Fields := ⟨(Classical.arbitrary _,Classical.arbitrary _)⟩
instance walls_standard : StandardBorelSpace S10.WallSample := by
  have h1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have h2 : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have h4 : StandardBorelSpace S10.WallSystem := by unfold S10.WallSystem; infer_instance
  infer_instance

/-- Fields of an input in the chart `marks`. -/
abbrev readFields : FieldInput → Fields := inputFields .marks
theorem readFields_measurable : Measurable readFields := P589.inputFields_measurable P589.gaugeTarget_measurable _

theorem Couples.fst_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {Γ : Measure (X × Y)}
    (h : Couples μ ν Γ) {A : X → Prop} (hA : ∀ᵐ x ∂μ, A x) : ∀ᵐ r ∂Γ, A r.1 := ae_of_ae_map measurable_fst.aemeasurable (h.left.ae_le hA)
theorem Couples.snd_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {Γ : Measure (X × Y)}
    (h : Couples μ ν Γ) {A : Y → Prop} (hA : ∀ᵐ x ∂ν, A x) : ∀ᵐ r ∂Γ, A r.2 := ae_of_ae_map measurable_snd.aemeasurable (h.right.ae_le hA)
theorem Couples.restrict {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {Γ : Measure (X × Y)}
    (h : Couples μ ν Γ) (A : Set (X × Y)) : Couples μ ν (Γ.restrict A) := by
  have := h.finite
  exact ⟨inferInstance,(Measure.restrict_le_self.absolutelyContinuous.map measurable_fst).trans h.left,
    (Measure.restrict_le_self.absolutelyContinuous.map measurable_snd).trans h.right⟩
theorem Couples.map {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y}
    {Γ : Measure (X × Y)} (h : Couples μ ν Γ) {T : X → X'} {S : Y → Y'} (hT : Measurable T) (hS : Measurable S) :
    Couples (μ.map T) (ν.map S) (Γ.map (Prod.map T S)) := by
  have := h.finite
  refine ⟨inferInstance,?_,?_⟩
  · have := h.left.map hT
    rw [Measure.map_map hT measurable_fst] at this
    rwa [Measure.map_map measurable_fst (hT.prodMap hS)]
  · have := h.right.map hS
    rw [Measure.map_map hS measurable_snd] at this
    rwa [Measure.map_map measurable_snd (hT.prodMap hS)]

/-- Sets which come from different pieces, on one scale n. -/
def upTo {X : Type} (B : ℕ → Set X) (n : ℕ) : Set X := ⋃ i ≤ n, B i
theorem upTo_mono {X : Type} (B : ℕ → Set X) {n n' : ℕ} (h : n ≤ n') : upTo B n ⊆ upTo B n' :=
  iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (hi.trans h) subset_rfl
theorem upTo_measurable {X : Type} [MeasurableSpace X] {B : ℕ → Set X} (h : ∀ n, MeasurableSet (B n)) (n : ℕ) : MeasurableSet (upTo B n) :=
  .iUnion fun i => .iUnion fun _ => h i

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

/-- A Borel version of the input as a function of the sample. -/
def inputAt (hi : FieldInputMeasurable) (hx : IsSurface κ x) : Ω × S10.WallSample → FieldInput := (hi _ _ x hx .marks (by decide)).2.2.1.mk
theorem inputAt_measurable (hi : FieldInputMeasurable) (hx : IsSurface κ x) : Measurable (inputAt hi hx) := (hi _ _ x hx .marks (by decide)).2.2.1.measurable_mk
theorem inputAt_ae (hi : FieldInputMeasurable) (hx : IsSurface κ x) : ∀ᵐ s ∂surfaceLaw .marks x, inputAt hi hx s = fieldInput x s :=
  (hi _ _ x hx .marks (by decide)).2.2.1.ae_eq_mk.symm
theorem inputAt_law (hi : FieldInputMeasurable) (hx : IsSurface κ x) : (surfaceLaw .marks x).map (inputAt hi hx) = fieldInputLaw .marks x :=
  Measure.map_congr (inputAt_ae hi hx)

theorem sample_family (hi : FieldInputMeasurable) (hx : IsSurface κ x) (hy : IsSurface κ' y) {P : Measure (Fields × Fields)} [IsProbabilityMeasure P]
    {R : FieldInput → FieldInput → Prop} {Δ : ℕ → Measure (FieldInput × FieldInput)}
    (hΔ : ∀ n, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ n) ∧ (Δ n).map (Prod.map readFields readFields) ≪ P ∧ ∀ᵐ v ∂Δ n, R v.1 v.2)
    (hc : Covers P (fieldInputLaw .marks x) readFields readFields Δ) :
    ∃ Γ : ℕ → Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample)), (∀ n, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (Γ n) ∧
      (Γ n).map (Prod.map (readFields ∘ inputAt hi hx) (readFields ∘ inputAt hi hy)) ≪ P ∧ ∀ᵐ r ∂Γ n, R (fieldInput x r.1) (fieldInput y r.2)) ∧
      Covers P (surfaceLaw .marks x) (readFields ∘ inputAt hi hx) (readFields ∘ inputAt hi hy) Γ := by
  have i3 := (hi _ _ x hx .marks (by decide)).1
  have i4 := (hi _ _ y hy .marks (by decide)).1
  have n1 : Nonempty (Ω × S10.WallSample) := (inferInstance : NeZero (surfaceLaw .marks x)).out |> fun h => by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h (Measure.eq_zero_of_isEmpty _)
  have n2 : Nonempty (Ω' × S10.WallSample) := (inferInstance : NeZero (surfaceLaw .marks y)).out |> fun h => by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h (Measure.eq_zero_of_isEmpty _)
  have m1 := inputAt_measurable hi hx
  have m2 := inputAt_measurable hi hy
  have i5 := fun n => (hΔ n).1.finite
  have l1 : ∀ n, (Δ n).map Prod.fst ≪ (surfaceLaw .marks x).map (inputAt hi hx) := fun n => by rw [inputAt_law]; exact (hΔ n).1.left
  have l2 : ∀ n, (Δ n).map Prod.snd ≪ (surfaceLaw .marks y).map (inputAt hi hy) := fun n => by rw [inputAt_law]; exact (hΔ n).1.right
  refine ⟨fun n => lift (surfaceLaw .marks x) (surfaceLaw .marks y) (inputAt hi hx) (inputAt hi hy) (Δ n),fun n => ?_,?_⟩
  · have hC : Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (lift (surfaceLaw .marks x) (surfaceLaw .marks y) (inputAt hi hx) (inputAt hi hy) (Δ n)) :=
      ⟨inferInstance,lift_fst m1 (l1 n),lift_snd m2 (l2 n)⟩
    have e := lift_map m1 m2 (l1 n) (l2 n)
    refine ⟨hC,?_,?_⟩
    · have h := (hΔ n).2.1
      rw [← e, Measure.map_map (readFields_measurable.prodMap readFields_measurable) (m1.prodMap m2)] at h
      exact h
    · have h := (hΔ n).2.2
      rw [← e] at h
      filter_upwards [ae_of_ae_map (m1.prodMap m2).aemeasurable h,hC.fst_ae (inputAt_ae hi hx),hC.snd_ae (inputAt_ae hi hy)] with r a b c
      rw [← b, ← c]; exact a
  · rw [← inputAt_law hi hx] at hc
    exact covers_lift m1 m2 readFields_measurable readFields_measurable l2 hc

end Pair
end CriticalFK.P1622
