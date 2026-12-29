import CriticalFK.P1227Tell

/-! P1227: the noise with extra numbers for the kept entries has the right law. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} (w : Option (ℝ × ℝ))

theorem left_comm {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (a : Measure A) (b : Measure B) (c : Measure C)
    [SFinite a] [SFinite b] [SFinite c] : MeasurePreserving (fun p : A × (B × C) => (p.2.1, (p.1, p.2.2))) (a.prod (b.prod c)) (b.prod (a.prod c)) :=
  ((measurePreserving_prodAssoc b a c).comp (Measure.measurePreserving_swap.prod (MeasurePreserving.id c))).comp (assoc' a b c)

/-- The numbers for the kept entries. -/
abbrev extraLaw : Measure (ℕ ⊕ (ℕ × ℕ) → ℝ) := many (ℕ ⊕ (ℕ × ℕ)) I01.seedLaw

theorem fib_sort (hT : IsDiskTree T) : MeasurePreserving (fun φ : Fib Ω => (φ.1.2.2.1, (φ.1.1, (((φ.1.2.1, φ.2), φ.1.2.2.2) : Rest))))
    (fibLaw T) (extraLaw.prod ((many ℕ T.law).prod restLaw)) := by
  have := hT.1
  have f1 : MeasurePreserving (fun p : (ℕ → Ω) × ((ℕ → P660.Marks) × ((ℕ ⊕ (ℕ × ℕ) → ℝ) × (ℕ → ℕ → ℝ))) => (p.2.2.1, (p.1, (p.2.1, p.2.2.2))))
      ((many ℕ T.law).prod ((many ℕ P660.marksLaw).prod (extraLaw.prod (many ℕ listLaw))))
      (extraLaw.prod ((many ℕ T.law).prod ((many ℕ P660.marksLaw).prod (many ℕ listLaw)))) :=
    (left_comm (many ℕ T.law) extraLaw ((many ℕ P660.marksLaw).prod (many ℕ listLaw))).comp
      ((MeasurePreserving.id (many ℕ T.law)).prod (left_comm (many ℕ P660.marksLaw) extraLaw (many ℕ listLaw)))
  have f3 : MeasurePreserving (fun p : ((ℕ → Ω) × ((ℕ → P660.Marks) × (ℕ → ℕ → ℝ))) × (ℕ → List ℕ → unitInterval) =>
      (p.1.1, (((p.1.2.1, p.2), p.1.2.2) : Rest))) (((many ℕ T.law).prod ((many ℕ P660.marksLaw).prod (many ℕ listLaw))).prod (many ℕ noiseLaw))
      ((many ℕ T.law).prod restLaw) :=
    ((MeasurePreserving.id (many ℕ T.law)).prod (right_comm (many ℕ P660.marksLaw) (many ℕ listLaw) (many ℕ noiseLaw))).comp
      (measurePreserving_prodAssoc (many ℕ T.law) ((many ℕ P660.marksLaw).prod (many ℕ listLaw)) (many ℕ noiseLaw))
  have f2 := (measurePreserving_prodAssoc extraLaw ((many ℕ T.law).prod ((many ℕ P660.marksLaw).prod (many ℕ listLaw))) (many ℕ noiseLaw)).comp
    (f1.prod (MeasurePreserving.id (many ℕ noiseLaw)))
  exact ((MeasurePreserving.id extraLaw).prod f3).comp f2

/-- The list of the root, with the kept entries drawn again. -/
theorem root_swap {μ : Measure S07.CornerPath} [IsProbabilityMeasure μ] (hμ : ∀ᵐ v ∂μ, Wins (kid w v)) :
    MeasurePreserving (fun p : (S07.CornerPath × (ℝ × (ℕ → ℝ))) × (ℕ ⊕ (ℕ × ℕ) → ℝ) =>
      (p.1.1, (p.1.2.1, swapList (kid w p.1.1) p.1.2.2 fun n => p.2 (.inl n))))
      ((μ.prod (I01.seedLaw.prod listLaw)).prod extraLaw) (μ.prod (I01.seedLaw.prod listLaw)) := by
  have mk : Measurable (kid w) := Measurable.of_eval (measurable_kid w)
  let g : S07.CornerPath → (ℝ × (ℕ → ℝ)) × (ℕ ⊕ (ℕ × ℕ) → ℝ) → ℝ × (ℕ → ℝ) := fun v p => (p.1.1, swapList (kid w v) p.1.2 fun n => p.2 (.inl n))
  have mg : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun q : S07.CornerPath × ((ℝ × (ℕ → ℝ)) × (ℕ ⊕ (ℕ × ℕ) → ℝ)) => (kid w q.1, (q.2.1.2, fun n => q.2.2 (.inl n))) :=
      (mk.comp measurable_fst).prodMk (by fun_prop)
    exact Measurable.prodMk (by fun_prop) (measurable_swapList.comp h1)
  have hg : ∀ᵐ v ∂μ, ((I01.seedLaw.prod listLaw).prod extraLaw).map (g v) = I01.seedLaw.prod listLaw := by
    filter_upwards [hμ] with v hv
    have h1 : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ ⊕ (ℕ × ℕ) → ℝ) => swapList (kid w v) p.1 fun n => p.2 (.inl n)) (listLaw.prod extraLaw) listLaw :=
      (swapList_law hv).comp ((MeasurePreserving.id listLaw).prod (many_inj I01.seedLaw (Sum.inl_injective (α := ℕ) (β := ℕ × ℕ))))
    have h2 : MeasurePreserving (g v) ((I01.seedLaw.prod listLaw).prod extraLaw) (I01.seedLaw.prod listLaw) :=
      ((MeasurePreserving.id I01.seedLaw).prod h1).comp (measurePreserving_prodAssoc I01.seedLaw listLaw extraLaw)
    exact h2.map_eq
  have h3 := (MeasurePreserving.id μ).skew_product mg hg
  exact h3.comp (measurePreserving_prodAssoc μ (I01.seedLaw.prod listLaw) extraLaw)

theorem spread_law (hT : IsDiskTree T) {μ : Measure S07.CornerPath} [IsProbabilityMeasure μ] (hμ : ∀ᵐ v ∂μ, Wins (kid w v)) :
    MeasurePreserving (spread w) ((μ.prod (I01.seedLaw.prod listLaw)).prod (fibLaw T))
      (((μ.prod (many ℕ T.law)).prod (I01.seedLaw.prod listLaw)).prod restLaw) := by
  have := hT.1
  have : SFinite restLaw := by unfold restLaw; infer_instance
  have : SFinite (fibLaw T) := by unfold fibLaw; infer_instance
  have k0 := (MeasurePreserving.id (μ.prod (I01.seedLaw.prod listLaw))).prod (fib_sort hT)
  have k1 := (assoc' (μ.prod (I01.seedLaw.prod listLaw)) extraLaw ((many ℕ T.law).prod restLaw)).comp k0
  have k2 := ((root_swap w hμ).prod (MeasurePreserving.id ((many ℕ T.law).prod restLaw))).comp k1
  have k3 := (swap4 μ (I01.seedLaw.prod listLaw) (many ℕ T.law) restLaw).comp k2
  exact (assoc' (μ.prod (many ℕ T.law)) (I01.seedLaw.prod listLaw) restLaw).comp k3

end CriticalFK.P1227
