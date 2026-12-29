import CriticalFK.P1854Big

/-! P1854: the law of the numbers of the callers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
variable {Λ : Measure Scene}

theorem past_numbers (x : Rest) (z z' : Adr ⊕ ℕ → Mark) (A : Adr) (h : ∀ B, adrLen B < adrLen A → z (.inl B) = z' (.inl B)) :
    numberOf x z A = numberOf x z' A ∧ turnOf x z A = turnOf x z' A := by
  have e : giftAt x.1.1.1 (glue x.2 z) A = giftAt x.1.1.1 (glue x.2 z') A := 
    gift_past (x.1.1.1.germ A.1) (τ := glue x.2 z A.1) (τ' := glue x.2 z' A.1) rfl A.2 fun b hb => h (A.1,b) hb
  exact ⟨number_past e, touch_past e _ _⟩

/-- **The law of the numbers.** -/
theorem outB_law [IsProbabilityMeasure Λ] (hn : ∀ A, AEMeasurable (fun p : Scene × Tapes => number p.1 p.2 A) (Λ.prod tapesLaw))
    (ht : ∀ A, AEMeasurable (fun q : ((Scene × Tapes) × ℝ) × Tapes => touchLabel q.1.1.1 q.1.1.2 (q.1.1.1.turn q.1.2) q.2 A)
      (((Λ.prod tapesLaw).prod unif).prod tapesLaw))
    (h1 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ A B n, number p.1 p.2 A = some n → number p.1 p.2 B = some n → A = B) :
    AEMeasurable outB (bigLaw Λ) ∧
    (bigLaw Λ).map (fun p : Big => ((sorted p).1.1,outB p)) = ((Λ.prod unif).prod tapesLaw).prod numbersLaw := by
  have hs := sorted_law Λ
  have hu := unsorted_law Λ
  have q3 : Measure.QuasiMeasurePreserving (fun w : Rest × (Adr ⊕ ℕ → Mark) => (unsorted w).1) ((restLaw Λ).prod (Relabel.marks markLaw))
      (((Λ.prod tapesLaw).prod unif).prod tapesLaw) :=
    Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := unsorted) Measure.quasiMeasurePreserving_fst hu.quasiMeasurePreserving
  have q2 : Measure.QuasiMeasurePreserving (fun w : Rest × (Adr ⊕ ℕ → Mark) => (unsorted w).1.1) ((restLaw Λ).prod (Relabel.marks markLaw))
      ((Λ.prod tapesLaw).prod unif) :=
    Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := fun w => (unsorted w).1) Measure.quasiMeasurePreserving_fst q3
  have q1 : Measure.QuasiMeasurePreserving (fun w : Rest × (Adr ⊕ ℕ → Mark) => (unsorted w).1.1.1) ((restLaw Λ).prod (Relabel.marks markLaw)) (Λ.prod tapesLaw) :=
    Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := fun w => (unsorted w).1.1) Measure.quasiMeasurePreserving_fst q2
  have c1 : ∀ A n, NullMeasurableSet {w : Rest × (Adr ⊕ ℕ → Mark) | numberOf w.1 w.2 A = some n} ((restLaw Λ).prod (Relabel.marks markLaw)) := fun A n => by
    have h2 : AEMeasurable (fun w : Rest × (Adr ⊕ ℕ → Mark) => number (unsorted w).1.1.1.1 (unsorted w).1.1.1.2 A) ((restLaw Λ).prod (Relabel.marks markLaw)) :=
      (hn A).comp_quasiMeasurePreserving q1
    exact h2.nullMeasurableSet_preimage (measurableSet_singleton (some n))
  have c2 : ∀ A, AEMeasurable (fun w : Rest × (Adr ⊕ ℕ → Mark) => turnOf w.1 w.2 A) ((restLaw Λ).prod (Relabel.marks markLaw)) := fun A => by
    have h2 : AEMeasurable (fun w : Rest × (Adr ⊕ ℕ → Mark) => touchLabel (unsorted w).1.1.1.1 (unsorted w).1.1.1.2
        ((unsorted w).1.1.1.1.turn (unsorted w).1.1.2) (unsorted w).1.2 A) ((restLaw Λ).prod (Relabel.marks markLaw)) := (ht A).comp_quasiMeasurePreserving q3
    exact h2
  have c3 : ∀ᵐ w ∂(restLaw Λ).prod (Relabel.marks markLaw), Relabel.Single (numberOf w.1 w.2) := by
    have h2 : ∀ᵐ w ∂(restLaw Λ).prod (Relabel.marks markLaw), ∀ A B n, number (unsorted w).1.1.1.1 (unsorted w).1.1.1.2 A = some n →
      number (unsorted w).1.1.1.1 (unsorted w).1.1.1.2 B = some n → A = B := q1.ae h1
    exact h2
  have : IsProbabilityMeasure (restLaw Λ) := by unfold restLaw; infer_instance
  obtain ⟨k1, k2⟩ := Relabel.relabel (κ := restLaw Λ) twist_meas twist_law c1 c2 c3 past_numbers
  have hm : AEMeasurable (fun w : Rest × (Adr ⊕ ℕ → Mark) => (w.1,Relabel.out twist (numberOf w.1) (turnOf w.1) univ w.2)) ((restLaw Λ).prod (Relabel.marks markLaw)) :=
    measurable_fst.aemeasurable.prodMk k1
  have k0 : AEMeasurable outB (bigLaw Λ) := AEMeasurable.comp_quasiMeasurePreserving k1 hs.quasiMeasurePreserving
  refine ⟨k0, ?_⟩
  have e1 : (bigLaw Λ).map (fun p : Big => ((sorted p).1,outB p)) = (restLaw Λ).prod numbersLaw := by
    rw [← hs.map_eq] at k2 hm
    have h2 := AEMeasurable.map_map_of_aemeasurable hm hs.aemeasurable
    exact h2.symm.trans k2
  have m2 : Measurable fun w : Rest × Numbers => (w.1.1,w.2) := measurable_fst.fst.prodMk measurable_snd
  have e2 := congrArg (Measure.map fun w : Rest × Numbers => (w.1.1,w.2)) e1
  have m1 : AEMeasurable (fun p : Big => ((sorted p).1,outB p)) (bigLaw Λ) := hs.measurable.fst.aemeasurable.prodMk (k0)
  rw [AEMeasurable.map_map_of_aemeasurable m2.aemeasurable m1] at e2
  refine e2.trans ?_
  have := Measure.map_prod_map (restLaw Λ) numbersLaw (measurable_fst (α := (Scene × ℝ) × Tapes) (β := Bool → Spares)) measurable_id
  rw [Measure.map_id] at this
  refine this.symm.trans ?_
  congr 1
  unfold restLaw
  exact Measure.fst_prod

/-- **The turned scene with the second tapes and the turn, and the numbers**: independent. -/
theorem outB_turned [IsProbabilityMeasure Λ] (hT : (Λ.prod unif).map (fun p => (p.1.turn p.2,p.2)) = Λ.prod unif) (mT : Measurable fun p : Scene × ℝ => (p.1.turn p.2,p.2))
    (h0 : AEMeasurable outB (bigLaw Λ)) (h : (bigLaw Λ).map (fun p : Big => ((sorted p).1.1,outB p)) = ((Λ.prod unif).prod tapesLaw).prod numbersLaw) :
    (bigLaw Λ).map (fun p : Big => (((p.1.1.1.1.turn p.1.1.2,p.1.2),p.1.1.2),outB p)) = ((Λ.prod tapesLaw).prod unif).prod numbersLaw := by
  have h1 : MeasurePreserving (fun p : Scene × ℝ => (p.1.turn p.2,p.2)) (Λ.prod unif) (Λ.prod unif) := ⟨mT, hT⟩
  have h2 := ((swap_right Λ unif tapesLaw).comp (h1.prod (MeasurePreserving.id tapesLaw))).prod (MeasurePreserving.id numbersLaw)
  have h3 : AEMeasurable (fun p : Big => ((sorted p).1.1,outB p)) (bigLaw Λ) := (sorted_law Λ).measurable.fst.fst.aemeasurable.prodMk h0
  rw [← h2.map_eq, ← h, AEMeasurable.map_map_of_aemeasurable h2.measurable.aemeasurable h3]
  rfl

end CriticalFK.P1854
