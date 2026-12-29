import CriticalFK.P191Couple

/-! P495: adjoining a countable family of conditional samples to a whole-sequence coupling. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P495

variable {A E F : Type} [MeasurableSpace A] [StandardBorelSpace A]
  [MeasurableSpace E] [MeasurableSpace F]

/-- Lift every coordinate through its specified joint law, while retaining the entire old sample.
The auxiliary uniforms are independent given that sample. -/
theorem lift_sequence {Q : Measure ((ℕ → E) × F)} [IsProbabilityMeasure Q]
    {J : ℕ → Measure (A × E)} (hJ : ∀ j, IsProbabilityMeasure (J j))
    (hlaw : ∀ j, (J j).map Prod.snd = Q.map (fun x => x.1 j)) :
    ∃ R : Measure ((ℕ → A) × ((ℕ → E) × F)), IsProbabilityMeasure R ∧
      R.map Prod.snd = Q ∧
      ∀ j, R.map (fun x => (x.1 j, x.2.1 j)) = J j := by
  have jprob (j : ℕ) : IsProbabilityMeasure (J j) := hJ j
  choose f hf hfJ using fun j => P191.noise (Q := J j)
  let U : Measure (ℕ → I) := Measure.infinitePi fun _ => volume
  let B := Q.prod U
  let Φ : (((ℕ → E) × F) × (ℕ → I)) → ((ℕ → A) × ((ℕ → E) × F)) :=
    fun z => (fun j => f j (z.1.1 j) (z.2 j), z.1)
  have hΦ : Measurable Φ := by
    change Measurable (fun z : (((ℕ → E) × F) × (ℕ → I)) =>
      (fun j => f j (z.1.1 j) (z.2 j), z.1))
    refine (Measurable.of_eval fun j => ?_).prodMk measurable_fst
    change Measurable (fun z : (((ℕ → E) × F) × (ℕ → I)) => f j (z.1.1 j) (z.2 j))
    have hz : Measurable (fun z : (((ℕ → E) × F) × (ℕ → I)) =>
        (z.1.1 j, z.2 j)) := by fun_prop
    exact (hf j).comp hz
  have hB : IsProbabilityMeasure B := inferInstance
  refine ⟨B.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hB, ?_, ?_⟩
  · rw [Measure.map_map measurable_snd hΦ]
    change (Q.prod U).map Prod.fst = Q
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · intro j
    let g : ((ℕ → E) × F) → E := fun x => x.1 j
    let e : (ℕ → I) → I := fun u => u j
    have hg : Measurable g := (measurable_pi_apply j).comp measurable_fst
    have he : Measurable e := measurable_pi_apply j
    have hread : Measurable (fun z : E × I => (f j z.1 z.2, z.1)) :=
      (hf j).prodMk measurable_fst
    have hj : Measurable (fun x : (ℕ → A) × ((ℕ → E) × F) => (x.1 j, x.2.1 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.fst)
    have hbase : B.map (Prod.map g e) = ((J j).map Prod.snd).prod volume := by
      rw [← Measure.map_prod_map Q U hg he, hlaw j]
      congr 1
      exact Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) j
    rw [Measure.map_map hj hΦ, ← hfJ j, ← hbase, Measure.map_map hread (hg.prodMap he)]
    rfl

/-- Arbitrary almost sure predicates, both on the old sample and on each new coordinate,
hold simultaneously on the lifted space. -/
theorem lift_sequence_ae {Q : Measure ((ℕ → E) × F)} [IsProbabilityMeasure Q]
    {J : ℕ → Measure (A × E)} (hJ : ∀ j, IsProbabilityMeasure (J j))
    (hlaw : ∀ j, (J j).map Prod.snd = Q.map (fun x => x.1 j))
    {P : ((ℕ → E) × F) → Prop} (hP : ∀ᵐ x ∂Q, P x)
    {T : ℕ → A → E → Prop} (hT : ∀ j, ∀ᵐ x ∂J j, T j x.1 x.2) :
    ∃ R : Measure ((ℕ → A) × ((ℕ → E) × F)), IsProbabilityMeasure R ∧
      R.map Prod.snd = Q ∧
      (∀ j, R.map (fun x => (x.1 j, x.2.1 j)) = J j) ∧
      ∀ᵐ x ∂R, P x.2 ∧ ∀ j, T j (x.1 j) (x.2.1 j) := by
  obtain ⟨R, hR, h₁, h₂⟩ := lift_sequence hJ hlaw
  refine ⟨R, hR, h₁, h₂, ?_⟩
  have hP' : ∀ᵐ x ∂R, P x.2 := ae_of_ae_map measurable_snd.aemeasurable (h₁ ▸ hP)
  refine hP'.and (ae_all_iff.2 fun j => ?_)
  have hj : Measurable (fun x : (ℕ → A) × ((ℕ → E) × F) => (x.1 j, x.2.1 j)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.fst)
  exact ae_of_ae_map hj.aemeasurable (p := fun x => T j x.1 x.2) ((h₂ j) ▸ hT j)

#print axioms lift_sequence
#print axioms lift_sequence_ae
end CriticalFK.P495
