import CriticalFK.P1829Tree
import CriticalFK.P1829Law
import CriticalFK.P704Plan
import CriticalFK.P266Measure

/-! P1829: `P704.Gap4`. Given the bare map and the central flag, signs, sources and target lists are free. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1829
open I01 P704

section one
variable {k : ℕ} (t : ST1.Flag (ST4.size k))

theorem rule (y : ST1.Sample (ST4.size k)) : Rule fun a u => firstKey ⟨k,(y,u),t⟩ a where
  borel a o := firstKey_measurable y t a o
  inj := firstKey_inj
  keep h hb s := firstKey_agree (put_agree _ _ s) t h hb

/-- The pool of the plan is the pool of the rule. -/
theorem poolOf_eq (y : ST1.Sample (ST4.size k)) (u : Seeds) (e : Pool) :
    poolOf ⟨k,((y,u),t)⟩ e = read (fun a u => firstKey ⟨k,(y,u),t⟩ a) (u,e) := by
  funext a
  unfold poolOf read
  dsimp only
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    rw [firstKey_some.2 ⟨_, h1, ⟨h2, h3⟩, rfl⟩]
    dsimp only
    rw [fresh_pool h1 h2]
    rfl
  · cases hk : firstKey ⟨k,(y,u),t⟩ a with
    | none => rfl
    | some K =>
      obtain ⟨c, h1, ⟨h2, h3⟩, -⟩ := firstKey_some.1 hk
      exact absurd ⟨c, h1, h2, h3⟩ h

/-- Joint measurability: the marks are not read, and there are finitely many maps. -/
theorem pool_measurable : Measurable fun q : ST1.Sample (ST4.size k) × (Seeds × Pool) =>
    (signs q.2.1, poolOf ⟨k,((q.1,q.2.1),t)⟩ q.2.2) := by
  let g : ST1.F (ST4.size k) → Seeds × Pool → (ℕ → Bool) × Pool := fun M p =>
    (signs p.1, (read (fun a u => firstKey ⟨k,((⟨M,ST1.cornerMarks _⟩,u),t)⟩ a) p : Pool))
  have e : (fun q : ST1.Sample (ST4.size k) × (Seeds × Pool) => (signs q.2.1, poolOf ⟨k,((q.1,q.2.1),t)⟩ q.2.2)) =
      fun q => g q.1.1 q.2 := by
    funext ⟨⟨M, m⟩, u, e⟩
    refine Prod.ext rfl ?_
    change poolOf ⟨k,((⟨M,m⟩,u),t)⟩ e = _
    rw [poolOf_eq]
    funext a
    simp only [g, read]
    rw [firstKey_marks m (ST1.cornerMarks _) u t a]
  rw [e]
  have h : Measurable fun q : ST1.F (ST4.size k) × (Seeds × Pool) => g q.1 q.2 :=
    measurable_from_prod_countable_right fun M => (free_law (rule t ⟨M,ST1.cornerMarks _⟩)).measurable
  exact h.comp (((P659.sample_class_measurable _).comp measurable_fst).prodMk measurable_snd)

end one

theorem Gap4_of : CriticalFK.P704.Gap4 := by
  intro k t
  have hp : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
  have hf : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => S08.fairSide) := by
    rw [← signs_law]; exact (Measure.isProbabilityMeasure_map_iff signs_measurable.aemeasurable).2 inferInstance
  have h1 := (MeasurePreserving.id (ST1.sampleMeasure (ST4.size k))).skew_product (μc := seedsLaw.prod poolLaw)
    (μd := (Measure.infinitePi fun _ : ℕ => S08.fairSide).prod poolLaw)
    (g := fun y p => (signs p.1, poolOf ⟨k,((y,p.1),t)⟩ p.2)) (pool_measurable t) (ae_of_all _ fun y => by
      have h := (free_law (rule t y)).map_eq
      rw [← h]
      congr 1
      funext p
      exact Prod.ext rfl (poolOf_eq t y p.1 p.2))
  have h2 := ((measurePreserving_prodAssoc (ST1.sampleMeasure (ST4.size k)) (Measure.infinitePi fun _ : ℕ => S08.fairSide) poolLaw).symm
    MeasurableEquiv.prodAssoc).comp (h1.comp (measurePreserving_prodAssoc (ST1.sampleMeasure (ST4.size k)) seedsLaw poolLaw))
  exact h2.map_eq

end CriticalFK.P1829

#print axioms CriticalFK.P1829.Gap4_of
