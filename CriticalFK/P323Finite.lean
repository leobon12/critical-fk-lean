import CriticalFK.P323AtomCode

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P323

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Remove zero-mass points before enumerating a finite support. -/
theorem exists_goodCode (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : S14.FiniteSupport ν) : ∃ a : AtomCode Y, GoodCode ν a := by
  obtain ⟨s, hs, hmass⟩ := hν
  let t := hs.toFinset.filter (fun y => ν {y} ≠ 0)
  have ht : ν (t : Set Y) = 1 := by
    rw [← sum_measure_singleton]
    simpa only [t, Finset.sum_filter_ne_zero, sum_measure_singleton,
      hs.coe_toFinset] using hmass
  have ht0 : t.Nonempty := by
    by_contra h
    have : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [this] at ht
  let e := (Fintype.equivFin t).symm
  let f : ℕ → Y := fun j =>
    if h : j < Fintype.card t then (e ⟨j, h⟩ : Y) else Classical.arbitrary Y
  have hf (j : ℕ) (hj : j < Fintype.card t) :
      f j = (e ⟨j, hj⟩ : Y) := dite_eq_left hj
  have hr : carrier (Fintype.card t, f) = (t : Set Y) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      change f j ∈ (t : Set Y)
      rw [hf j hj]
      exact (e ⟨j, hj⟩).property
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).isLt, ?_⟩
      change f (e.symm ⟨y, hy⟩).val = y
      rw [hf _ (e.symm ⟨y, hy⟩).isLt]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  refine ⟨(Fintype.card t, f), ?_, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨ht0.choose, ht0.choose_spec⟩⟩
  · intro i hi j hj hij
    change f i = f j at hij
    rw [hf i hi, hf j hj] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))
  · intro j hj
    change 0 < ν {f j}
    rw [hf j hj]
    exact pos_iff_ne_zero.mpr (Finset.mem_filter.mp (e ⟨j, hj⟩).property).2
  · rw [hr, ht]

omit [Nonempty Y] in
/-- The finite carrier has exactly the mass given by the singleton weights. -/
theorem sum_singletons_code (ν : Measure Y) (a : AtomCode Y)
    (hinj : Set.InjOn a.2 (Set.Iio a.1)) :
    (∑ j ∈ Finset.range a.1, ν {a.2 j}) = ν (carrier a) := by
  have he : carrier a = (↑((Finset.range a.1).image a.2) : Set Y) := by
    ext y
    simp [carrier]
  rw [he, ← sum_measure_singleton, Finset.sum_image]
  exact fun i hi j hj h => hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

omit [Nonempty Y] in
/-- A law concentrated on the finite carrier is its weighted sum of Dirac masses. -/
theorem law_eq_code (ν : Measure Y) [IsProbabilityMeasure ν] (a : AtomCode Y)
    (hinj : Set.InjOn a.2 (Set.Iio a.1)) (hmass : ν (carrier a) = 1) :
    ν = ∑ j ∈ Finset.range a.1, ν {a.2 j} • Measure.dirac (a.2 j) := by
  let t := (Finset.range a.1).image a.2
  have he : carrier a = (t : Set Y) := by
    ext y
    simp [carrier, t]
  have hae : ∀ᵐ y ∂ν, y ∈ t := by
    apply (mem_ae_iff_prob_eq_one (Finset.measurableSet t)).mpr
    rwa [← he]
  calc
    ν = ∑ y ∈ t, ν {y} • Measure.dirac y := Measure.ae_mem_finset_iff.mp hae
    _ = _ := by
      dsimp only [t]
      rw [Finset.sum_image]
      exact fun i hi j hj h => hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

end CriticalFK.P323
