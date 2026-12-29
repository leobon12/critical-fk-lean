import CriticalFK.S02StatementsSphere

/-! The topological part of the fresh-area-chart argument. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P03
open ST2 S02

def originalTriple : Fin 3 → Fin (3 + 3) := fun i => ⟨i.val, by omega⟩
def freshTriple : Fin 3 → Fin (3 + 3) := fun i => ⟨3 + i.val, by omega⟩

theorem originalTriple_injective : Function.Injective originalTriple := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (3 + 3) => k.val) h)

theorem freshTriple_injective : Function.Injective freshTriple := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [freshTriple] at this
  omega

@[simp] theorem trackedPoint_fresh (p : Fin 3 → Sphere) (i : Fin 3) :
    trackedPoint p (freshTriple i) = p i := by
  simp [trackedPoint, freshTriple]

@[simp] theorem trackedPoint_old (p : Fin 3 → Sphere) (i : Fin 3) :
    trackedPoint p (originalTriple i) = standardMarks i := by
  simp [trackedPoint, originalTriple, i.isLt]

theorem fresh_distinct {p : Fin 3 → Sphere}
    (hp : Function.Injective (trackedPoint p)) : DistinctMarks p := by
  intro i j h
  apply freshTriple_injective
  apply hp
  simpa only [trackedPoint_fresh] using h

theorem fresh_avoids_marks {p : Fin 3 → Sphere}
    (hp : Function.Injective (trackedPoint p)) :
    Disjoint (range p) marks := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  have he : trackedPoint p (originalTriple j) = trackedPoint p (freshTriple i) := by
    simpa only [trackedPoint_old, trackedPoint_fresh] using hj
  have hi := congrArg Fin.val (hp he)
  simp only [originalTriple, freshTriple] at hi
  have := j.isLt
  omega

theorem normalizingMap_image_punctured {p : Fin 3 → Sphere}
    (hp : DistinctMarks p) : normalizingMap p '' punctured = (range p)ᶜ := by
  have hm := (normalizingMap_spec hp).2
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨i, hi⟩
    apply hy
    exact ⟨i, (normalizingMap p).injective ((hm i).trans hi)⟩
  · intro hx
    refine ⟨(normalizingMap p).symm x, ?_, (normalizingMap p).apply_symm_apply x⟩
    rintro ⟨i, hi⟩
    apply hx
    refine ⟨i, ?_⟩
    rw [← hm, hi, Homeomorph.apply_symm_apply]

theorem old_marks_regular_in_fresh_chart {p : Fin 3 → Sphere}
    (hp : Function.Injective (trackedPoint p)) :
    marks ⊆ normalizingMap p '' punctured := by
  rw [normalizingMap_image_punctured (fresh_distinct hp)]
  exact fun _ hx hy => Set.disjoint_left.mp (fresh_avoids_marks hp) hy hx

theorem two_charts_cover {p : Fin 3 → Sphere}
    (hp : Function.Injective (trackedPoint p)) :
    ST2.punctured ∪ normalizingMap p '' ST2.punctured = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ marks
  · exact Or.inr (old_marks_regular_in_fresh_chart hp hx)
  · exact Or.inl hx

theorem sampledChart_fresh (p : Fin 3 → Sphere) :
    sampledChart p freshTriple = normalizingMap p := by
  simp only [sampledChart, trackedPoint_fresh]

theorem sampledChart_original (p : Fin 3 → Sphere) :
    sampledChart p originalTriple = Homeomorph.refl Sphere := by
  have hi : DistinctMarks standardMarks := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simpa [standardMarks, pt, pole] using hij
  have hm : IsMobius (Homeomorph.refl Sphere) := by
    refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
    intro x
    induction x using OnePoint.rec <;> simp [fractional, pole, pt]
  simpa only [sampledChart, trackedPoint_old] using
    (normalizingMap_unique hi (Homeomorph.refl Sphere) hm (fun _ => rfl)).symm

theorem ae_fresh_charts_cover (hm : S02.C2_15_sample_measurable) :
    ∀ᵐ sp ∂stateAndFiniteMarks 3,
      DistinctMarks sp.2 ∧ marks ⊆ normalizingMap sp.2 '' punctured ∧
        ST2.punctured ∪ normalizingMap sp.2 '' ST2.punctured = univ := by
  filter_upwards [(hm 3).2.1] with sp hsp
  exact ⟨fresh_distinct hsp, old_marks_regular_in_fresh_chart hsp, two_charts_cover hsp⟩

theorem tracked_range_subset {n : ℕ} (p : Fin n → Sphere) :
    range (trackedPoint p) ⊆ marks ∪ range p := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < 3
  · exact Or.inl ⟨⟨i.val, hi⟩, by simp [trackedPoint, hi]⟩
  · exact Or.inr ⟨⟨i.val - 3, by omega⟩, by simp [trackedPoint, hi]⟩

theorem old_fresh_overlap_avoids {p : Fin 3 → Sphere}
    (hp : Function.Injective (trackedPoint p)) {z : Sphere}
    (hz : z ∈ ST2.punctured) (hz' : z ∈ normalizingMap p '' ST2.punctured) :
    z ∉ range (trackedPoint p) := by
  rw [normalizingMap_image_punctured (fresh_distinct hp)] at hz'
  intro h
  exact (tracked_range_subset p h).elim hz hz'

end CriticalFK.P03
