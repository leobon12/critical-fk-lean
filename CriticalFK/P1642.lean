import CriticalFK.P1642Core
import CriticalFK.P1642Neutral
import CriticalFK.P1599Plan

/-! P1642: `P1599.Gap6`, the first N stages of an extraction may be replaced. Sample space: that of y times those of
w 0, ..., w (N-1), with the product measure. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1642
open I01 P557 P1599

/-- The extraction x with other stages. -/
def withStages {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (S : ℕ → Stage Ω) : RawSurfaceData Ω where
  primary :=
    { law := x.primary.law
      scale j := (S j).scale
      finite j := (S j).finite
      limit := x.primary.limit
      placement ω j := (S j).placement ω }
  sphere := x.sphere
  height := x.height

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem withStages_restrict {x : RawSurfaceData Ω} {S : ℕ → Stage Ω} {s : ℕ → ℕ}
    (h : ∀ j, S (s j) = stageAt x (s j)) : (withStages x S).restrict s = x.restrict s := by
  have h1 : (withStages x S).restrict s = withStages x fun j => S (s j) := rfl
  have h2 : x.restrict s = withStages x fun j => stageAt x (s j) := rfl
  rw [h1,h2]
  exact congrArg _ (funext h)

/-- The chart of a stage. -/
def chartFrom (S : Stage Ω) (ω : Ω) : ChartStage := (⟨S.coord ω,(S.coord ω).continuous⟩ : SphereContinuous)

theorem chartStage_eq (x : RawSurfaceData Ω) (j : ℕ) : chartStage x j = chartFrom (stageAt x j) := rfl

end

section splice
variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) {N : ℕ} {W : Fin N → Type}
  [∀ i, MeasurableSpace (W i)] (w : ∀ i, RawSurfaceData (W i)) (k : Fin N → ℕ)

abbrev Joint (Ω : Type) {N : ℕ} (W : Fin N → Type) : Type := Ω × ∀ i, W i

def law : Measure (Joint Ω W) := y.primary.law.prod (Measure.pi fun i => (w i).primary.law)

def base : RawSurfaceData (Joint Ω W) := P599.pull y (law y w) Prod.fst

def newStages (j : ℕ) : Stage (Joint Ω W) :=
  if h : j < N then (stageAt (w ⟨j,h⟩) (k ⟨j,h⟩)).comp fun ω => ω.2 ⟨j,h⟩ else (stageAt y j).comp Prod.fst

def splice : RawSurfaceData (Joint Ω W) := withStages (base y w) (newStages y w k)

variable {y w k}

theorem fst_preserving (hw : ∀ i, IsProbabilityMeasure (w i).primary.law) :
    MeasurePreserving Prod.fst (law y w) y.primary.law := by
  have := hw
  exact measurePreserving_fst

theorem eval_preserving (hy : IsProbabilityMeasure y.primary.law) (hw : ∀ i, IsProbabilityMeasure (w i).primary.law)
    (i : Fin N) : MeasurePreserving (fun ω : Joint Ω W => ω.2 i) (law y w) (w i).primary.law := by
  have := hw
  exact (measurePreserving_eval (fun i => (w i).primary.law) i).comp measurePreserving_snd

theorem splice_ok (hy : IsRawChartExtraction y) (hw : ∀ i, IsRawChartExtraction (w i)) (j : ℕ) :
    (newStages y w k j).Ok (law y w) := by
  have h1 := prob hy
  have h2 := fun i => prob (hw i)
  unfold newStages
  split_ifs with h
  · exact (ok_of (hw _) _).comp (eval_preserving h1 h2 _)
  · exact (ok_of hy j).comp (fst_preserving h2)

/-- The new maps are independent of the tree and of the embedded part. -/
theorem splice_neutral (hw : ∀ i, IsRawChartExtraction (w i)) {s : ℕ → ℕ}
    (hy : IsRawChartExtraction (y.restrict s)) : IsNeutralEmbedding ((splice y w k).restrict s) := by
  have hP : IsProbabilityMeasure y.primary.law := prob (y := y.restrict s) hy
  have hQ : ∀ i, IsProbabilityMeasure (w i).primary.law := fun i => prob (hw i)
  have hin : AEMeasurable (surfaceInput y) y.primary.law := input_aemeasurable (y := y.restrict s) hy
  have ha : Measurable (neutralPast (y.restrict s)) := (P589.surface_core .free _ hy).2.1
  obtain ⟨q,hq,h⟩ := hy.2.2.1
  let G : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × (∀ i, W i) → S12.PrimaryInput × (ℕ → UnmarkedSample) :=
    fun p => (p.1.1,fun j => if h : s j < N then forgetMarks ((w ⟨s j,h⟩).primary.finite (k ⟨s j,h⟩) (p.2 ⟨s j,h⟩))
      else p.1.2 j)
  have hG : Measurable G := by
    refine measurable_fst.fst.prodMk (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : s j < N
    · simp only [hj,dite_true]
      exact P538.forgetMarks_measurable.comp ((ok_of (hw _) _).finite.comp
        ((measurable_pi_apply _).comp measurable_snd))
    · simp only [hj,dite_false]
      exact (measurable_pi_apply j).comp measurable_fst.snd
  have key := neutral_prod y.primary.law (Measure.pi fun i => (w i).primary.law) ha
    (e := embeddedPart y) (measurable_snd.comp_aemeasurable hin) measurable_fst q h hG measurable_fst fun _ _ => rfl
  have e : neutralPast ((splice y w k).restrict s) =
      fun ω : Joint Ω W => G (neutralPast (y.restrict s) ω.1,ω.2) := by
    funext ω
    refine Prod.ext rfl (funext fun j => ?_)
    change forgetMarks ((newStages y w k (s j)).finite ω) = dite _ _ _
    unfold newStages
    split_ifs <;> rfl
  refine ⟨q,hq,?_⟩
  rw [e]
  exact key

theorem splice_good {Λ : Measure SurfaceInput} (hy : Good Λ y) (hw : ∀ i, IsRawChartExtraction (w i)) :
    Good Λ (splice y w k) where
  past a := by
    rintro A ⟨V,hV,rfl⟩
    exact measurable_fst (hy.past a _ ⟨V,hV,rfl⟩)
  sources := hy.sources.comp measurable_fst
  law := (P599.map_pull (fst_preserving fun i => prob (hw i)) (input_aemeasurable hy.raw)).trans hy.law
  closed s hs := by
    refine raw_of_late (N := N) ?_ (fun j => splice_ok hy.raw hw (s j)) (splice_neutral hw (hy.closed s hs))
    have e : late ((splice y w k).restrict s) N = P599.pull (y.restrict (s ∘ (· + N))) (law y w) Prod.fst := by
      refine withStages_restrict (x := base y w) (S := newStages y w k) (s := fun j => s (j + N)) fun j => ?_
      have : ¬ s (j + N) < N := by have := hs.id_le (j + N); simp only [id] at this; omega
      unfold newStages
      rw [dite_eq_right this]; rfl
    rw [e]
    exact P599.pull_extraction _ (fst_preserving fun i => prob (hw i)) hy.past hy.sources
      (hy.closed _ (hs.comp fun a b h => Nat.add_lt_add_right h N))

end splice

/-- **The first N stages of an extraction may be replaced.** -/
theorem Gap6_of : CriticalFK.P1599.Gap6 := by
  intro Λ Ω _ _ y hy N W _ _ w k hw
  have h1 := prob hy.raw
  have h2 := fun i : Fin N => prob (hw i)
  refine ⟨Joint Ω fun i : Fin N => W i,inferInstance,inferInstance,
    splice y (fun i : Fin N => w i) fun i => k i,splice_good hy fun i => hw i,fun j hj => ?_,fun j hj => ?_⟩
  · have e : stageAt (splice y (fun i : Fin N => w i) fun i => k i) j =
        (stageAt (w j) (k j)).comp fun ω => ω.2 ⟨j,hj⟩ := dite_eq_left hj
    refine ⟨congrArg Stage.scale e,?_⟩
    rw [chartStage_eq,e]
    exact P599.map_pull (eval_preserving (w := fun i : Fin N => w i) h1 h2 ⟨j,hj⟩)
      (chartStage_measurable (hw j) (k j)).aemeasurable
  · have e : stageAt (splice y (fun i : Fin N => w i) fun i => k i) j = (stageAt y j).comp Prod.fst :=
      dite_eq_right (by omega)
    refine ⟨congrArg Stage.scale e,?_⟩
    rw [chartStage_eq,e]
    exact P599.map_pull (fst_preserving h2) (chartStage_measurable hy.raw j).aemeasurable

end CriticalFK.P1642
#print axioms CriticalFK.P1642.Gap6_of
