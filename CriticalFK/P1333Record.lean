import CriticalFK.P1333Paths
import CriticalFK.P1297Plan

/-! Splitting the completed record into the scalar record and the free sweep paths, and the
exact conditional mean of damped path readings under the finite record law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

abbrev FreePaths (c : FiniteChartCode) := Fin c.key.schema.sweeps → S12.SidePath

/-- Paths of the nuisance sweeps; the retained entries are a constant. -/
def freePaths (c : FiniteChartCode) (e : ChartRecord c) : FreePaths c :=
  fun i => if c.sweepRetained i.val then nilPath else P1297.pathRecord c e i.val

def splitRecord (c : FiniteChartCode) (e : ChartRecord c) : P1297.ScalarRecord c × FreePaths c :=
  (P1297.scalarRecord c e, freePaths c e)

/-- The retained paths stand in the block parameters. -/
def allPaths (c : FiniteChartCode) (x : P1297.ScalarRecord c × FreePaths c) : ℕ → S12.SidePath :=
  fun i => match P1298.slotOf c i with
    | some b => (x.1.2 b.1).1.2 b.2
    | none => if h : i < c.key.schema.sweeps then x.2 ⟨i,h⟩ else nilPath

def glueRecord (c : FiniteChartCode) (x : P1297.ScalarRecord c × FreePaths c) : ChartRecord c :=
  P1297.joinRecord c (x.1, allPaths c x)

theorem splitRecord_continuous (c : FiniteChartCode) : Continuous (splitRecord c) := by
  refine (P1297.scalarRecord_continuous c).prodMk (continuous_pi fun i => ?_)
  unfold freePaths
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp (P1297.pathRecord_continuous c)

theorem glueRecord_continuous (c : FiniteChartCode) : Continuous (glueRecord c) := by
  refine (P1297.joinRecord_continuous c).comp (continuous_fst.prodMk (continuous_pi fun i => ?_))
  unfold allPaths
  cases P1298.slotOf c i with
  | none =>
    by_cases h : i < c.key.schema.sweeps
    · simp only [h, dite_true]
      exact (continuous_apply _).comp continuous_snd
    · simp only [h, dite_false]; exact continuous_const
  | some b =>
    exact (continuous_apply _).comp ((continuous_apply b.1).comp continuous_fst.snd).fst.snd

/-- Nothing is lost on finite records. -/
theorem glue_split (c : FiniteChartCode) (hc : c.Separable) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) :
    glueRecord c (splitRecord c (recordOf c P r z)) = recordOf c P r z := by
  obtain ⟨⟨a, n⟩, u⟩ := z
  have hp : allPaths c (splitRecord c (recordOf c P r ((a,n),u))) =
      P1297.pathRecord c (recordOf c P r ((a,n),u)) := by
    funext i
    have h := congrFun (congrArg (fun s : P1298.Macro => s.1.2.2) (P1298.join_macro c hc P a n)) i
    change stepWordPath P (keyWord c (a,n) i) = _ at h
    change _ = stepWordPath P (keyWord c (a,n) i)
    rw [h]
    simp only [allPaths, P1298.joinMacro]
    cases hs : P1298.slotOf c i with
    | some b => rfl
    | none =>
      have hr : ¬ c.sweepRetained i := by
        intro hr
        simp [P1298.slotOf, hr] at hs
      by_cases hi : i < c.key.schema.sweeps
      · simp only [hi, dite_true]
        change (if c.sweepRetained i then nilPath else stepWordPath P (keyWord c (a,n) i)) = _
        rw [ite_eq_right hr, P1298.keyWord_free c _ i hr]
        simp only [hi, dite_true, P1298.nuisanceRecord]
      · simp only [hi, dite_false]; rfl
  unfold glueRecord
  rw [hp]
  exact P1297.joinRecord_split c _

/-! Readings of the scalar record. -/

def duration (c : FiniteChartCode) (s : P1297.ScalarRecord c) (i : ℕ) : ℝ := s.1.1.2 i

def firstOf (c : FiniteChartCode) (s : P1297.ScalarRecord c) (q : S12.CoordinateKey) : ℝ :=
  if h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q then s.1.1.1 h.choose.val else 0

def endpoints (c : FiniteChartCode) (s : P1297.ScalarRecord c) (i : ℕ) : ℝ × ℝ :=
  (firstOf c s (.sweepLeft i), firstOf c s (.sweepRight i))

theorem duration_continuous (c : FiniteChartCode) (i : ℕ) :
    Continuous fun s => duration c s i :=
  (continuous_apply i).comp continuous_fst.fst.snd

theorem firstOf_continuous (c : FiniteChartCode) (q : S12.CoordinateKey) :
    Continuous fun s => firstOf c s q := by
  unfold firstOf
  split_ifs with h
  · exact (continuous_apply _).comp continuous_fst.fst.fst
  · exact continuous_const

theorem endpoints_continuous (c : FiniteChartCode) (i : ℕ) :
    Continuous fun s => endpoints c s i :=
  (firstOf_continuous c _).prodMk (firstOf_continuous c _)

theorem firstOf_record (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (q : S12.CoordinateKey) :
    firstOf c (P1297.scalarRecord c (recordOf c P r z)) q =
      (firstValue c z.1.2.2.1 q : ℝ) / P := by
  unfold firstOf firstValue
  split_ifs with h
  · change (if h' : h.choose.val < c.firsts then (z.1.2.2.1 ⟨_,h'⟩ : ℝ) / P else 0) = _
    rw [dite_eq_left h.choose.isLt]
  · simp

theorem endpoints_record (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (i : ℕ) :
    endpoints c (P1297.scalarRecord c (recordOf c P r z)) i =
      S12.scaledEndpoint P (endOf c z.1.2.2.1 i) := by
  unfold endpoints
  rw [firstOf_record, firstOf_record]; rfl

theorem duration_record (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) :
    duration c (P1297.scalarRecord c (recordOf c P r z)) i.val =
      ((z.1.2.2.2 i).length : ℝ) / F05.peelingTime P := by
  change (if i.val < c.key.schema.sweeps then
    ((keyWord c z.1 i.val).length : ℝ) / F05.peelingTime P else 0) = _
  rw [ite_eq_left i.isLt, P1298.keyWord_free c _ _ hi, dite_eq_left i.isLt]

theorem freePaths_record (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) :
    freePaths c (recordOf c P r z) i = stepWordPath P (z.1.2.2.2 i) := by
  unfold freePaths
  rw [ite_eq_right hi]
  change stepWordPath P (keyWord c z.1 i.val) = _
  rw [P1298.keyWord_free c _ _ hi, dite_eq_left i.isLt]

theorem keyWord_length (c : FiniteChartCode) (a : BlockAtoms c) (n n' : NuisanceStage c)
    (h : ∀ i, (n.2.2 i).length = (n'.2.2 i).length) (i : ℕ) :
    (keyWord c (a,n) i).length = (keyWord c (a,n') i).length := by
  unfold keyWord
  dsimp only
  generalize List.findSome? _ _ = o
  cases o with
  | some w => rfl
  | none =>
    dsimp only
    split_ifs with hi
    · exact h ⟨i,hi⟩
    · rfl

/-- The scalar record reads the nuisance words only through their lengths. -/
theorem scalar_congr (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (a : BlockAtoms c) (u : Fin c.blocks → BlockSeeds) (n n' : NuisanceStage c)
    (h : lengthsOf c n = lengthsOf c n') :
    P1297.scalarRecord c (recordOf c P r ((a,n),u)) =
      P1297.scalarRecord c (recordOf c P r ((a,n'),u)) := by
  have h1 : n.1 = n'.1 := congrArg (·.1) h
  have h2 : n.2.1 = n'.2.1 := congrArg (·.2.1) h
  have h3 : ∀ i, (n.2.2 i).length = (n'.2.2 i).length := fun i =>
    congrFun (congrArg (·.2.2) h) i
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl
  · funext i
    change (if h : i < c.firsts then (n.2.1 ⟨i,h⟩ : ℝ) / P else 0) =
      if h : i < c.firsts then (n'.2.1 ⟨i,h⟩ : ℝ) / P else 0
    rw [h2]
  · funext i
    change (if i < c.key.schema.sweeps then
      ((keyWord c (a,n) i).length : ℝ) / F05.peelingTime P else 0) =
      if i < c.key.schema.sweeps then
        ((keyWord c (a,n') i).length : ℝ) / F05.peelingTime P else 0
    rw [keyWord_length c a n n' h3]
  · funext j
    change (if h : j < c.key.schema.chunks then (n.1 ⟨j,h⟩ : ℝ) / Real.sqrt P else 0) =
      if h : j < c.key.schema.chunks then (n'.1 ⟨j,h⟩ : ℝ) / Real.sqrt P else 0
    rw [h1]

end CriticalFK.P1333
