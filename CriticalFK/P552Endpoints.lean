import CriticalFK.I01DefsLocalCases
import Mathlib.Analysis.SpecificLimits.Basic

/-! Physical endpoints must be read from matched branch occurrences.
This module supplies a finite replacement for the two independent floor
lookups, together with the endpoint failure of the old lookup convention. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P552

abbrev Occurrence := ℕ × ℕ

/-- The two actual occurrences, including their common physical label. -/
def matchedOccurrences (source consumer : List Occurrence) (rev : Bool)
    (offset : Option ℤ) : List (Occurrence × Occurrence) :=
  source.flatMap fun a =>
    (consumer.filter fun b => b.1 = a.1 ∧
      some ((b.2 : ℤ) - (if rev then -1 else 1) * (a.2 : ℤ)) = offset).map (a, ·)

theorem matchedOccurrences_label {source consumer : List Occurrence} {rev : Bool}
    {offset : Option ℤ} {q : Occurrence × Occurrence}
    (hq : q ∈ matchedOccurrences source consumer rev offset) : q.1.1 = q.2.1 := by
  obtain ⟨a, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  have hb := List.mem_filter.mp hb
  simpa using (of_decide_eq_true hb.2).1.symm

/-- Finite nearest-index selection with a deterministic first-minimum tie rule.
The selection is made among branch matches, never among unrelated consumer
occurrences. In particular it also handles a singleton viable interval. -/
def nearestMatch (u : ℕ) : List (Occurrence × Occurrence) → Option (Occurrence × Occurrence)
  | [] => none
  | q :: qs => match nearestMatch u qs with
    | none => some q
    | some r => if Nat.dist u q.1.2 ≤ Nat.dist u r.1.2 then some q else some r

theorem nearestMatch_mem (u : ℕ) (qs : List (Occurrence × Occurrence))
    {q : Occurrence × Occurrence} (hq : nearestMatch u qs = some q) : q ∈ qs := by
  induction qs with
  | nil => simp [nearestMatch] at hq
  | cons a qs ih =>
    cases hr : nearestMatch u qs with
    | none =>
      simp only [nearestMatch, hr, Option.some.injEq] at hq
      exact hq ▸ List.mem_cons_self
    | some r =>
      by_cases hd : Nat.dist u a.1.2 ≤ Nat.dist u r.1.2
      · simp only [nearestMatch, hr, ite_eq_left hd, Option.some.injEq] at hq
        exact hq ▸ List.mem_cons_self
      · simp only [nearestMatch, hr, ite_eq_right hd, Option.some.injEq] at hq
        subst q
        exact List.mem_cons_of_mem _ (ih hr)

theorem nearestMatch_minimizes (u : ℕ) (qs : List (Occurrence × Occurrence))
    {q : Occurrence × Occurrence} (hq : nearestMatch u qs = some q) :
    ∀ r ∈ qs, Nat.dist u q.1.2 ≤ Nat.dist u r.1.2 := by
  induction qs generalizing q with
  | nil => simp [nearestMatch] at hq
  | cons a qs ih =>
    cases hr : nearestMatch u qs with
    | none =>
      have hempty : qs = [] := by
        cases qs with
        | nil => rfl
        | cons b bs =>
          cases hs : nearestMatch u bs with
          | none => simp [nearestMatch, hs] at hr
          | some s =>
            simp only [nearestMatch, hs] at hr
            split at hr <;> contradiction
      subst qs
      simp only [nearestMatch, Option.some.injEq] at hq
      subst q
      simp
    | some r =>
      by_cases hd : Nat.dist u a.1.2 ≤ Nat.dist u r.1.2
      · simp only [nearestMatch, hr, ite_eq_left hd, Option.some.injEq] at hq
        subst q
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact le_rfl
        · exact hd.trans (ih hr s hs)
      · simp only [nearestMatch, hr, ite_eq_right hd, Option.some.injEq] at hq
        subst q
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact le_of_lt (lt_of_not_ge hd)
        · exact ih hr s hs

theorem nearestMatch_eq_none_iff (u : ℕ) (qs : List (Occurrence × Occurrence)) :
    nearestMatch u qs = none ↔ qs = [] := by
  cases qs with
  | nil => simp [nearestMatch]
  | cons q qs =>
    cases hr : nearestMatch u qs with
    | none => simp [nearestMatch, hr]
    | some r =>
      simp only [nearestMatch, hr]
      split <;> simp

theorem matchedOccurrences_nonempty {source consumer : List Occurrence} {rev : Bool}
    {v : ℤ} (hv : v ∈ I01.transportValues source consumer rev) :
    ∃ q, q ∈ matchedOccurrences source consumer rev (some v) := by
  obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hv
  obtain ⟨hb, hl⟩ := List.mem_filter.mp hb
  refine ⟨(a,b), List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩⟩
  exact List.mem_filter.mpr ⟨hb, decide_eq_true ⟨of_decide_eq_true hl, congrArg some he⟩⟩

def branchMatchAt {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort)
    (rev : Bool) (k j : ℕ) (u : ℝ) : Option (Occurrence × Occurrence) :=
  nearestMatch ⌊u * p.scale j⌋₊ (matchedOccurrences
    (I01.interfaceAt p c z s j) (I01.interfaceAt p c z t j) rev
    (I01.chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 s t rev k))

/-- A genuine finite branch never uses the common cemetery value, even if
the requested limiting index lies outside its finite source interval. -/
theorem branchMatchAt_exists {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort)
    (rev : Bool) (k j : ℕ) (u : ℝ) (v : ℤ)
    (hv : I01.chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 s t rev k =
      some v) : ∃ q, branchMatchAt p c z s t rev k j u = some q := by
  have hm : v ∈ I01.transportValues (I01.interfaceAt p c z s j)
      (I01.interfaceAt p c z t j) rev := List.mem_of_getElem? hv
  obtain ⟨q, hq⟩ := matchedOccurrences_nonempty hm
  have hn : matchedOccurrences (I01.interfaceAt p c z s j)
      (I01.interfaceAt p c z t j) rev (some v) ≠ [] := by
    intro he
    simp only [he, List.not_mem_nil] at hq
  unfold branchMatchAt
  rw [hv]
  cases hr : nearestMatch ⌊u * p.scale j⌋₊
      (matchedOccurrences (I01.interfaceAt p c z s j) (I01.interfaceAt p c z t j)
        rev (some v)) with
  | none => exact False.elim (hn ((nearestMatch_eq_none_iff _ _).mp hr))
  | some a => exact ⟨a, rfl⟩

def matchedSourcePoint {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort)
    (rev : Bool) (k : ℕ) (u : ℝ) : ST1.Sphere :=
  limUnder atTop fun j => I01.placedOrigin p j z.1
    ((branchMatchAt p c z s t rev k j u).map fun q => q.1.1)

def matchedConsumerPoint {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort)
    (rev : Bool) (k : ℕ) (u : ℝ) : ST1.Sphere :=
  limUnder atTop fun j => I01.placedOrigin p j z.1
    ((branchMatchAt p c z s t rev k j u).map fun q => q.2.1)

/-- Equality follows from exact shared labels before taking any limit.
This does not assert that the selected points converge. -/
theorem matched_points_eq {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort)
    (rev : Bool) (k : ℕ) (u : ℝ) :
    matchedSourcePoint p c z s t rev k u = matchedConsumerPoint p c z s t rev k u := by
  unfold matchedSourcePoint matchedConsumerPoint
  congr 1
  funext j
  cases hm : branchMatchAt p c z s t rev k j u with
  | none => rfl
  | some q =>
    have he := matchedOccurrences_label (nearestMatch_mem _ _ hm)
    simp only [Option.map_some, he]

/-- Exact replacement of the point fields of the current owner's record.
All integer rows, arcs, lengths, and closed viability tests are preserved. -/
def endpointRepairedCase {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (b : Fin c.blocks) (z : Ω × I01.MosaicMarks)
    (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ) :=
  { I01.viableCase p c b z s t rev k with
    sourcePoint := matchedSourcePoint p c z s t rev k
    transportedPoint := matchedConsumerPoint p c z s t rev k }

theorem endpointRepairedCase_persistence {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (c : I01.FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ) :
    let v := endpointRepairedCase p c b z s t rev k
    ∀ u ∈ S12.closedViable v.lo v.hi v.tests, v.sourcePoint u = v.transportedPoint u :=
  fun u _ => matched_points_eq p c z s t rev k u

/-- Model of the old exact-index readers. The branch is at source index one;
the consumer also has an unrelated preceding occurrence at index zero. -/
theorem exact_floor_endpoint_failure :
    let source : List Occurrence := [(7,1)]
    let consumer : List Occurrence := [(8,0),(7,1)]
    (I01.transportValues source consumer false = [0]) ∧
    Tendsto (fun j : ℕ => (1 : ℝ) / (j+1)) atTop (𝓝 0) ∧
    ∀ j : ℕ,
      ((source.find? fun a => a.2 = ⌊(0 : ℝ) * (j+1)⌋₊).map Prod.fst).getD 99 ≠
      ((consumer.find? fun a => (a.2 : ℤ) =
        0 + (1 : ℤ) * ⌊(0 : ℝ) * (j+1)⌋₊).map Prod.fst).getD 99 := by
  refine ⟨by decide, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro j
  norm_num

#print axioms matched_points_eq
#print axioms endpointRepairedCase_persistence
#print axioms branchMatchAt_exists
#print axioms exact_floor_endpoint_failure

end CriticalFK.P552
