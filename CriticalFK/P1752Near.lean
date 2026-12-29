import CriticalFK.P1752Unit

/-! P1752: the scales of a realized key read its sizes; the finitely many linear forms of the scales which
have to stay away from 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

variable {c : FiniteChartCode}

/-- Scaled outer count of slice number j of the requests, and scaled duration of sweep number j. -/
def oS (c : FiniteChartCode) (s : ChartScales) (j : ℕ) : ℝ :=
  s.1 (c.key.schema.first.idxOf (.outer (chunkRank (reqs c) j)))
def dS (c : FiniteChartCode) (s : ChartScales) (j : ℕ) : ℝ := s.2.1 (sweepRank (reqs c) j)

theorem oS_continuous (j : ℕ) : Continuous fun s => oS c s j := (continuous_apply _).comp continuous_fst
theorem dS_continuous (j : ℕ) : Continuous fun s => dS c s j :=
  (continuous_apply _).comp (continuous_fst.comp continuous_snd)

theorem oS_key {x : PalmSample} {P : ℝ} {m : MosaicMarks} {j : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[j]? = some a) (hc : isCut a = true) :
    oS c (keyScales c P (rawChartKey c x P m)) j = outerOf c (rawChartKey c x P m) j / P := by
  have hmem : S12.CoordinateKey.outer (chunkRank (reqs c) j) ∈ c.key.schema.first :=
    List.mem_append_left _ (List.mem_filter.2 ⟨P532.outer_mem (reqs c) ⟨_, rank_lt ha hc⟩, rfl⟩)
  have hi := List.idxOf_lt_length_of_mem hmem
  have h : c.key.schema.first.idxOf (.outer (chunkRank (reqs c) j)) < c.firsts := hi
  rw [outerOf_eq ha hc]
  simp only [oS, keyScales, dite_eq_left h]
  congr 1
  have e : (rawChartKey c x P m).2.2.1 ⟨_, h⟩ =
      mosaicFirstValue x P c.key.requests m (.outer (chunkRank (reqs c) j)) := by
    simp only [rawChartKey, chartCoordinates]
    rw [show c.key.schema.first[(⟨_, h⟩ : Fin c.firsts)] = S12.CoordinateKey.outer (chunkRank (reqs c) j) from
      List.getElem_idxOf hi]
  rw [e]
  simp [mosaicFirstValue, P865.outer_value (x := x) (P := P) (m := m) ha (cut_chunk hc), MosaicPiece.outerCount]

theorem dS_key {P : ℝ} {k : RawChartKey c} {j : ℕ} (hj : j ∈ sweepSet c) :
    dS c (keyScales c P k) j = durOf c k j / F05.peelingTime P := by
  obtain ⟨b, hb, hs⟩ := mem_sweepSet.1 hj
  have h : sweepRank (reqs c) j < c.key.schema.sweeps :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hb hs)).1
  simp only [dS, keyScales, ite_eq_left h, durOf]

inductive Kind
  | whole | cutLow | cutHigh | clockLow | clockHigh

instance : Finite Kind := Finite.of_injective (β := Fin 5)
  (fun | .whole => 0 | .cutLow => 1 | .cutHigh => 2 | .clockLow => 3 | .clockHigh => 4)
  fun a b h => by cases a <;> cases b <;> first | rfl | simp at h

/-- Sizes of the forms: κ a mark, J a set of requests, and one of five kinds. -/
abbrev Form (c : FiniteChartCode) := Mark c × {J // J ∈ (Finset.range (reqs c).length).powerset} × Kind

abbrev ring (κ : Mark c) : Finset ℕ := ringOf (reqs c) (endI κ)

def cutForm (κ : Mark c) (J : Finset ℕ) (q : ℝ) (s : ChartScales) : ℝ :=
  ∑ j ∈ ring κ, ((if j ∈ J then 1 else 0) - q) * oS c s j

def InRing (κ : Mark c) (J : Finset ℕ) : Prop := J ⊆ ring κ ∧ J.Nonempty ∧ J ≠ ring κ
def InClock (c : FiniteChartCode) (J : Finset ℕ) : Prop := J ⊆ sweepSet c ∧ J.Nonempty

def form (i : Form c) (s : ChartScales) : ℝ :=
  match i.2.2 with
  | .whole => if (ring i.1).Nonempty then ∑ j ∈ ring i.1, oS c s j else 1
  | .cutLow => if InRing i.1 i.2.1.1 then cutForm i.1 i.2.1.1 (low i.1) s else 1
  | .cutHigh => if InRing i.1 i.2.1.1 then cutForm i.1 i.2.1.1 (high i.1) s else 1
  | .clockLow => if InClock c i.2.1.1 then ∑ j ∈ i.2.1.1, dS c s j - low i.1 else 1
  | .clockHigh => if InClock c i.2.1.1 then ∑ j ∈ i.2.1.1, dS c s j - high i.1 else 1

theorem form_continuous (i : Form c) : Continuous (form i) := by
  have h1 := oS_continuous (c := c)
  have h2 := dS_continuous (c := c)
  obtain ⟨κ, J, n⟩ := i
  change Continuous fun s => form (κ, J, n) s
  cases n <;> simp only [form, cutForm] <;> split_ifs <;> fun_prop

/-- A nontrivial linear form of outer counts has no atom at 0 in the limit laws of the scales. -/
def SpreadOuter : Prop := OnScales fun c _ P =>
  ∀ (J : Finset ℕ) (a : ℕ → ℝ), (∀ j ∈ J, ∃ b, (reqs c)[j]? = some b ∧ isCut b = true) → (∃ j ∈ J, a j ≠ 0) →
    ∀ R₀ : Measure ChartScales, S03.WeakLimit
      (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ →
      R₀ {s | ∑ j ∈ J, a j * oS c s j = 0} = 0

/-- A nontrivial linear form of durations has no atom in the limit laws of the scales. -/
def SpreadDurations : Prop := OnScales fun c _ P =>
  ∀ J ⊆ sweepSet c, ∀ a : ℕ → ℝ, (∃ j ∈ J, a j ≠ 0) → ∀ (q : ℝ) (R₀ : Measure ChartScales), S03.WeakLimit
    (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ →
    R₀ {s | ∑ j ∈ J, a j * dS c s j = q} = 0

theorem ring_cut {i j : ℕ} (h : j ∈ ringOf (reqs c) i) : ∃ b, (reqs c)[j]? = some b ∧ isCut b = true :=
  (Finset.mem_filter.1 h).2.1

theorem forms_full (h1 : SpreadOuter) (h2 : SpreadDurations) : OnScales fun c _ P =>
    Full c P {s | ∀ i : Form c, form i s ≠ 0} := by
  intro c hc bound P hP hlim
  refine ⟨?_, fun R₀ hR => ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (form_continuous i) continuous_const
  · have e : {s | ∀ i : Form c, form i s ≠ 0}ᶜ = ⋃ i : Form c, {s | form i s = 0} := by ext s; simp
    rw [e]
    refine measure_iUnion_null fun i => ?_
    have key : ∀ (κ : Mark c) (J : Finset ℕ) (q : ℝ), InRing κ J → R₀ {s | cutForm κ J q s = 0} = 0 := by
      intro κ J q ⟨a1, ⟨j, hj⟩, a3⟩
      refine h1 c hc bound P hP hlim (ring κ) _ (fun j hj => ring_cut hj) ?_ R₀ hR
      by_cases hq : q = 0
      · exact ⟨j, a1 hj, by simp [hq, hj]⟩
      · obtain ⟨j', h3, h4⟩ := Finset.exists_of_ssubset (a1.ssubset_of_ne a3)
        exact ⟨j', h3, by simpa [h4] using hq⟩
    have h0 : R₀ {s : ChartScales | (1:ℝ) = 0} = 0 := by simp
    obtain ⟨κ, J, n⟩ := i
    cases n <;> simp only [form] <;> split_ifs with h <;> first | exact h0 | skip
    · obtain ⟨j, hj⟩ := h
      simpa using h1 c hc bound P hP hlim (ring κ) (fun _ => 1) (fun j hj => ring_cut hj) ⟨j, hj, one_ne_zero⟩ R₀ hR
    · exact key _ _ _ h
    · exact key _ _ _ h
    · obtain ⟨h, j, hj⟩ := h
      simpa only [sub_eq_zero, one_mul] using
        h2 c hc bound P hP hlim _ h (fun _ => 1) ⟨j, hj, one_ne_zero⟩ (low κ) R₀ hR
    · obtain ⟨h, j, hj⟩ := h
      simpa only [sub_eq_zero, one_mul] using
        h2 c hc bound P hP hlim _ h (fun _ => 1) ⟨j, hj, one_ne_zero⟩ (high κ) R₀ hR

end CriticalFK.P1752
