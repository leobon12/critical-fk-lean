import CriticalFK.P1345Point
import CriticalFK.P881Plan
import CriticalFK.P880Rows

/-! P1345: `P553.Gap6` without slot counts. A unit discrepancy moves the rows of a chart
from one bounded formal point to another one, so the column is bounded modulo the lattice.
The pieces are the four structural pieces of P881 and one piece on transports, which
replaces `P881.Gap5`. The pieces of P880 (one of them is false as typed) are not used. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 P881

/-- A translation between two interfaces is bounded at every normal point, also with
one unit discrepancy. This is `P881.Gap5` with `NormalOn` (`P1345Point`) for `P881.Normal`,
and implies it (`P881_Gap5_of` below). Idea: that of `P881.Gap5`: follow one slot; k = 2 for
every bridge, lengths (0,0) at a birth and (1,0) before a jump, so a generation sends the
distance d to d or 2-d. New is one ring whose inner side has three bases: the disk born from
it starts with (0,1). A slot meets at most one fresh birth after its creation, so this
costs one unit once; positions on a ring are partial sums with total at most 3. Use
`I01.chartInterface`, `S08.bridgeSlots`, `S08.faceSlots`, `P866.height_kept`,
`P866.slot_between` (P866Heights), `P1648.central_read`, `P1648.face_read` (P1648Read). -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∃ C : ℕ, OnCharts p fun c z => Walks p c z → Births p c z →
      ∀ δ, UnitPoint c δ → ∀ y, NormalOn p c z δ y →
        ∀ b : Fin c.blocks, ∀ q ∈ c.rows[b],
          (∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) →
          ∃ n : ℤ, |n| ≤ C ∧
            ValueOn p c z (fun x P m => (slotRowValue c.key x P m q).getD 0) y δ n

theorem P881_Gap5_of (h : Gap1) : P881.Gap5 := by
  intro Ω _ p hp
  obtain ⟨C, h⟩ := h Ω p hp
  refine ⟨C, fun c hc bound => ?_⟩
  filter_upwards [h c hc bound] with z hz hs hW hB y hy
  exact hz hs hW hB 0 (.inl rfl) y (normalOn_zero hy)

section rows
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks}

/-- All rows are bounded at a normal point with a discrepancy. -/
theorem rows_boundedOn (hc : c.Compilable) {bound C : ℕ} (hz : z ∈ stableChartEvent p c bound)
    (h1 : ∀ (α : IntVec c.key.schema.first.length) (γ : IntVec c.key.schema.chunks) (κ : ℤ),
      α ≠ 0 → ¬ ∀ᶠ j in atTop,
        (∑ i, α i * coordY p c z j i) + (∑ i, γ i * coordE p c z j i) + κ = 0)
    (h2 : ∀ (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      ¬ ∀ᶠ j in atTop, (∑ i, γ i * coordE p c z j i) + κ = 0)
    {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length}
    (hy : NormalOn p c z δ y)
    (h5 : ∀ b : Fin c.blocks, ∀ q ∈ c.rows[b],
      (∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) →
      ∃ n : ℤ, |n| ≤ C ∧
        ValueOn p c z (fun x P m => (slotRowValue c.key x P m q).getD 0) y δ n)
    (b : Fin c.blocks) (i : Fin (c.dim b)) :
    |(compiledRow c c.rows[b][i]).eval y δ| ≤ ((10 + C : ℕ) : ℤ) := by
  have hmem : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem i.isLt
  have hread := compiled_reads hc hz b i
  have hval : ∀ {n : ℤ}, ValueOn p c z
      (fun x P m => (slotRowValue c.key x P m c.rows[b][i]).getD 0) y δ n →
      (compiledRow c c.rows[b][i]).eval y δ = n := by
    rintro n ⟨e, he, hn⟩
    exact (reads_unique h1 h2 hread he y δ).trans hn
  have hcoord : c.rows[b][i].isRetainedCoordinate = true →
      ∃ k : Fin c.key.schema.first.length,
        c.key.schema.first[k] = P553.retainedKey c.rows[b][i] ∧
        (compiledRow c c.rows[b][i]).eval y δ = y k := by
    intro hr
    have hk := P553.retained_key_mem c hc b _ hmem hr
    have hlt := List.idxOf_lt_length_iff.mpr hk
    have he : c.key.schema.first[(⟨_, hlt⟩ : Fin c.key.schema.first.length)] =
        P553.retainedKey c.rows[b][i] := List.getElem_idxOf hlt
    refine ⟨⟨_, hlt⟩, he, ?_⟩
    rw [← S12.compile_eval, P553.retained_compiled c hc b i hr _ he, S12.compile_eval]
    rfl
  push_cast
  have hC : (0 : ℤ) ≤ C := Nat.cast_nonneg C
  cases hq : c.rows[b][i] with
  | outer r =>
    obtain ⟨k, hk, hv⟩ := hcoord (by rw [hq]; rfl)
    rw [hq] at hk hv
    rw [hv]
    have := hy.outer k r hk
    rw [abs_le]; omega
  | left r =>
    obtain ⟨k, hk, hv⟩ := hcoord (by rw [hq]; rfl)
    rw [hq] at hk hv
    rw [hv]
    have := hy.sweep k r (.inl hk)
    omega
  | right r =>
    obtain ⟨k, hk, hv⟩ := hcoord (by rw [hq]; rfl)
    rw [hq] at hk hv
    rw [hv]
    have := hy.sweep k r (.inr hk)
    omega
  | terminal r =>
    obtain ⟨a, t, hr⟩ := terminal_request hc b (hq ▸ hmem)
    obtain ⟨n, hn, hv⟩ := hy.terminal r a t hr
    have := hval (n := n) (by rw [hq]; exact hv)
    rw [hq] at this
    rw [this]
    omega
  | transport s t rev r =>
    obtain ⟨n, hn, hv⟩ := h5 b _ hmem ⟨s, t, rev, r, .inl hq⟩
    rw [← hq, hval hv]
    omega
  | threshold s t rev r =>
    obtain ⟨n, hn, hv⟩ := h5 b _ hmem ⟨s, t, rev, r, .inr hq⟩
    rw [← hq, hval hv]
    omega
end rows

/-- `P553.Gap6` from the pieces of P881 and `Gap1`; the bound is an absolute constant
for each extraction. -/
theorem Gap6_plan (h1 : P881.Gap1) (h2 : P881.Gap2) (h3 : P881.Gap3) (h4 : P881.Gap4)
    (h5 : CriticalFK.P1345.Gap1) : CriticalFK.P553.Gap6 := by
  intro Ω _ p B buffers _ hp
  obtain ⟨C, h5⟩ := h5 Ω p hp
  refine ⟨fun _ => 2 * (10 + C), fun k => ?_⟩
  by_cases hlaw : compiledChartLaw p buffers k = 0
  · rw [hlaw]
    simp
  have hc : (chartIndex k).1.Compilable := by
    by_contra hc
    exact hlaw (ite_eq_right hc)
  have hS : (p.law.prod mosaicMarkLaw)
      (stableChartEvent p (chartIndex k).1 (chartIndex k).2) ≠ 0 := by
    intro h
    refine hlaw ?_
    rw [compiledChartLaw_of p buffers k hc, limitChartMeasure, Measure.restrict_eq_zero.mpr h]
    exact Measure.restrict_zero _
  obtain ⟨z, hz, g1, g2, g3, g4, g5⟩ : ∃ z ∈ stableChartEvent p (chartIndex k).1 (chartIndex k).2,
      _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    by_contra hn
    refine hS (measure_mono_null (fun z hz => ?_)
      (((h1 Ω p hp _ hc (chartIndex k).2).and ((h2 Ω p hp _ hc (chartIndex k).2).and
        ((h3 Ω p hp _ hc (chartIndex k).2).and ((h4 Ω p hp _ hc (chartIndex k).2).and
          (h5 _ hc (chartIndex k).2)))))))
    intro hg
    exact hn ⟨z, hz, hg.1 hz, hg.2.1 hz, hg.2.2.1 hz, hg.2.2.2.1 hz, hg.2.2.2.2 hz⟩
  have key : ∀ δ, UnitPoint (chartIndex k).1 δ → ∃ y, ∀ (b : Fin (chartIndex k).1.blocks)
      (i : Fin ((chartIndex k).1.dim b)),
      |(compiledRow (chartIndex k).1 (chartIndex k).1.rows[b][i]).eval y δ| ≤
        ((10 + C : ℕ) : ℤ) := by
    intro δ hδ
    obtain ⟨y, hy⟩ := exists_normalOn hδ g3 (g4 g3)
    exact ⟨y, rows_boundedOn hc hz g1 g2 hy (g5 g3 (g4 g3) δ hδ y hy)⟩
  obtain ⟨y0, hy0⟩ := key 0 (.inl rfl)
  refine .of_forall fun _ b a => ?_
  dsimp only
  intro _
  obtain ⟨ya, hya⟩ := key (Pi.single a 1) (.inr ⟨a, rfl⟩)
  refine P880.representative_of_variation _ b a (ya - y0) _ fun i => ?_
  have e0 := hy0 b i
  have ea := hya b i
  rw [← S12.compile_eval, S12.IntegerRow.eval] at e0 ea
  rw [map_zero, add_zero] at e0
  change -((2 * (10 + C) : ℕ) : ℤ) ≤
      (compiledRow _ (chartIndex k).1.rows[b][i]).compile.first (ya - y0) +
        (compiledRow _ (chartIndex k).1.rows[b][i]).compile.discrepancy (Pi.single a 1) ∧
    (compiledRow _ (chartIndex k).1.rows[b][i]).compile.first (ya - y0) +
        (compiledRow _ (chartIndex k).1.rows[b][i]).compile.discrepancy (Pi.single a 1) ≤
      ((2 * (10 + C) : ℕ) : ℤ)
  rw [map_sub]
  rw [abs_le] at e0 ea
  push_cast at e0 ea ⊢
  constructor <;> linarith [e0.1, e0.2, ea.1, ea.2]

/-- `P553.Gap7` from the same five pieces. -/
theorem Gap7_plan (h1 : P881.Gap1) (h2 : P881.Gap2) (h3 : P881.Gap3) (h4 : P881.Gap4)
    (h5 : CriticalFK.P1345.Gap1) : CriticalFK.P553.Gap7 :=
  P881.Gap7_plan h1 h2 h3 h4 (P881_Gap5_of h5)

#print axioms Gap6_plan
#print axioms Gap7_plan
#print axioms P881_Gap5_of

end CriticalFK.P1345
