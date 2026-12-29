import CriticalFK.P881Normal
import CriticalFK.P553Plan

/-! P881: `P553.Gap7` from five facts about the actual chart. The formal point
at which the rows are bounded, the solution for the target marks and the passage
from observed integers to compiled rows are proved (`P881Solve`, `P881Base`,
`P881Normal`, below). All pieces are stated almost everywhere for the measure of
the samples, with membership in the stable event as a hypothesis: no
measurability of that event and no buffers are needed. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P881
open I01

/-- A statement for almost every stable sample of every compilable chart. -/
def OnCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (Q : (c : FiniteChartCode) → Ω × MosaicMarks → Prop) : Prop :=
  ∀ c : FiniteChartCode, c.Compilable → ∀ bound : ℕ,
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound → Q c z

/-- No integer relation between the free integers Y (macroscopic part).
Idea: on a set of positive measure let the relation hold for all large j. Divide by
`p.scale j`: Y/P tends to the limit sizes, side changes and marks, e/P tends to 0, so the
limit coordinates satisfy a linear relation. They have a joint law without atoms on
hyperplanes: expose them in the order of the schedule, each one has a density given the
earlier ones (jump sizes: Levy counting; side changes: Cauchy at a positive time; marks: uniform).
Two bridge requests may name the same jump; such a chart is not `Independent`
(the port signature fixes the coincidence of the active slot), so `Compilable` excludes it.
Use: `HasMosaicLimits`, `PrimaryLabels`, `P552.compilable_realized`,
X-LevyCounting, X-CauchyRecords. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    OnCharts p fun c z => ∀ (α : IntVec c.key.schema.first.length)
      (γ : IntVec c.key.schema.chunks) (κ : ℤ), α ≠ 0 →
      ¬ ∀ᶠ j in atTop, (∑ i, α i * coordY p c z j i) + (∑ i, γ i * coordE p c z j i) + κ = 0

/-- No integer relation between the discrepancies e alone (microscopic part).
Idea: given the numbers of outer bases, the inner counts of the slices of a ring are sums of
geometric variables under a local weight which depends on the total only; so the
probability that a fixed nontrivial integer combination of the e's has a fixed value tends to
zero as the ring grows (local limit bound), and an event which holds for all large j has at most the
liminf of these probabilities (Fatou). Exact finite laws: S03/S08 ring kernels, F06/P163;
no limit of e is needed. Disjoint slices and different rings are treated in the order of
the schedule. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    OnCharts p fun c z => ∀ (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      ¬ ∀ᶠ j in atTop, (∑ i, γ i * coordE p c z j i) + κ = 0

/-- The history of one caller (`Walk` in `P881Defs`).
Idea: `MosaicPiece.Separate` orders the requests of one address by their steps;
`finiteMosaicAdmissible` covers the sphere and `PiecesDisjoint` forbids double ownership, so no
step before the last one is left out. The length identities are `S08.lengthStep` (inside
`IsPeelEvent`) for the jumps and `MosaicPiece.sideChange` for the sweeps; the terminal size is
the perimeter of a valid frame. Sides, order and rings are constant for large j: two macroscopic
jumps have a positive distance and are not at time zero (`PrimaryLabels`, `HasMosaicLimits`),
which also gives `spaced`. Use `P874Trace`, `P872Geometry`, `P872Owner`, `P873Steps`
(states and ownership of one caller). -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    OnCharts p fun c z => Walks p c z

/-- The births (`Births` in `P881Defs`), given the histories.
Idea: a disk is cut off by a designated bridge or fills a designated (or the central) ring:
otherwise it would be owned twice or not covered. Its size is the bridge number or the number of
bases on its side of the ring. t a is the key (birth, j+1) of `callerMarkKeys`; it is injective,
because the target of a caller is on the rim of none of its bridge children, and names are unique
(last clause of `finiteMosaicAdmissible`). Fresh caller: left length = mark - 1 (`frameAt`, rim
rotated by the source). Bridge child: the target slot sits at old distance d from the active slot of the
parent; its index in the child is d-1 (left bridge) or k-d (right bridge), and d is
plus or minus the mark of the child plus lengths and marks of the ancestors. Which of
the finitely many cases holds is constant for large j. -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    OnCharts p fun c z => Walks p c z → Births p c z

/-- A translation between two interfaces is bounded at every normal point.
Idea: follow one slot. In one caller its distance d from the active slot changes by the
change of the length of its side. A left bridge hands it on as d-1 or k+1-d, a right bridge as d
or k-d. At a normal point k = 2, lengths are (0,0) at a birth and (1,0) before a jump,
so one whole generation acts on d(birth) as d or 2-d: NO growth with the number of
callers. A slot meets at most one fresh birth after its creation (it is eligible
afterwards), whose source mark is 0 at a normal point; ring positions are partial sums of nonnegative
numbers with sum 2. So C is absolute (50 is enough). The branch number r keeps its meaning
because the code fixes order and signs. The expression exists because the chart is compilable;
charts in which it would contain the unrecorded source of a `.start` terminal are not.
Use `I01.chartInterface`, `S08.bridgeSlots`, `S08.faceSlots`, `I01.bridgeNext`. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∃ C : ℕ, OnCharts p fun c z => Walks p c z → Births p c z → ∀ y, Normal p c z y →
      ∀ b : Fin c.blocks, ∀ q ∈ c.rows[b],
        (∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) →
        ∃ n : ℤ, |n| ≤ C ∧
          ValueAt p c z (fun x P m => (slotRowValue c.key x P m q).getD 0) y n

section assembly
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks}

theorem linear_sum {d : ℕ} (f : IntVec d →ₗ[ℤ] ℤ) (v : IntVec d) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin d => ℤ) v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : IntVec d) = v i • Pi.single i (1 : ℤ) := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- Two expressions for the same observation agree at every formal point. -/
theorem reads_unique
    (h1 : ∀ (α : IntVec c.key.schema.first.length) (γ : IntVec c.key.schema.chunks) (κ : ℤ),
      α ≠ 0 → ¬ ∀ᶠ j in atTop,
        (∑ i, α i * coordY p c z j i) + (∑ i, γ i * coordE p c z j i) + κ = 0)
    (h2 : ∀ (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      ¬ ∀ᶠ j in atTop, (∑ i, γ i * coordE p c z j i) + κ = 0)
    {f : Obs} {e e' : Expr c} (he : Reads p c z f e) (he' : Reads p c z f e')
    (y : IntVec c.key.schema.first.length) (δ : IntVec c.key.schema.chunks) :
    e.eval y δ = e'.eval y δ := by
  let D : Expr c := .add e (.neg e')
  let α : IntVec c.key.schema.first.length := fun i => D.compile.first (Pi.single i 1)
  let γ : IntVec c.key.schema.chunks := fun i => D.compile.discrepancy (Pi.single i 1)
  have hD : ∀ Y E, D.eval Y E =
      (∑ i, α i * Y i) + (∑ i, γ i * E i) + D.compile.constant := by
    intro Y E
    rw [← S12.compile_eval, S12.IntegerRow.eval, linear_sum D.compile.first,
      linear_sum D.compile.discrepancy]
  have h0 : ∀ᶠ j in atTop, D.eval (coordY p c z j) (coordE p c z j) = 0 :=
    (he.and he').mono fun j hj => by
      simp only [D, S12.SlotExpression.eval, ← hj.1, ← hj.2, add_neg_cancel]
  have hα : α = 0 := by
    by_contra h
    exact h1 α γ _ h (h0.mono fun j hj => (hD _ _).symm.trans hj)
  have hγ : γ = 0 := by
    by_contra h
    refine h2 γ D.compile.constant h (h0.mono fun j hj => ?_)
    have := (hD _ _).symm.trans hj
    simpa [hα] using this
  have hκ : D.compile.constant = 0 := by
    obtain ⟨j, hj⟩ := h0.exists
    have := (hD _ _).symm.trans hj
    simpa [hα, hγ] using this
  have := hD y δ
  rw [hα, hγ, hκ] at this
  simp only [D, S12.SlotExpression.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero] at this
  omega

/-- The compiled row reads its own observation. -/
theorem compiled_reads (hc : c.Compilable) {bound : ℕ} (hz : z ∈ stableChartEvent p c bound)
    (b : Fin c.blocks) (i : Fin (c.dim b)) :
    Reads p c z (fun x P m => (slotRowValue c.key x P m c.rows[b][i]).getD 0)
      (compiledRow c c.rows[b][i]) := by
  refine Filter.Eventually.mono hz fun j hj => ?_
  have := compiledRow_correct c c.rows[b][i] (hc.2 b i) _ _ _ hj.2
  simp only [obsAt, this, Option.getD_some]
  rfl

theorem terminal_request (hc : c.Compilable) (b : Fin c.blocks) {i : ℕ}
    (hq : SlotRowQuery.terminal i ∈ c.rows[b]) :
    ∃ a t, (reqs c)[i]? = some (.terminal a t) := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc
  have hs := P552.realized_rows c x P m hx
  have hm : c.rows[b] ∈ c.rows := List.getElem_mem b.isLt
  obtain ⟨g, _, hg⟩ := List.mem_map.mp ((congrArg (c.rows[b] ∈ ·) hs).mp hm)
  rw [← hg, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hq
    unfold pieceRows at hk
    split at hk
    · rename_i r hr
      cases r <;> simp_all [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal]
    · simp at hk
  · obtain ⟨_, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨_, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨_, _, hq⟩ := List.mem_flatMap.mp hq
    simp at hq

/-- All rows are bounded at a normal point. -/
theorem rows_bounded (hc : c.Compilable) {bound C : ℕ} (hz : z ∈ stableChartEvent p c bound)
    (h1 : ∀ (α : IntVec c.key.schema.first.length) (γ : IntVec c.key.schema.chunks) (κ : ℤ),
      α ≠ 0 → ¬ ∀ᶠ j in atTop,
        (∑ i, α i * coordY p c z j i) + (∑ i, γ i * coordE p c z j i) + κ = 0)
    (h2 : ∀ (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      ¬ ∀ᶠ j in atTop, (∑ i, γ i * coordE p c z j i) + κ = 0)
    {y : IntVec c.key.schema.first.length} (hy : Normal p c z y)
    (h5 : ∀ b : Fin c.blocks, ∀ q ∈ c.rows[b],
      (∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) →
      ∃ n : ℤ, |n| ≤ C ∧ ValueAt p c z (fun x P m => (slotRowValue c.key x P m q).getD 0) y n)
    (b : Fin c.blocks) (i : Fin (c.dim b)) :
    |(compiledRow c c.rows[b][i]).eval y 0| ≤ ((10 + C : ℕ) : ℤ) := by
  have hmem : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem i.isLt
  have hread := compiled_reads hc hz b i
  have hval : ∀ {n : ℤ}, ValueAt p c z
      (fun x P m => (slotRowValue c.key x P m c.rows[b][i]).getD 0) y n →
      (compiledRow c c.rows[b][i]).eval y 0 = n := by
    rintro n ⟨e, he, hn⟩
    exact (reads_unique h1 h2 hread he y 0).trans hn
  have hcoord : c.rows[b][i].isRetainedCoordinate = true →
      ∃ k : Fin c.key.schema.first.length,
        c.key.schema.first[k] = P553.retainedKey c.rows[b][i] ∧
        (compiledRow c c.rows[b][i]).eval y 0 = y k := by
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
end assembly

theorem Gap7_plan (h1 : CriticalFK.P881.Gap1) (h2 : CriticalFK.P881.Gap2)
    (h3 : CriticalFK.P881.Gap3) (h4 : CriticalFK.P881.Gap4) (h5 : CriticalFK.P881.Gap5) :
    CriticalFK.P553.Gap7 := by
  intro Ω _ p B buffers _ hp
  obtain ⟨C, h5⟩ := h5 Ω p hp
  refine ⟨fun _ => 10 + C, fun k => ?_⟩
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
  obtain ⟨y, hy⟩ := exists_normal g3 (g4 g3)
  refine .of_forall fun _ b => ⟨y, 0, by simp; positivity, fun i => ?_⟩
  have hb := rows_bounded hc hz g1 g2 hy (g5 g3 (g4 g3) y hy) b i
  rw [← S12.compile_eval] at hb
  exact abs_le.mp hb

#print axioms exists_normal
#print axioms Gap7_plan

end CriticalFK.P881
