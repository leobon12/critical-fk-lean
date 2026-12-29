import CriticalFK.P875Counts
import CriticalFK.P875Units
import CriticalFK.P875Measurable
import CriticalFK.P875Install
import CriticalFK.P553Plan

/-! P875: compiled plan for the CORRECTED first gap. All four coordinate families are proved
together (`generation_plan`): the unit of an outer chunk needs those of all later coordinates.
The present `P553.Gap1` is false; `Gap1_of_installed` returns to the
old name as soon as the corrected interface stands in I01. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P875
open I01

/-- `Q c x P m` fails with vanishing mass at large sizes on the retained samples of every
compilable corrected chart. Not "almost surely for all large sizes": along a slowly growing
scale rare local failures may recur for ever. The outer measure is meant, so no measurability
is claimed. -/
def InMass {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere)
    (Q : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop) : Prop :=
  ∀ k, P876.Compilable (chartIndex k).1 → Tendsto (fun j => (p.law.prod mosaicMarkLaw)
    {z | z ∈ samples p buffers k ∧
      ¬ Q (chartIndex k).1 (p.finite j z.1) (p.scale j) z.2}) atTop (𝓝 0)

theorem InMass.and {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {B : ℕ}
    {buffers : S12.PrivateBuffers B ST1.Sphere}
    {Q R : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop}
    (hQ : InMass p buffers Q) (hR : InMass p buffers R) :
    InMass p buffers fun c x P m => Q c x P m ∧ R c x P m := by
  intro k hc
  have h := (hQ k hc).add (hR k hc)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun j => ?_
  refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  rcases not_and_or.mp hz.2 with h | h
  · exact .inl ⟨hz.1, h⟩
  · exact .inr ⟨hz.1, h⟩

/-- On a chart of positive mass one finite sample has the property. -/
theorem InMass.exists {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) {B : ℕ} {buffers : S12.PrivateBuffers B ST1.Sphere}
    {Q : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop}
    (hQ : InMass p buffers Q) (k : ℕ) (hk : P876.law p buffers k ≠ 0) :
    ∃ x P m, Q (chartIndex k).1 x P m := by
  obtain ⟨hc, h0⟩ := samples_ne_zero p hp buffers k hk
  by_contra hn
  push Not at hn
  have h := hQ k hc
  have he : ∀ j, {z : Ω × MosaicMarks | z ∈ samples p buffers k ∧
      ¬ Q (chartIndex k).1 (p.finite j z.1) (p.scale j) z.2} = samples p buffers k :=
    fun j => Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, hn _ _ _⟩⟩
  simp only [he] at h
  exact h0 (tendsto_nhds_unique tendsto_const_nhds h)

/-- A statement about all separated buffers and all marked extractions. -/
def Eventually (Q : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    IsMarkedPrimaryExtraction p → InMass p buffers Q

/-- One balanced weight with count 1 at the coordinate and count 0 at every other
coordinate of the same or a smaller birth rank. Later coordinates are not restricted. -/
def StraddlesAt (family : Fin 4) (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : Prop :=
  ∀ i : Fin c.key.schema.first.length, P553.coordinateFamily c.key.schema.first[i] = family →
    ∃ w ∈ balanced c x P m, coordinateCount c x P m w i = 1 ∧
      ∀ l : Fin c.key.schema.first.length, l ≠ i →
        birthRank c.key.requests x P m c.key.schema.first[l] ≤
          birthRank c.key.requests x P m c.key.schema.first[i] →
        coordinateCount c x P m w l = 0

/-- Matrix rows of one kind of query are given by slot counts. -/
def RowsAt (kind : SlotRowQuery → Prop) (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : Prop :=
  ∀ w ∈ balanced c x P m, ∀ b, ∀ i : Fin (c.dim b), kind c.rows[b][i] →
    (P876.program c).compile.M (coordinateCount c x P m w) b i = rowsCount c x P m w b i

/-- Every row count is an integer combination of bounded row counts of one patch. -/
def LocalAt (β : ℕ → ℕ) (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ w ∈ balanced c x P m, rowsCount c x P m w ∈
    Submodule.span ℤ (rowsCount c x P m '' {u | u ∈ balanced c x P m ∧
      SinglePatch (rowsCount c x P m u) ∧
      ∀ b, rowsCount c x P m u b ∈ intBox (c.dim b) (β ((P876.program c).complexity b))})

/-- Terminal rows: the matrix row, applied to the coordinate counts of a weight, is the weight on
the boundary of the terminal disk. Telescope boundaries through the pieces of the caller
(`S08.bridgeSlots`, `S08.faceSlots`; `P875.bridge_left` in P875Core): this gives an affine formula
from a finite set depending on the code only, right at the realization. Outside of vanishing mass
no nonzero form in the first coordinates of this finite set is small, so the formula has the first part of the
compiled row (`P875.row_unique`, `P879.exists_expression`). -/
def Gap1 : Prop := Eventually (RowsAt fun q => ∃ t, q = .terminal t)

/-- Transport and threshold rows (one reading): `P875.branchCount`. Same method as for terminals,
for the position of the matched slot in the two full side lists. A bridge has consumer position 0,
so only its source side is counted. Roots of birth rims are `P875.Marked`, because the reversed inner
ring list starts with the root (`S03.ringBase`, `I01.faceBase`). Use `P876.interface` and
`I01.sideLabels`. -/
def Gap2 : Prop := Eventually (RowsAt fun q =>
  ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r)

/-- Locality (paper p.117). No matrix. With the corrected bridge position a slot is counted only by
rows of pieces which contain it. Neighbouring slots on one side, and near slots on the two sides of one
ring slice, have close places (flag mesh, `RingMesh`); pieces of two patches lie in disjoint
buffers (`RetainedChart`), so near slots never meet two patches. Split a balanced
weight into pairs across a ring and differences of neighbours; each has rows of absolute
value at most 4. -/
def Gap3 : Prop := ∃ β : ℕ → ℕ, Eventually (LocalAt β)

/-- Outer chunks. Weight 1 on an unmarked outer and on an unmarked inner slot of the SAME slice; both
are new at this ring, so no other coordinate of at most its rank sees them. Needed: with high
probability a retained slice has many slots on both sides (positive limiting size; geometric runs).
Use `P875.sliceLabels`, `I01.RingPanel.interface`, `S08.faceSlots`. -/
def Gap4 : Prop := Eventually (StraddlesAt 0)

/-- Bridges. Weight 1 on the last detached unmarked slot and -1 on the first surviving one beyond the
paired slot. With high probability both have one creator and no source, target or root lies between
them, so coordinates of at most this rank see both or none (Lévy jump counting, P163).
Use `P875.bridge_left`, `P875.paired_distance` (P875Core). -/
def Gap5 : Prop := Eventually (StraddlesAt 1)

/-- Fresh marks (paper p.117). For a target: one pair around it. For a source: a pair around it, and
the same pair around every target of the SAME birth, because targets are counted from the source.
Sources and targets are apart and interior to one creator with high probability
(`I01.birthMarkValue`, `I01.freshCaller`, uniform seeds). -/
def Gap6 : Prop := Eventually (StraddlesAt 2)

/-- Sweep endpoints. Weight 1 on an unmarked slot which the sweep creates by an undesignated face
and which is still on the chosen side at its end. It is on no earlier rim and not on the other
side. Existence with high probability: the end value is strictly above the last minimum, by
reversal of the Cauchy path, also at designated jumps. One lemma for both sides. -/
def Gap7 : Prop := Eventually (StraddlesAt 3)

/-- One good realization of a compilable code gives every unit. -/
theorem units_of_sample (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hc : P876.Compilable c) (β : ℕ → ℕ)
    (g1 : RowsAt (fun q => ∃ t, q = .terminal t) c x P m)
    (g2 : RowsAt (fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) c x P m)
    (g3 : LocalAt β c x P m)
    (g4 : StraddlesAt 0 c x P m) (g5 : StraddlesAt 1 c x P m)
    (g6 : StraddlesAt 2 c x P m) (g7 : StraddlesAt 3 c x P m) :
    ∀ i, Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (P876.patchVectors c β) := by
  have hM : ∀ w ∈ balanced c x P m, (P876.program c).compile.M (coordinateCount c x P m w) =
      rowsCount c x P m w := by
    intro w hw
    funext b q
    cases hq : c.rows[b][q] with
    | outer _ | left _ | right _ => exact retained_count _ _ _ _ hc b q (by rw [hq]; rfl) w
    | terminal t => exact g1 w hw b q ⟨t, hq⟩
    | transport s t rev r => exact g2 w hw b q ⟨s, t, rev, r, .inl hq⟩
    | threshold s t rev r => exact g2 w hw b q ⟨s, t, rev, r, .inr hq⟩
  refine units_of_order (fun l => birthRank c.key.requests x P m c.key.schema.first[l]) _
    fun i => ?_
  have hf : ∀ f : Fin 4, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by decide
  have hs : ∃ f, StraddlesAt f c x P m ∧ P553.coordinateFamily c.key.schema.first[i] = f := by
    rcases hf (P553.coordinateFamily c.key.schema.first[i]) with h | h | h | h
    · exact ⟨0, g4, h⟩
    · exact ⟨1, g5, h⟩
    · exact ⟨2, g6, h⟩
    · exact ⟨3, g7, h⟩
  obtain ⟨f, g, h⟩ := hs
  obtain ⟨w, hw, h1, h0⟩ := g i h
  exact ⟨_, counts_mem_span _ β _ _ _ hM g3 w hw, h1, h0⟩

/-- All four corrected families. -/
theorem generation_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (family : Fin 4) : P876.Generation_repaired family := by
  intro Ω _ p B buffers hb hp
  obtain ⟨β, h3⟩ := h3
  refine ⟨β, fun k => ?_⟩
  by_cases hk : P876.law p buffers k = 0
  · rw [hk]; simp
  have hc : P876.Compilable (chartIndex k).1 := by
    by_contra hn
    exact hk (ite_eq_right hn)
  obtain ⟨x, P, m, g1, g2, g3, g4, g5, g6, g7⟩ :=
    ((h1 Ω p B buffers hb hp).and ((h2 Ω p B buffers hb hp).and ((h3 Ω p B buffers hb hp).and
      ((h4 Ω p B buffers hb hp).and ((h5 Ω p B buffers hb hp).and
        ((h6 Ω p B buffers hb hp).and (h7 Ω p B buffers hb hp))))))).exists hp k hk
  exact .of_forall fun _ i _ => units_of_sample _ x P m hc β g1 g2 g3 g4 g5 g6 g7 i

/-- The corrected target of this task. -/
theorem Gap1_repaired_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) : P876.Generation_repaired 0 :=
  generation_plan h1 h2 h3 h4 h5 h6 h7 0

/-- The old name. -/
theorem Gap1_of_installed (hI : Installed) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : P553.Gap1 :=
  generation_installed hI 0 (Gap1_repaired_plan h1 h2 h3 h4 h5 h6 h7)

#print axioms generation_plan
#print axioms Gap1_repaired_plan
#print axioms Gap1_of_installed

end CriticalFK.P875
