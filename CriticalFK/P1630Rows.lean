import CriticalFK.P1630Near
import CriticalFK.P876Plan
import CriticalFK.P881Defs

/-! P1630: from slot weights at ONE good sample to the units of all coordinates. The weights are those of P875 which
vanish in addition at the roots of ALL disks which a request names (`Root`): the root of a fresh disk which is kept
whole (`.start`) is not in `P875.Marked`, but the list of its rim starts there, and across a reversed ring interface
it would be counted twice. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1630
open I01 P875

section Code
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- The slot is the root of the disk of a caller which a request of the chart names. -/
def Root (n : ℕ) : Prop :=
  ∃ r ∈ mosaicRequests c.key.requests, ∃ d, mosaicCaller x r.address = some d ∧ d.disk.boundary[0]? = some n

/-- The finitely many slots at which the weights vanish. -/
def Taboo (n : ℕ) : Prop := Marked c.key.requests x P m c.key.marks n ∨ Root c x n

/-- Weights with equal sums on the two sides of every designated slice, zero at the slots with a role. -/
def even : Submodule ℤ Weight where
  carrier := {w | (∀ n, Taboo c x P m n → w n = 0) ∧ ∀ j < c.key.schema.chunks,
    ringCount c.key.requests x P m false j w = ringCount c.key.requests x P m true j w}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨fun n hn => by rw [Finsupp.add_apply, h₁ n hn, h₃ n hn, add_zero],
      fun j hj => by rw [map_add, map_add, h₂ j hj, h₄ j hj]⟩
  smul_mem' := by
    rintro t a ⟨h₁, h₂⟩
    exact ⟨fun n hn => by rw [Finsupp.smul_apply, h₁ n hn, smul_zero],
      fun j hj => by rw [map_smul, map_smul, h₂ j hj]⟩

/-- An even weight with count 1 at the coordinate and 0 at every other coordinate of at most the same rank. -/
def Straddles (family : Fin 4) : Prop :=
  ∀ i : Fin c.key.schema.first.length, P553.coordinateFamily c.key.schema.first[i] = family →
    ∃ w ∈ even c x P m, coordinateCount c x P m w i = 1 ∧ ∀ l : Fin c.key.schema.first.length, l ≠ i →
      birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
        coordinateCount c x P m w l = 0

/-- The row counts of even weights with values in one block and entries at most 4. -/
def Pieces : Set Weight :=
  {u | u ∈ even c x P m ∧ SinglePatch (rowsCount c x P m u) ∧ ∀ b, rowsCount c x P m u b ∈ intBox (c.dim b) 4}

/-- Every row count of an even weight is an integer combination of bounded row counts of one block. -/
def Local4 : Prop := ∀ w ∈ even c x P m, rowsCount c x P m w ∈ Submodule.span ℤ (rowsCount c x P m '' Pieces c x P m)

/-- One of the formulas in `F` gives the row at this sample, and its first part counts slots. -/
def RowsBy (F : Finset (P881.Expr c)) (kind : SlotRowQuery → Prop) : Prop :=
  ∀ (b : Fin c.blocks) (i : Fin (c.dim b)), kind c.rows[b][i] → ∃ e ∈ F,
    slotRowValue c.key x P m c.rows[b][i] =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) ∧
    ∀ w ∈ even c x P m, e.compile.first (coordinateCount c x P m w) = rowsCount c x P m w b i

/-- `P876.Uncut` with the larger set of excluded slots: every requested bridge has a detached slot `a` and a slot `b` of the
same side in front of the detached ones, counted equally by every ring slice and by every other coordinate of at
most the same rank. -/
def Uncut : Prop :=
  ∀ i : Fin c.key.schema.first.length, ∀ n p z e s j, c.key.schema.first[i] = .bridge n →
    (finiteMosaicPieces x P c.key.requests m)[n]? = some p → p.before = some z →
    p.events = [e] → e.step = .bridge s j → IsPeelEvent x.2.1 z e →
    ∃ a b u v, (z.frame.sideList s).length - j ≤ u ∧ (z.frame.sideList s)[u]? = some a ∧
      v < (z.frame.sideList s).length - j ∧ (z.frame.sideList s)[v]? = some b ∧
      ¬ Taboo c x P m a ∧ ¬ Taboo c x P m b ∧
      (∀ o, ∀ r < c.key.schema.chunks, ringCount c.key.requests x P m o r (Finsupp.single a 1) =
        ringCount c.key.requests x P m o r (Finsupp.single b 1)) ∧
      ∀ l : Fin c.key.schema.first.length, l ≠ i →
        birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
        keyCount c.key.requests x P m c.key.schema.first[l] (Finsupp.single a 1) =
          keyCount c.key.requests x P m c.key.schema.first[l] (Finsupp.single b 1)

end Code

theorem straddles_of_uncut (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hr : c.Realized x P m) (hu : Uncut c x P m) : Straddles c x P m 1 := by
  intro i hi
  obtain ⟨n, a₀, ε, hk, hq⟩ := P876.bridge_key hi
  obtain ⟨p, z, e, s, j, hp, hz, he, hs, hev⟩ := P876.bridge_piece hq hr.1.2.1
  obtain ⟨a, b, u, v, h1, h2, h3, h4, ha, hb, hring, hkey⟩ := hu i n p z e s j hk hp hz he hs hev
  refine ⟨Finsupp.single a 1 - Finsupp.single b 1, ⟨fun t ht => ?_, fun r hr => ?_⟩, ?_, fun l hl hrank => ?_⟩
  · have h5 : a ≠ t := fun h => ha (h ▸ ht)
    have h6 : b ≠ t := fun h => hb (h ▸ ht)
    simp [h5, h6]
  · rw [map_sub, map_sub, hring false r hr, hring true r hr, sub_self, sub_self]
  · change keyCount c.key.requests x P m c.key.schema.first[i] _ = 1
    rw [hk]
    simp only [keyCount, bridgeCount, hp, Option.bind_some, he, List.head?_cons, hs]
    exact P876.pair_count hev hs h1 h2 h3 h4
  · change keyCount c.key.requests x P m c.key.schema.first[l] _ = 0
    rw [map_sub, hkey l hl hrank, sub_self]

/-- No affine relation with a first part which is not zero, among the finitely many differences between a formula of
`F` and a compiled row, holds at this sample. -/
def Unrelated (c : FiniteChartCode) (F : Finset (P881.Expr c)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ e ∈ F, ∀ (b : Fin c.blocks) (i : Fin (c.dim b)),
    let r := ((compiledProgram c).row b i).compile
    e.compile.first - r.first ≠ 0 →
      (e.compile.first - r.first) (chartCoordinates c.key x P m).Y +
        (e.compile.discrepancy - r.discrepancy) (chartCoordinates c.key x P m).e + (e.compile.constant - r.constant) ≠ 0

/-- A formula which is right at an unrelated sample has the first part of the compiled row. -/
theorem first_of_value {c : FiniteChartCode} (hc : c.Compilable) {F : Finset (P881.Expr c)} {x : PalmSample} {P : ℝ}
    {m : MosaicMarks} (hx : c.Realized x P m) (hF : Unrelated c F x P m) {e : P881.Expr c} (he : e ∈ F)
    (b : Fin c.blocks) (i : Fin (c.dim b))
    (hv : slotRowValue c.key x P m c.rows[b][i] =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e)) :
    ((compiledProgram c).row b i).compile.first = e.compile.first := by
  have h1 := Option.some.inj ((compiledProgram_exact c hc x P m hx b i).symm.trans hv)
  change ((compiledProgram c).row b i).eval _ _ = _ at h1
  rw [← S12.compile_eval, ← S12.compile_eval, S12.IntegerRow.eval, S12.IntegerRow.eval] at h1
  by_contra hne
  refine hF e he b i (sub_ne_zero.2 fun h => hne h.symm) ?_
  simp only [LinearMap.sub_apply]
  linarith

/-- **One good sample gives every unit.** -/
theorem units_of_sample (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (hc : c.Compilable)
    (hx : c.Realized x P m) (F F' : Finset (P881.Expr c)) (h1 : Unrelated c F x P m) (h1' : Unrelated c F' x P m)
    (h2 : RowsBy c x P m F fun q => ∃ t, q = .terminal t)
    (h3 : RowsBy c x P m F' fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r)
    (h4 : Local4 c x P m) (hs : ∀ f : Fin 4, Straddles c x P m f) :
    ∀ i, Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (P553.boundedPatchVectors c fun _ => 4) := by
  have hc' : P876.Compilable c := (compilable_eq c).symm ▸ hc
  have hM : ∀ w ∈ even c x P m, (P876.program c).compile.M (coordinateCount c x P m w) = rowsCount c x P m w := by
    intro w hw
    funext b q
    have ret : c.rows[b][q].isRetainedCoordinate = true →
        (P876.program c).compile.M (coordinateCount c x P m w) b q = rowsCount c x P m w b q :=
      fun h => retained_count c x P m hc' b q h w
    have use : ∀ {G : Finset (P881.Expr c)}, Unrelated c G x P m → (∃ e ∈ G,
        slotRowValue c.key x P m c.rows[b][q] =
          some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) ∧
        ∀ w ∈ even c x P m, e.compile.first (coordinateCount c x P m w) = rowsCount c x P m w b q) →
        (P876.program c).compile.M (coordinateCount c x P m w) b q = rowsCount c x P m w b q := by
      rintro G hG ⟨e, he, hv, hw'⟩
      rw [program_eq, ← hw' w hw, ← first_of_value hc hx hG he b q hv]
      rfl
    cases hq : c.rows[b][q] with
    | outer _ | left _ | right _ => exact ret (by rw [hq]; rfl)
    | terminal t => exact use h1 (h2 b q ⟨t, hq⟩)
    | transport s t rev r => exact use h1' (h3 b q ⟨s, t, rev, r, .inl hq⟩)
    | threshold s t rev r => exact use h1' (h3 b q ⟨s, t, rev, r, .inr hq⟩)
  have he : P553.boundedPatchVectors c (fun _ => 4) = P876.patchVectors c fun _ => 4 := by
    unfold P553.boundedPatchVectors P876.patchVectors
    rw [program_eq]
  rw [he]
  refine units_of_order (fun l => birthRank c.key.requests x P m c.key.schema.first[l]) _ fun i => ?_
  obtain ⟨w, hw, h5, h6⟩ := hs _ i rfl
  exact ⟨_, counts_mem_span c (fun _ => 4) (even c x P m) _ _ hM h4 w hw, h5, h6⟩

/-- The integer lattice of a chart with all units splits over the blocks. -/
theorem split_of_units {c : FiniteChartCode} {β : ℕ → ℕ}
    (h : ∀ i, Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (P553.boundedPatchVectors c β)) :
    SplitImage (compiledProgram c).compile.M :=
  integral_product_splitting _ _ (P553.span_top_of_units _ h) fun _ hg => hg.1

end CriticalFK.P1630
#print axioms CriticalFK.P1630.units_of_sample
#print axioms CriticalFK.P1630.straddles_of_uncut
