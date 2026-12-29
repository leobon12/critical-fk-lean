import CriticalFK.P880Counts

/-! P880: separate physical selection, terminal accounting, and transport
accounting. All three use the fixed occurrence counts of P880Counts. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P880

/-- Select a nonendpoint occurrence on a designated inner side in a finite
realization along the supported chart. Use the stable chart event, inner/outer
chunk counting, and the endpoint list `distinguishedSlots` in P880Counts.
Its size is bounded for a fixed chart; a positive chunk has arbitrarily many
inner slots. Distinct chunks have disjoint side occurrences. Count each slot
at most once in a boundary/prefix, twice in a difference, to bound rowCount.
No compiled coefficients occur in the conclusion. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    I01.IsMarkedPrimaryExtraction p → ∀ k,
      ∀ᵐ z ∂I01.compiledChartLaw p buffers k,
        let c := (I01.chartIndex k).1
        ∀ b a, a ∈ c.localChunks b → ∃ n s,
          c.Realized (p.finite n z.1) (p.scale n) z.2 ∧
          RegularSlot c (p.finite n z.1) (p.scale n) z.2 s ∧
          atomE c (p.finite n z.1) (p.scale n) z.2 s = Pi.single a 1 ∧
          ∀ i : Fin (c.dim b),
            |rowCount c (p.finite n z.1) (p.scale n) z.2 s c.rows[b][i]| ≤ 2

/-- Homogeneous terminal-size accounting for a regular occurrence. Prove the
weighted perimeter identity by tracing the terminal's ancestors through the
actual S08.bridgeSlots/faceSlots updates and the sweep endpoint differences.
All macro distinguished occurrences have weight zero by RegularSlot; weights
at internal ordinary steps telescope. Use compiledRow_unique to identify the
semantic affine expression. P880Counts fixes both sides independently of this
identity. This gap uses neither slot selection nor transport accounting. -/
def Gap2 : Prop :=
  ∀ (c : I01.FiniteChartCode), c.Compilable →
    ∀ (x : I01.PalmSample) (P : ℝ) (m : I01.MosaicMarks), c.Realized x P m →
      ∀ s, RegularSlot c x P m s → ∀ b (i : Fin (c.dim b)) t,
        c.rows[b][i] = .terminal t →
          rowVariation c x P m s (.terminal t) = rowCount c x P m s (.terminal t)

/-- Homogeneous fixed-lift transport accounting for a regular occurrence.
Follow equal physical occurrence labels through the source/consumer origin
lists; unchanged prefixes cancel. `portBase` deliberately precedes filtering
fresh labels, preserving the indices in chartInterface. Handle reversal and
closed branch ends using branchPairs and distinguishedSlots; thresholds have
the identical reader. Identify the row via compiledRow_unique. This does not
assume terminal accounting or existence of a selectable inner atom. -/
def Gap3 : Prop :=
  ∀ (c : I01.FiniteChartCode), c.Compilable →
    ∀ (x : I01.PalmSample) (P : ℝ) (m : I01.MosaicMarks), c.Realized x P m →
      ∀ s, RegularSlot c x P m s → ∀ b (i : Fin (c.dim b)) source consumer rev r,
        (c.rows[b][i] = .transport source consumer rev r ∨
          c.rows[b][i] = .threshold source consumer rev r) →
          rowVariation c x P m s (.transport source consumer rev r) =
            rowCount c x P m s (.transport source consumer rev r)

theorem all_row_variations (h2 : Gap2) (h3 : Gap3)
    (c : I01.FiniteChartCode) (hc : c.Compilable)
    (x : I01.PalmSample) (P : ℝ) (m : I01.MosaicMarks) (hx : c.Realized x P m)
    (s : ℕ) (hs : RegularSlot c x P m s) (b : Fin c.blocks) (i : Fin (c.dim b)) :
    rowVariation c x P m s c.rows[b][i] = rowCount c x P m s c.rows[b][i] := by
  cases hq : c.rows[b][i] with
  | outer j =>
      simpa only [hq] using retained_variation c hc b i (by rw [hq]; rfl) x P m s
  | left j =>
      simpa only [hq] using retained_variation c hc b i (by rw [hq]; rfl) x P m s
  | right j =>
      simpa only [hq] using retained_variation c hc b i (by rw [hq]; rfl) x P m s
  | terminal t => exact h2 c hc x P m hx s hs b i t hq
  | transport source consumer rev r =>
      exact h3 c hc x P m hx s hs b i source consumer rev r (Or.inl hq)
  | threshold source consumer rev r =>
      exact h3 c hc x P m hx s hs b i source consumer rev r (Or.inr hq)

theorem Gap6_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P553.Gap6 := by
  apply Gap6_of_variations
  intro Ω _ p B buffers hb hp
  refine ⟨fun _ => 2, fun k => ?_⟩
  by_cases hc : (I01.chartIndex k).1.Compilable
  · filter_upwards [h1 Ω p B buffers hb hp k] with z hz
    intro b a
    dsimp only
    intro ha
    obtain ⟨n, s, hx, hs, he, hbound⟩ := hz b a ha
    refine ⟨atomY _ (p.finite n z.1) (p.scale n) z.2 s, ?_⟩
    intro i
    have hr := all_row_variations h2 h3 _ hc _ _ _ hx s hs b i
    unfold rowVariation at hr
    rw [he] at hr
    change -(2 : ℤ) ≤ _ ∧ _ ≤ 2
    change -(2 : ℤ) ≤ (I01.compiledRow _ _).compile.first _ +
      (I01.compiledRow _ _).compile.discrepancy (Pi.single a 1) ∧
      (I01.compiledRow _ _).compile.first _ +
      (I01.compiledRow _ _).compile.discrepancy (Pi.single a 1) ≤ 2
    rw [hr]
    exact abs_le.mp (hbound i)
  · simp [I01.compiledChartLaw, hc]

#print axioms all_row_variations
#print axioms Gap6_plan

end CriticalFK.P880
