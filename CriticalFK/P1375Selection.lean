import CriticalFK.P1375Approx

/-! P1375: a finite pool of primary cells with a chronological selector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1375
open I01

/-- At start select the whole caller. Otherwise select children detached at
or after the requested state. A jump at step `s` is still present in state
`s`, and is absent in state `s + 1`. The red root is not treated as a child. -/
def TerminalSelect (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (a : S12.Address) (t : MosaicTime) (b : S12.Address) : Prop :=
  if t = .start then
    ∃ c, mosaicCaller x a = some c ∧ finiteCaller x b = some c
  else
    ∃ s e c, requestStep x P (mosaicRequests h) m a t ≤ s ∧
      (mosaicTrace x a)[s]? = some e ∧ mosaicCaller x a = some c ∧
      finiteCaller x b = some (detachedCaller x.2.1 c e)

/-- The subfamily is allowed to vary with the finite-map index. -/
def selectedPool (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks)
    (a : S12.Address) (t : MosaicTime) (F : Finset S12.Address) (j : ℕ) :
    Finset S12.Address :=
  F.filter fun b => TerminalSelect (p.finite j ()) (p.scale j) h m a t b

def selectedCells (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks)
    (a : S12.Address) (t : MosaicTime) (F : Finset S12.Address) (j : ℕ) :
    Set ST1.Sphere := cellUnion p (selectedPool p h m a t F j) j

/-- The explicit start observes the entire caller, including a point disk
and the empty default for a missing caller. No validity premise is used. -/
theorem start_cell_eq (p : PrimaryData Unit) {h i : ℕ} {m : MosaicMarks}
    {a b : S12.Address} (hi : (mosaicRequests h)[i]? = some (.terminal a .start))
    (j : ℕ) (hc : mosaicCaller (p.finite j ()) a = finiteCaller (p.finite j ()) b) :
    P1179.observationCell p h m i j = finitePrimaryCell p () j b := by
  simp only [P1179.observationCell, P1179.pieces_get hi, Option.map_some,
    Option.getD_some, readMosaicPiece, requestStep, MosaicPiece.cell, mosaicState,
    MosaicRequest.address, hc]
  cases hb : finiteCaller (p.finite j ()) b <;> simp [finitePrimaryCell, hb]

/-- Each fixed primary address eventually stays on one side of the cut. -/
def SelectionStable (p : PrimaryData Unit) : Prop :=
  ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1179.EventuallyValid p h m →
    ∀ (i : ℕ) (a : S12.Address) (t : MosaicTime),
      (mosaicRequests h)[i]? = some (MosaicRequest.terminal a t) → ∀ b,
      (∀ᶠ j in atTop, TerminalSelect (p.finite j ()) (p.scale j) h m a t b) ∨
      (∀ᶠ j in atTop, ¬ TerminalSelect (p.finite j ()) (p.scale j) h m a t b)

/-- A fixed finite pool covers each survivor to arbitrary accuracy. Its
selected subfamily may still depend on `j`; this assertion has no temporal
stabilization or convergence of the primary cells in its conclusion. -/
def TerminalCover (p : PrimaryData Unit) : Prop :=
  ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1179.EventuallyValid p h m →
    ∀ (i : ℕ) (a : S12.Address) (t : MosaicTime),
      (mosaicRequests h)[i]? = some (MosaicRequest.terminal a t) →
      ∀ ε > 0, ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
        Near ε (P1179.observationCell p h m i j) (selectedCells p h m a t F j) ∧
        Near ε (selectedCells p h m a t F j) (P1179.observationCell p h m i j)

theorem finite_selection_stable {α : Type} [DecidableEq α]
    (Q : ℕ → α → Prop) [∀ j b, Decidable (Q j b)]
    (hQ : ∀ b, (∀ᶠ j in atTop, Q j b) ∨ (∀ᶠ j in atTop, ¬ Q j b))
    (F : Finset α) : ∃ G : Finset α, ∀ᶠ j in atTop, F.filter (Q j) = G := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Eventually.of_forall fun _ => rfl⟩
  | @insert b F hb ih =>
    obtain ⟨G, hG⟩ := ih
    rcases hQ b with h | h
    · refine ⟨insert b G, ?_⟩
      filter_upwards [hG, h] with j hj hq
      simp [Finset.filter_insert, hq, hj]
    · refine ⟨G, ?_⟩
      filter_upwards [hG, h] with j hj hq
      simp [Finset.filter_insert, hq, hj]

theorem approximable_of_selection {p : PrimaryData Unit}
    (hs : SelectionStable p) (hc : TerminalCover p) :
    ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1179.EventuallyValid p h m →
      ∀ i a t, (mosaicRequests h)[i]? = some (.terminal a t) →
        Approximable p (P1179.observationCell p h m i) := by
  intro h
  filter_upwards [hs h, hc h] with m hm hn
  intro hv i a t hi ε hε
  obtain ⟨F, hF⟩ := hn hv i a t hi ε hε
  obtain ⟨G, hG⟩ := finite_selection_stable
    (fun j b => TerminalSelect (p.finite j ()) (p.scale j) h m a t b)
    (hm hv i a t hi) F
  refine ⟨G, ?_⟩
  filter_upwards [hF, hG] with j hj hg
  simpa only [selectedCells, selectedPool, hg] using hj

theorem terminal_cauchy_of_selection (p : PrimaryData Unit)
    (hw : ∀ a, SetCauchy (fun j => finitePrimaryCell p () j a))
    (hs : SelectionStable p) (hc : TerminalCover p) : P1179.CaseCauchy p 2 :=
  terminal_cauchy_outline p hw (approximable_of_selection hs hc)

end CriticalFK.P1375
#print axioms CriticalFK.P1375.terminal_cauchy_of_selection
#print axioms CriticalFK.P1375.start_cell_eq
