import CriticalFK.P495Plan

/-! P744: measurable selection of a round placement (Gap3 of the plan P495).
The choice is made once at each discrete core, with the corner marks, and transported
to all marks over that core: no field of a placement and no test reads the marks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P744
open S48 S09 S08 ST3 P495

/-- The countable discrete data under a marked finite map. -/
abbrev Core := Σ n : ℕ+, Σ c : ST1.F n,
  ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool

def core (x : FiniteMarked) : Core := ⟨x.1.1, x.1.2.1, x.2⟩

def anchor (u : Core) : FiniteMarked := ⟨⟨u.1, u.2.1, ST1.cornerMarks _⟩, u.2.2⟩

theorem core_fiber_measurable (u : Core) : MeasurableSet {x | core x = u} := by
  let _ : MeasurableSpace Core := ⊤
  have : Nonempty Core := ⟨u⟩
  have h : Measurable core := P191.measurable_of_code core fun _ _ _ _ _ _ => rfl
  exact h (MeasurableSpace.measurableSet_top (s := {u}))

/-- Placements do not read the marks. -/
def move (x : FiniteMarked) {side : Bool} (p : RoundPlacement (anchor (core x)) side) :
    RoundPlacement x side where
  place := p.place
  tour := p.tour
  placed := p.placed
  rim := p.rim
  blue := p.blue

def movePair (x : FiniteMarked)
    (p : RoundPlacement (anchor (core x)) false × RoundPlacement (anchor (core x)) true) :
    RoundPlacement x false × RoundPlacement x true := (move x p.1, move x p.2)

theorem move_test (x : FiniteMarked)
    (p : RoundPlacement (anchor (core x)) false × RoundPlacement (anchor (core x)) true)
    {L : ST2.State × Loop → ℝ} {ε : ℝ} {r : CutRecord} (h : roundFullTest p L ε r) :
    roundFullTest (movePair x p) L ε r := h

/-- One countably valued choice at a fixed finite map. -/
theorem choice_at (x : FiniteMarked) {L : ST2.State × Loop → ℝ} (hL : Measurable L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CutRecord → Option (RoundPlacement x false × RoundPlacement x true),
      (range f).Countable ∧ (∀ S : Set _, MeasurableSet (f ⁻¹' S)) ∧
      (∀ r p, f r = some p → roundFullTest p L ε r) ∧
      ∀ r, RecordGood r → PlanLengths L r →
        (∃ G₀ G₁ η₀ η₁, Seamed (ε / 8) x r G₀ G₁ η₀ η₁) → (f r).isSome = true := by
  obtain ⟨D, hD, hc⟩ := round_candidate_family x
  have : Countable D := hD.to_subtype
  let _ : MeasurableSpace (Option D) := ⊤
  obtain ⟨g, hg, hn, hs⟩ := countable_measurable_choice (Ω := CutRecord) (I := D)
    (P := fun r p => roundFullTest p.val L ε r)
    fun p => roundFullTest_measurable p.val hL ε
  refine ⟨fun r => (g r).map Subtype.val, ?_, ?_, ?_, ?_⟩
  · refine (countable_range (Option.map (Subtype.val : D → _))).mono ?_
    rintro _ ⟨r, rfl⟩
    exact mem_range_self (g r)
  · intro S
    exact hg (MeasurableSpace.measurableSet_top (s := Option.map Subtype.val ⁻¹' S))
  · intro r p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hs r q hq
  · intro r hr hl hex
    obtain ⟨p, hp, ht⟩ := hc r L hr hl ε hε hex
    simp only [Option.isSome_map]
    rw [Option.isSome_iff_ne_none]
    exact fun h => (hn r).1 h ⟨⟨p, hp⟩, ht⟩

theorem Gap3_of : CriticalFK.P495.Gap3 := by
  intro L hL ε hε
  choose f hcount hmeas hsucc hcov using fun u : Core => choice_at (anchor u) hL hε
  refine ⟨{
    pick := fun x r => (f (core x) r).map (movePair x)
    countable := ?_
    fibers := ?_
    success := ?_
    covers := ?_
    event_measurable := ?_
    marks_event := ?_ }⟩
  · intro x
    refine ((hcount (core x)).image (Option.map (movePair x))).mono ?_
    rintro _ ⟨r, rfl⟩
    exact mem_image_of_mem _ (mem_range_self r)
  · intro x p
    exact hmeas (core x) (Option.map (movePair x) ⁻¹' {p})
  · intro x r p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact move_test x q (hsucc _ r q hq)
  · intro x r hr hl hex
    obtain ⟨G₀, G₁, η₀, η₁, h⟩ := hex
    simp only [Option.isSome_map]
    exact hcov (core x) r hr hl ⟨G₀, G₁, η₀, η₁, h.remark (ST1.cornerMarks _)⟩
  · have he : {q : FiniteMarked × CutRecord |
        ((f (core q.1) q.2).map (movePair q.1)).isSome = true} =
        ⋃ u : Core, {x | core x = u} ×ˢ (f u ⁻¹' {o | o.isSome = true}) := by
      ext ⟨x, r⟩
      simp only [mem_ofPred_eq, Option.isSome_map, mem_iUnion, mem_prod, mem_preimage]
      constructor
      · exact fun h => ⟨core x, rfl, h⟩
      · rintro ⟨_, rfl, h⟩
        exact h
    rw [he]
    exact MeasurableSet.iUnion fun u => (core_fiber_measurable u).prod (hmeas u _)
  · intro x p r
    simp only [Option.isSome_map]
    rfl

#print axioms Gap3_of
end CriticalFK.P744
