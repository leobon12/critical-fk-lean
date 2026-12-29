import CriticalFK.P463Transport
import CriticalFK.P38PointBranch

/-! The revealed layer at a random time is Borel, for random good marks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P975
open P463 S44

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℂ × ℂ} {g : Ω → S05.Geometry}
  {T : Ω → ℝ≥0}

theorem hits_explored (H : Rand X g) (hT : Measurable T) :
    Hits fun ω => (exploredSet (X ω).1 (X ω).2 (g ω) (T ω) : Set ℂ) :=
  ((hits_const _).union fun _ hO => hit_piece H.trace_cont H.trace_meas (A := fun _ => 0)
    (B := T) measurable_const hT hO).closure

theorem layer_at (H : Rand X g) (hT : Measurable T) :
    Measurable fun ω =>
      (⟨exploredSet (X ω).1 (X ω).2 (g ω) (T ω), fun _ => 0⟩ : S10.Layer) :=
  P212.measurable_layer_of (hits_explored H hT) fun _ => measurable_const

theorem side_at (H : Rand X g) (hT : Measurable T) {U : Ω → Window} (hU : Measurable U)
    (i : Bool) :
    MeasurableSet {ω | CompletedSide (X ω).1 (X ω).2 (g ω) (T ω) (U ω) i} := by
  let a : ℕ → Ω → ℝ≥0 := fun j ω => (P106.ends j (g ω)).1
  let b : ℕ → Ω → ℝ≥0 := fun j ω => (P106.ends j (g ω)).2
  have hb : ∀ j, Measurable (b j) := fun j => ((P106.ends_meas j).comp H.mg).snd
  have ha : ∀ j, Measurable (a j) := fun j => ((P106.ends_meas j).comp H.mg).fst
  let D : ℕ → Ω → ℝ := fun j ω =>
    (g ω).driver ((a j ω + b j ω) / 2) - (g ω).force ((a j ω + b j ω) / 2)
  have hD : ∀ j, Measurable (D j) := fun j => by
    have hm : Measurable fun ω => (a j ω + b j ω) / 2 := ((ha j).add (hb j)).div_const 2
    exact (path_at (T := fun ω => (g ω).driver) (fun ω => (H.steady ω).2.2.1)
      (fun t => (P106.measurable_driver t).comp H.mg) hm).sub
      (path_at (T := fun ω => (g ω).force) (fun ω => (H.steady ω).2.2.2)
        (fun t => (P106.measurable_force t).comp H.mg) hm)
  have e : {ω | CompletedSide (X ω).1 (X ω).2 (g ω) (T ω) (U ω) i} =
      ⋃ j, ({ω | P106.has j (g ω)} ∩ {ω | b j ω ≤ T ω} ∩
      {ω | frontier (points (U ω)) =
        S05.parentTrace (S07.geometricMarks (X ω).1 (X ω).2) (g ω) '' Icc (a j ω) (b j ω)} ∩
      {ω | i = true ↔ D j ω < 0}) := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, CompletedSide, P106.exc_iff]
    constructor
    · rintro ⟨j, _, _, ⟨h1, rfl, rfl⟩, h2, h3, h4⟩
      exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, by rw [h4, decide_eq_true_iff]⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨j, _, _, ⟨h1, rfl, rfl⟩, h2, h3,
        by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun j => (((H.mg (P106.has_meas j)).inter
    (measurableSet_le (hb j) hT)).inter ?_).inter
    ((MeasurableSet.const _).iff (measurableSet_lt (hD j) measurable_const))
  exact (hits_frontier hU).eq
    (fun O hO => hit_piece H.trace_cont H.trace_meas (ha j) (hb j) hO)
    (fun _ => isClosed_frontier)
    fun ω => (isCompact_Icc.image (H.trace_cont ω)).isClosed

/-- The revealed layer at a random time. -/
theorem revealed_at (H : Rand X g) (hT : Measurable T) {c : Ω → ℝ} (hc : Measurable c) :
    Measurable fun ω => revealedLayer (c ω) (X ω).1 (X ω).2 (g ω) (T ω) := by
  refine P212.measurable_layer_of (hits_explored H hT) fun n => ?_
  have hU : Measurable fun ω =>
      S10.cell dWin ⟨exploredSet (X ω).1 (X ω).2 (g ω) (T ω), fun _ => 0⟩ n :=
    cell_meas dWin (layer_at H hT) n
  exact Measurable.ite (side_at H hT hU true) (hc.sub_const _)
    (Measurable.ite (side_at H hT hU false) (hc.add_const _) hc)

end CriticalFK.P975
