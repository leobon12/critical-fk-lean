import CriticalFK.P469CellPresent
import CriticalFK.P469PerimeterLaw

/-! P768, part 2: on one sample the disks in the beads match the jumps, assuming only that every bead holds its disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P768
open S07 P469

theorem cell_of_lens {s : IGBlueprint.Side} {x : S44.Duo} {σ : List ℕ} (hG : CellsPresent x)
    (hσ : σ ≠ []) {p : ℝ × (ℝ × ℝ)} (hp : S44.nestLens s x σ = some p) : (S44.cell s x σ).isSome := by
  refine hG s σ hσ ?_
  cases hb : S44.bead s x σ with
  | none => simp [S44.nestLens, hσ, hb] at hp
  | some v => rfl

/-- `P469.matchedJumps_of_nest` with the weaker hypothesis `CellsPresent`. -/
theorem matched_of_cells {d : S05.MarkedD} {b : CriticalBranch} {x : S44.Duo}
    (hC : (∀ s σ, (S44.cell s x σ).isSome → ∃! j, S44.IsChildOf d b s x σ j) ∧
      ∀ j, (b.exploration.offspring j).isSome →
        ∃! p : IGBlueprint.Side × List ℕ, S44.IsChildOf d b p.1 x p.2 j)
    (hN : ∀ s, S42.Fills (S44.nestLens s x) ∧ S42.Shrinks (S44.nestLens s x) ∧
      S42.Traces (S44.nestLens s x) (S42.trunkPath (branchPath b) (S44.side7 s)))
    (hG : CellsPresent x)
    (hL : ∀ s σ j ch, S44.IsChildOf d b s x σ j → b.exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) σ ∧
      ch.perimeter = (S44.cellLens s (S44.nestLens s x) σ).1 +
        (S44.cellLens s (S44.nestLens s x) σ).2)
    (hlife : ∀ s, (branchPath b).1 = ENNReal.ofReal (2 / Real.pi * (S44.trunkLen s x).toReal))
    (hreg : CornerRegular (branchPath b)) : MatchedJumps b := by
  constructor
  · intro j ch hch
    obtain ⟨⟨s, σ⟩, hs, -⟩ := hC.2 j (by simp [hch])
    obtain ⟨ht, hp⟩ := hL s σ j ch hs hch
    exact ⟨S44.side7 s, child_is_jump hs hch (hN s).1 (hN s).2.2 hreg ht hp⟩
  · rintro ⟨t, a⟩ hj
    let s := S44.ofSide7 a
    have hs : S44.side7 s = a := by cases a <;> rfl
    have h0 : S44.nestLens s x [] = some
        (0, ((S41.len 2 s x.1).toReal, (S44.trunkLen s x).toReal)) := by
      simp only [S44.nestLens, ite_true]
    obtain ⟨σ, p, hσ, hp, ht⟩ := corner_jump_is_discovery h0 (hN s).1 (hN s).2.1
      (hN s).2.2 (hlife s) (hs ▸ hj)
    obtain ⟨j, hc, -⟩ := hC.1 s σ (cell_of_lens hG hσ hp)
    have hc' := hc
    obtain ⟨v, ch, hv, hch, -, -⟩ := hc'
    have htime : ch.time = t := by
      apply NNReal.coe_injective
      exact (hL s σ j ch hc hch).1.trans ht
    have hside : ch.side = toBool a := by
      rw [child_side hc hch, ← S44.toBool_side7 s, hs]
    refine ⟨j, ⟨ch, hch, htime, hside⟩, ?_⟩
    rintro k ⟨ch', hk, hkt, hks⟩
    exact child_time_side_injective hC (fun s => (hN s).1) (fun s => (hN s).2.2)
      (fun s σ j ch hc hch => (hL s σ j ch hc hch).1)
      hk hch (hkt.trans htime.symm) (hks.trans hside.symm)

/-- The trunk has the same length on both sides. -/
theorem trunk_same {x : S44.Duo} {v : CornerPath} (h : FitsNests (duoNests x) v) (s : IGBlueprint.Side) :
    (S44.trunkLen s x).toReal = (S44.trunkLen .left x).toReal := by
  obtain ⟨a, T, h0, -⟩ := h
  have k : ∀ s : S07.Side, (S44.trunkLen (S44.ofSide7 s) x).toReal = T := fun s =>
    congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Option.some.inj
      ((show duoNests x s [] = some (0, ((S41.len 2 (S44.ofSide7 s) x.1).toReal,
        (S44.trunkLen (S44.ofSide7 s) x).toReal)) from rfl).symm.trans (h0 s)))
  cases s
  exacts [rfl, (k .left).trans (k .right).symm]

end CriticalFK.P768

#print axioms CriticalFK.P768.matched_of_cells
