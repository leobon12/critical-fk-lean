import CriticalFK.P461Ae
import CriticalFK.P461End
import CriticalFK.P461Piece

/-! P461, part 19: every loop which the trunk meets lies in a piece of the trunk; the statement on the end of a loop holds almost surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal
open IGBlueprint (HField pt pole half Side Sph Curve IsComp halfChord dWin)
open MoT (Piece IsPiece walls rayCurve RawChain CutData)
namespace CriticalFK.P461
open S05 S44

theorem sign_opp (s : Side) : (s.sign : ℝ) = -s.opp.sign := by cases s <;> simp [Side.sign, Side.opp]

/-- **The piece of a loop.** -/
theorem exists_piece {h : HField} (G : Good h) (hS : S41.GoodShape (line h)) {n : ℕ} (hn : Met h n) :
    ∃ (s : Side) (p : Piece), IsPiece half (walls (MoT.sideOf s) fun _ => line h) p ∧ pt '' filling h n ⊆ p.U := by
  obtain ⟨hs, hh, -, -, hcut⟩ := hS
  obtain ⟨⟨d, hd⟩, hall⟩ := hcut h
  have hA := hall d hd
  obtain ⟨z0, hz0⟩ := (G.jor n hn).isConnected.nonempty
  have hoff : pt '' filling h n ⊆ half \ (line h).trace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem pt (G.pos n hn (subset_closure hz)), fun ht => ?_⟩
    obtain ⟨v, hv⟩ := trace_cases hs hh ht
    exact G.off n hn v (hv ▸ hz)
  have hU : IsComp (half \ (line h).trace) (connectedComponentIn (half \ (line h).trace) (pt z0)) :=
    ⟨pt z0, hoff (mem_image_of_mem pt hz0), rfl⟩
  obtain ⟨⟨s, m⟩, ⟨ho, hi, hpU⟩, -⟩ := hA 0 0 h (fun _ => line h) rfl _ hU
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 ho
  obtain ⟨l, h', c, hr, hp, -⟩ := (hd s).1 m l' g hg
  rw [hi] at hr
  have hc : c = fun _ => line h := by
    have h1 : (some ((0 : ℝ), h, fun _ : Fin 1 => line h)) = some (l, h', c) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact h1.2.2.symm
  subst hc
  refine ⟨s, _, hp, ?_⟩
  rw [hpU]
  exact ((G.jor n hn).isConnected.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem pt hz0) hoff

/-- **The end of every loop** is as in `LoopEnd`, almost surely. -/
theorem ae_loopEnd (h1 : Q13_trunk) (h2 : Q13_loops) (h3 : Q13_meet) : ∀ᵐ h ∂zeroLaw, LoopEnd h := by
  filter_upwards [ae_good h1 h2 h3, h1.2.2.2, h3] with h G hS hm n hn s hs ε hε
  obtain ⟨e, p, hp, hU⟩ := exists_piece G hS.1 hn
  have ht := hm.2.1 n hn e p hp hU
  obtain ⟨u, C⟩ := chrt_of_piece hS.1.1 hS.1.2.1 hp
  exact G.loop_end C hn (image_subset_iff.1 hU) (ht.trans (sign_opp e)) hs hε

end CriticalFK.P461
