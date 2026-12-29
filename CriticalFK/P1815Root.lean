import CriticalFK.P1815Moved
import CriticalFK.P1550Assemble
import CriticalFK.P1964Loops
import CriticalFK.K13Roots

/-! P1815, part 13: rims. `root_rim`: the rim of the blue root caller is the central loop, and it does not contain the pole; `rim_in`: ends of a caller lie on its frontier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level isPresent callerOf rootTrace)
open S10 S11
open P1896 (Typ)

/-- A side of a loop which avoids the pole is bounded or contains all far points. -/
theorem side_reg {W : S10.Wall} (hW : W.Valid) (hp : (pole : Sph) ∉ W.loop.trace) (s : Side) : P227.Reg (sideWindow W s) := by
  have ho : ∀ t, IsOpen (W.side t) := fun t => P209.side_open hW t
  have hw : points (sideWindow W s) = pt ⁻¹' W.side s := ((ho s).preimage OnePoint.continuous_coe).interior_eq
  by_cases h : (pole : Sph) ∈ W.side s
  · obtain ⟨n,hn⟩ := P209.exists_far (ho s) h
    refine ⟨n,.inr fun z hz => ?_⟩
    rw [hw]
    exact hn (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz.le)
  · have h' : (pole : Sph) ∈ W.side s.opp := by
      have T := P209.sides hW s
      have h3 : (pole : Sph) ∈ (W.loop.trace)ᶜ := hp
      rw [← T.union] at h3
      exact h3.resolve_left h
    obtain ⟨n,hn⟩ := P209.exists_far (ho s.opp) h'
    refine ⟨n,.inl fun z hz => ?_⟩
    rw [hw] at hz
    by_contra h2
    rw [mem_closedBall_zero_iff, not_le] at h2
    have T := P209.sides hW s
    exact disjoint_left.1 T.disj hz (hn h2.le)

theorem side_front {W : S10.Wall} (hW : W.Valid) (hp : (pole : Sph) ∉ W.loop.trace) (s : Side) : pt '' frontier (points (sideWindow W s)) = W.loop.trace := by
  have ho : IsOpen (W.side s) := P209.side_open hW s
  have hw : points (sideWindow W s) = pt ⁻¹' W.side s := (ho.preimage OnePoint.continuous_coe).interior_eq
  have hf : frontier (points (sideWindow W s)) = pt ⁻¹' frontier (W.side s) := by
    rw [hw]; exact (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe _).symm
  rw [hf, (P1964.side_frontier hW s).1, image_preimage_eq_inter_range, inter_eq_left]
  intro x hx
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun e : x = pole => hp (e ▸ hx))
  exact ⟨z,rfl⟩

variable {u : P1759.Frame} (h : Typ u)
include h

theorem root_rim {b : Bool} {n : ℕ} (hn : K13.IsRoot (K13.withBase u.2) b n) :
    P227.Reg (callerOf u.2 n).node.domain ∧ pt '' frontier (points (callerOf u.2 n).node.domain) = rootTrace u.2 ∧ (rootTrace u.2).Nontrivial := by
  obtain ⟨R,h1,h2,h3⟩ := h.central
  obtain ⟨-,g1,g2,-⟩ := hn
  have ho := P231.occurs_of h.fair h1 h2
  have hv := P202.valid_of (h.fair.good.valid false) ho
  have hpole := (h.fair.good.ok R ho).1
  have e1 : callerOf u.2 n = callerFrom P598.depth u.2.1 u.2.2.2.1 (callerIndex n).1 (if (callerIndex n).2.1 then Side.left else Side.right) (callerIndex n).2.2 := rfl
  have g2' : (callerIndex n).1 = u.2.2.2.1 := g2
  rw [K13.kind_zero g1, g2'] at e1
  have e2 : (callerOf u.2 n).node.domain = sideWindow R (if (callerIndex n).2.1 then Side.left else Side.right) :=
    congrArg HalfNode.domain ((congrArg UnroutedCaller.node e1).trans (P231.caller_node h1))
  have e3 : rootTrace u.2 = R.loop.trace := by unfold rootTrace wallTrace; rw [h1]
  rw [e2, e3]
  exact ⟨side_reg hv hpole _,side_front hv hpole _,P209.simple_trace_nontrivial hv.1⟩

/-- A point of the circle goes to the frontier. -/
theorem rim_in {n : ℕ} (hn : K13.Met (P1759.idle u.2) n) (hr : P227.Reg (callerOf u.2 n).node.domain) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ v ∈ frontier (points (callerOf u.2 n).node.domain), (K13.quantum (K13.withBase u.2) n).embed z = pt v := by
  have hf := P231.fits_slot (h.charts n hn)
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.1 (P227.rim_ne hf hr hz)
  exact ⟨v,P223.rim_point hf hz hv.symm,hv.symm⟩

/-- An end which lies in the plane is on the frontier. -/
theorem rim_at {n : ℕ} (hn : K13.Met (P1759.idle u.2) n) {z : ℂ} (hz : ‖z‖ = 1) {v : ℂ} (hv : (K13.quantum (K13.withBase u.2) n).embed z = pt v) :
    v ∈ frontier (points (callerOf u.2 n).node.domain) := P223.rim_point (P231.fits_slot (h.charts n hn)) hz hv

end CriticalFK.P1815
#print axioms CriticalFK.P1815.root_rim
