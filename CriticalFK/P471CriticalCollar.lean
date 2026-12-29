import CriticalFK.P471CriticalTransport
import CriticalFK.P471ApproachGeometry
import CriticalFK.P114Untouched

/-! Critical boundary measure inherited from the original disk near the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05
open P114

def parentHalf (d : MarkedD) : HField :=
  chg 2 hWin S04.cayley (unitField 2 d.1.1)

theorem state_parent_half {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    (s : ℝ≥0) :
    kf 2 (stateAt 2 d g s) = chg 2 hWin (lift (tch d g s)) (parentHalf d) := by
  rw [kf_state hd hg h0]
  unfold parentHalf
  rw [chg_comp 2 P88.conf_cayley (conf_lift (conf_tch hd hg h0 s))]
  apply MoT.S03S2.chg_congr'
  intro z hz
  have ht := (conf_tch hd hg h0 s).maps (P88.conf_cayley.maps hz)
  show tch d g s (S04.cayley z) =
    S04.cayley (S04.uncayley (tch d g s (S04.cayley z)))
  rw [P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 ht))]

/-- A collar disjoint from the past and the original chart's exceptional points. -/
theorem target_relation {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    (h1 : d.2 ≠ 1) (hm1 : d.2 ≠ -1) (s : ℝ≥0) :
    ∃ O : Set ℂ, Rel (tch d g s) O d.2 (tgt d g s) ∧
      (∀ z ∈ O, z ≠ 1 ∧ z ≠ -1) ∧
      Disjoint O (parentTrace d g '' Icc 0 s) := by
  obtain ⟨ε, hε, hsub⟩ := target_neighbourhood hd hg s
  let K := parentTrace d g '' Icc 0 s
  let O := ((Metric.ball d.2 ε \ {1}) \ {-1}) \ K
  have hK : IsCompact K := isCompact_Icc.image (P103.parentTrace_continuous d hg)
  have ho : IsOpen O := (((Metric.isOpen_ball.sdiff isClosed_singleton).sdiff
    isClosed_singleton).sdiff hK.isClosed)
  have hmem : d.2 ∈ O := by
    refine ⟨⟨⟨Metric.mem_ball_self hε, h1⟩, hm1⟩, ?_⟩
    rintro ⟨t, -, ht⟩
    exact P112.trace_ne hd hg t ht
  obtain ⟨ht, he⟩ := tgt_spec hd hg h0 s
  refine ⟨O, ⟨conf_tch hd hg h0 s, (tch_cht hd hg h0 s).cont, ho,
    ?_, hd.2.1, ht, he, hmem⟩, fun z hz => ⟨hz.1.1.2, hz.1.2⟩, ?_⟩
  · intro z hz
    have hzU := hsub ⟨hz.2, hz.1.1.1.1⟩
    exact (tch_cht hd hg h0 s).bij.image_eq.symm ▸ hzU
  · exact disjoint_left.2 fun z hz hzK => hz.2 hzK

/-- The remaining boundary measure equals the original one over this collar. -/
theorem state_transports {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    (hCG : P291.CG {0}ᶜ (parentHalf d))
    (hatom : ∀ z, P104.LM 2 (parentHalf d) {z} = 0)
    {s : ℝ≥0} (hm : 0 < mass (stateAt 2 d g s))
    {O : Set ℂ} (hrel : Rel (tch d g s) O d.2 (tgt d g s))
    (hO1 : ∀ z ∈ O, z ≠ 1 ∧ z ≠ -1) :
    Transports (tch d g s) O (P104.LM 2 (parentHalf d)) (stateAt 2 d g s).boundary := by
  obtain ⟨he, hn⟩ := pos_boundary hm
  intro S hS hSc
  rw [he]
  exact critical_transport hCG hatom hrel.conf hrel.cont
    (state_parent_half hd hg h0 s) hn hrel.opn hrel.circ hO1 hS hSc

#print axioms state_transports
end CriticalFK.P471
