import CriticalFK.P1991Clock
import CriticalFK.P1860Nice
import CriticalFK.P472Links

/-! P1991: all branches of an exploration are `Ready` (`ready_ae`): dense cuts, and the completed graph stops at each cut. From the critical cut (`P472.ae_smp`) by the change of scale (`P1860.branches_run`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S05
open IGBlueprint (HField)
open S07 (branchPath sideJump IsJump cutReadout)
open K13 (Input Data IsExploration Met branchOf)
open P1860 (unitAt markedAt peri)

theorem ready_smp {h : HField} {d : MarkedD} {g g₀ : Geometry} (S : P472.Smp h d g₀) (e : cutReadout 2 (d,g) = cutReadout 2 (d,g₀)) (hn : P1860.NiceRun (cutReadout 2 (d,g))) :
    Ready d (cutReadout 2 (d,g)) := by
  refine ⟨hn, fun s t hst ht => ?_, g₀, e, fun n x hx => S.back_at hx⟩
  rw [e] at ht ⊢
  obtain ⟨u, hu, hj⟩ := P472.jumps_dense S.clock .left hst ht
  exact ⟨u, hu, .left, hj⟩

/-- Another length unit. -/
theorem Ready.scaled {a : ℝ} {d d' : MarkedD} {g : Geometry} (h : Ready d (cutReadout 2 (d,g))) (G : P230.Good d g) (s : P230.Shifted a d d') : Ready d' (cutReadout 2 (d',g)) := by
  have hr := G.run s
  have hb := P230.fac_pos a
  have H := s.clock G.marks G.fair G.key
  refine ⟨h.nice.scaled hb hr s.tgt, fun u t hut ht => ?_, g, rfl, fun n x hx => ?_⟩
  · have e : ∀ v, P230.fac a * ((P230.fac a)⁻¹ * v) = v := fun v => mul_inv_cancel_left₀ hb.ne' v
    have h1 : (P230.fac a)⁻¹ * u < (P230.fac a)⁻¹ * t := mul_lt_mul_of_pos_left hut (inv_pos.2 hb)
    have h2 := (hr.path.lt_life hb ((P230.fac a)⁻¹ * t)).1 (by rw [e]; exact ht)
    obtain ⟨v, ⟨v1, v2⟩, σ, j1, j2, j3⟩ := h.dense _ _ h1 h2
    refine ⟨P230.fac a * v, ⟨?_, ?_⟩, σ, mul_pos hb j1, (hr.path.lt_life hb v).2 j2, ?_⟩
    · rw [← e u]; exact mul_lt_mul_of_pos_left v1 hb
    · rw [← e t]; exact mul_lt_mul_of_pos_left v2 hb
    · show sideJump (branchPath (cutReadout 2 (d',g))) σ (P230.fac a * v) ≠ 0
      rw [hr.path.jump hb]
      exact mul_ne_zero (NNReal.coe_ne_zero.2 hb.ne') j3
  · obtain ⟨⟨D,p⟩,y⟩ := d
    obtain ⟨⟨D',p'⟩,y'⟩ := d'
    obtain rfl : p' = p := s.src
    obtain rfl : y' = y := s.tgt
    obtain ⟨x', hx', c⟩ := raw_disk D' D p' y' g hx
    have h3 := h.stops rfl hx'
    unfold qt at h3
    rw [H, Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe, P230.complete_of hb H, c.time]
    exact h3

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **All branches of an exploration are ready.** -/
theorem ready_ae (H : P1860.CutInputs) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, Met r.2.1 n → Ready (markedAt r.2.1 n j) (branchOf r.2.1 n j) := by
  have hR : ∀ᵐ p ∂S44.cutMix P1860.unitSplit, Ready p.1 (cutReadout 2 p) := by
    filter_upwards [P472.ae_smp (P474.critMap_exists_of H.h53') P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) H.dense H.clock P1860.unitSplit_law,
      P1860.ae_run H P1860.unitSplit_law] with p ⟨h, g₀, S, e⟩ hn
    exact ready_smp S (P472.same_run e) hn.1
  rw [← P1860.split_mix] at hR
  filter_upwards [P1860.branches_run H.h53 H.h57 (P474.critMap_exists_of H.h53') hR hq] with r h1 n j hn
  obtain ⟨g, a1, a2, a3, a4⟩ := h1 n j hn
  rw [a4]
  exact a1.scaled a2 a3

end CriticalFK.P1991
#print axioms CriticalFK.P1991.ready_ae
