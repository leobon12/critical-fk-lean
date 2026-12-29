import CriticalFK.S07DefsEndpoints
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N68_1FinFil

/-! A continuous simple clocked arc is determined by its trace and endpoints. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical
namespace CriticalFK.P476

variable {b : S07.CriticalBranch}

def trunkRaw (b : S07.CriticalBranch) (h : S07.CompletedSimpleTrunk b) : RawCurve where
  toFun u := pt (S07.completedTrunk b ((u : ℝ).toNNReal * b.exploration.lifetime.toNNReal))
  continuous_toFun := by
    apply OnePoint.continuous_coe.comp
    apply h.1.comp_continuous ((continuous_real_toNNReal.comp continuous_subtype_val).mul_const _)
    intro u
    exact ⟨zero_le, by
      have hu : (u : ℝ).toNNReal ≤ 1 := by
        rw [Real.toNNReal_le_iff_le_coe]; exact u.2.2
      simpa [mul_comm] using mul_le_mul_right hu b.exploration.lifetime.toNNReal⟩

theorem trunkRaw_eq (h : S07.CompletedSimpleTrunk b) :
    Curve.ofFun (fun u => pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))) =
      Curve.ofRaw (trunkRaw b h) := N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem trunkRaw_inj (h : S07.CompletedSimpleTrunk b)
    (hl : 0 < b.exploration.lifetime) (hf : b.exploration.lifetime < ⊤) :
    Function.Injective (trunkRaw b h) := by
  have hL : 0 < b.exploration.lifetime.toNNReal := ENNReal.toNNReal_pos hl.ne' hf.ne
  intro u v e
  have hb (u : unitInterval) : (u : ℝ).toNNReal * b.exploration.lifetime.toNNReal ∈
      Icc 0 b.exploration.lifetime.toNNReal := by
    refine ⟨zero_le, ?_⟩
    have hu : (u : ℝ).toNNReal ≤ 1 := by
      rw [Real.toNNReal_le_iff_le_coe]; exact u.2.2
    simpa [mul_comm] using mul_le_mul_right hu b.exploration.lifetime.toNNReal
  have e' := h.2 (hb u) (hb v) (OnePoint.coe_injective e)
  have e'' := mul_right_cancel₀ hL.ne' e'
  apply Subtype.ext
  simpa only [Real.coe_toNNReal _ u.2.1, Real.coe_toNNReal _ v.2.1] using congrArg (fun x : ℝ≥0 => (x : ℝ)) e''

theorem curve_eq_trunk {p : Curve} (hp : p.Simple) (h : S07.CompletedSimpleTrunk b)
    (hl : 0 < b.exploration.lifetime) (hf : b.exploration.lifetime < ⊤)
    (h0 : pt (S07.completedTrunk b 0) = p.start)
    (h1 : pt (S07.completedTrunk b b.exploration.lifetime.toNNReal) = p.finish)
    (hsub : ∀ t ∈ Icc 0 b.exploration.lifetime.toNNReal, pt (S07.completedTrunk b t) ∈ p.trace) :
    p = Curve.ofFun (fun u => pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))) := by
  rw [trunkRaw_eq h]
  let q := trunkRaw b h
  have hq : (Curve.ofRaw q).Simple := N4_5B.simple_ofRaw (trunkRaw_inj h hl hf)
  have e0 : (Curve.ofRaw q).start = p.start := by
    rw [N4_3Rep.start_ofRaw]
    change pt (S07.completedTrunk b ((0 : ℝ).toNNReal * _)) = p.start
    simpa using h0
  have e1 : (Curve.ofRaw q).finish = p.finish := by
    rw [N4_3Rep.finish_ofRaw]
    change pt (S07.completedTrunk b ((1 : ℝ).toNNReal * _)) = p.finish
    simpa using h1
  have hs : range q ⊆ p.trace := by
    rintro z ⟨u, rfl⟩
    apply hsub
    refine ⟨zero_le, ?_⟩
    have hu : (u : ℝ).toNNReal ≤ 1 := by
      rw [Real.toNNReal_le_iff_le_coe]; exact u.2.2
    simpa [mul_comm] using mul_le_mul_right hu b.exploration.lifetime.toNNReal
  have he : p.trace = range q := by
    apply Subset.antisymm ?_ hs
    apply N68_1Fin.arc_sub hp (isPreconnected_range q.continuous) hs
    · rw [← e0, N4_3Rep.start_ofRaw]; exact mem_range_self 0
    · rw [← e1, N4_3Rep.finish_ofRaw]; exact mem_range_self 1
  exact N6_4.eq_of_trace hp hq (he.trans (N4_7Dim.trace_ofRaw q).symm) e0.symm e1.symm

end CriticalFK.P476
