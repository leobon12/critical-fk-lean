import CriticalFK.P431Far
import CriticalFK.P25NbB
import IGBlueprint.Lib.N78_MxdTgt

/-! P25, Jordan cells: the two lines of one field, towards infinity and towards `-1`, agree up to the
first visit of the part of the boundary behind the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib MoT
open CriticalFK.P431 (trunk trunk_legal trunk_ready retarget_legal behindL behindR mv neg_one_ne ae_good first_part)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

/-- The properties of almost every line. -/
structure Gl (c : Curve) : Prop where
  g1 : N4_5I.Good c
  g2 : N5_3Fin.Good c
  far : ∀ (s : Side) (R : ℝ), ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace
  one : ∀ s : Side, realPt s.sign ∉ c.trace
  vol : volume c.realTrace = 0

theorem ae_gl : ∀ᵐ c ∂chordal 4 trunk, Gl c := by
  have h1 : ∀ s : Side, ∀ᵐ c ∂chordal 4 trunk, s.sign ∉ c.realTrace := fun s =>
    N14_2.ordinary_polar ord4 trunk_legal (by cases s <;> simp [Side.sign])
  have h2 : ∀ᵐ c ∂chordal 4 trunk, volume c.realTrace = 0 :=
    ln_null (l := -1) (r := -1) (by norm_num) (by norm_num)
  filter_upwards [ae_good trunk_legal, P431.ae_far .left, P431.ae_far .right, h1 .left, h1 .right, h2]
    with c a1 a2 a3 a4 a5 a6
  exact ⟨a1.1, a1.2, fun s => by cases s <;> assumption, fun s => by cases s <;> assumption, a6⟩

/-- The paired law of the change of the target. -/
theorem paired_ret : paired 4 (trunk.retarget 4 (-1)) = paired 4 trunk := by
  obtain ⟨hvl, hcum⟩ := retarget_legal
  exact N33_1FinBd.paired_eq_of_heights (by norm_num) hvl.1 trunk_legal.1 Set.finite_empty
    fun y _ => congrFun (N14_1.heights_eq_of_cum hvl.1 trunk_legal.1 hcum) y

/-- The change of the target preserves the law of the field. -/
theorem target_field : (trunk.field 4).map (targetField 4 (-1)) = trunk.field 4 := by
  rw [N49_3Fin.target_law (by norm_num) trunk_legal.1 neg_one_ne,
    ← N37_3.paired_snd (by norm_num) retarget_legal.1.1, paired_ret,
    N37_3.paired_snd (by norm_num) trunk_legal.1]

/-- The line towards `-1`, seen with the target at infinity. -/
def lY (u : HField) : Curve := graphPath 4 trunk (targetField 4 (-1) u)

/-- **The two lines of one field.** -/
theorem ae_xy : ∀ᵐ u ∂trunk.field 4, Gl (graphPath 4 trunk u) ∧ Gl (lY u) ∧
    (graphPath 4 trunk u).through behindL = ((lY u).through behindR).map mv := by
  have hk : (0 : ℝ) < 4 := by norm_num
  obtain ⟨hvl, -⟩ := retarget_legal
  have e : graphPath 4 (trunk.retarget 4 (-1)) = graphPath 4 trunk := N78_Mxd.graph_same paired_ret
  have h1 := N72_7Fin.Fot.target_ready hk trunk_ready neg_one_ne (N5_2.ready_of_legal hvl)
  rw [e] at h1
  have mG := (N15_6.fieldGraph_graphPath hk trunk_legal.1).1
  have hT := N33_1FinBd.measurable_targetField (K := 4) neg_one_ne
  have h3 := ae_gl
  rw [← S15A21.chordal_eq hk trunk_legal.1] at h3
  have h3 := ae_of_ae_map mG.aemeasurable h3
  have h4 := h3
  rw [← target_field] at h4
  have h4 := ae_of_ae_map hT.aemeasurable h4
  filter_upwards [h1, h3, h4] with q a1 a3 a4
  exact ⟨a3, a4, first_part a3.g2.1 a4.g2.2.1 a4.g2.2.2.1 a1⟩

end CriticalFK.P25
