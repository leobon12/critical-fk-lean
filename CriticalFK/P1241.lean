import CriticalFK.P1241Node
import CriticalFK.P1241Sum
import CriticalFK.P1166Plan

/-! P1241: the character of the field at a counted disk loop given the unsigned loops,
the second gap of the plan of P1166. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P203 P1084 P1166

attribute [local irreducible] loopChar levelPhase nodeWall nodeShift signedDiskSystem

/-- **Gap 2 of P1166.** -/
theorem Gap2_of : CriticalFK.P1166.Gap2 := by
  intro hF hD p R B hB hfin s χ hχ hs a ha ha1
  let f : DiskPalmSample R → ℂ := fun x => a x.2 * cis (diskEval R χ x)
  let g : (Fld (fieldBall R) × WallSystem) × S10.Wall → ℂ := fun x =>
    a x.2 * levelPhase s χ x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ)
  have hf : Measurable f :=
    (ha.comp measurable_snd).mul (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_diskEval R χ))
  have hc : Measurable fun x : (Fld (fieldBall R) × WallSystem) × S10.Wall =>
      loopChar χ (unmarked x.1.2) x.2.loop := (measurable_loopChar χ).comp measurable_unsign
  have ha2 : Measurable fun x : (Fld (fieldBall R) × WallSystem) × S10.Wall =>
      a x.2 * levelPhase s χ x.2 :=
    (ha.comp measurable_snd).mul ((measurable_levelPhase s χ).comp measurable_snd)
  have hg : Measurable g := ha2.mul (Complex.measurable_ofReal.comp hc)
  have hf1 (x) : ‖f x‖ ≤ 1 := norm_weight_mul (ha1 _) (Lib.N27_1Fin.norm_cis_one _).le
  have hg1 (x) : ‖g x‖ ≤ 1 := norm_weight_mul
    (norm_weight_mul (ha1 _) (norm_levelPhase s χ _).le) (norm_loopChar χ _ _)
  exact mixed_sum hF p R hB hfin hf hf1 hg hg1 fun e i t =>
    node_char hF hD p e R i t hB hχ hs ha ha1

#print axioms Gap2_of

end CriticalFK.P1241
