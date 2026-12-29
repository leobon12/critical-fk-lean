import CriticalFK.P1056Turn
import CriticalFK.P601Reroot
import CriticalFK.P723Rot
import CriticalFK.P615Plan

/-! P1056, part 2: the measurable version of the turned inside, its law, and `P615.Gap6`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1056
open S49 ST3
attribute [local irreducible] chg

/-- `P601.finiteLabel`, jointly in the field and the fraction. -/
theorem measurable_finiteLabel : Measurable fun p : PField × ℝ => P601.finiteLabel p.2 p.1 :=
  (P91.measurable_label.comp (((P91.measurable_finiteVersion.comp P601.measurable_circleLen).comp measurable_fst).prodMk
    (measurable_const.prodMk measurable_snd))).subtype_mk

theorem measurable_move : Measurable fun p : PField × ℝ => P601.moveVersion p.2 p.1 := by
  have hm : Measurable fun q : PField × P601.UnitPoint => chg 2 pWin (fun u => (q.2 : ℂ) * u) q.1 :=
    S05M6.measurable_chg_family 2 (fun w => P603.conf_rot w.property) (fun u _ => measurable_subtype_coe.mul_const u)
  exact hm.comp (measurable_fst.prodMk measurable_finiteLabel)

attribute [local irreducible] P601.moveVersion P601.finiteLabel turnLoops

/-- The inside at the new root, measurable version. -/
def turnCore (p : Core × ℝ) : Core := (P601.moveVersion p.2 p.1.1, turnLoops (P601.finiteLabel p.2 p.1.1) p.1.2)

theorem measurable_turnLoops : Measurable fun p : ℂ × LoopCollection => turnLoops p.1 p.2 := by
  unfold turnLoops; exact P780.measurable_loops

theorem measurable_turnCore : Measurable turnCore := by
  have h1 : Measurable fun p : Core × ℝ => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable fun p : Core × ℝ => ((P601.finiteLabel p.2 p.1.1 : ℂ), p.1.2) :=
    (measurable_subtype_coe.comp (measurable_finiteLabel.comp h1)).prodMk measurable_fst.snd
  exact (measurable_move.comp h1).prodMk (measurable_turnLoops.comp h2)

theorem turnCore_eq {I : Core} {l : ℝ} (H : S04.CircleLength (circleLen 2 I.1) l) (t : ℝ) :
    turnCore (I, t) = (moveRoot 2 t I.1, turnLoops (label 2 I.1 t) I.2) := by
  have := P91.CircleLength.finite H
  have e : (P601.finiteLabel t I.1 : ℂ) = label 2 I.1 t := by
    unfold P601.finiteLabel
    change S04.boundaryLabel (S04.finiteVersion (circleLen 2 I.1)) 1 t = S04.boundaryLabel (circleLen 2 I.1) 1 t
    rw [P91.finiteVersion_coe]
  exact Prod.ext (P601.moveVersion_eq H t) (congrArg (fun w => turnLoops w I.2) e)

theorem nest_turn (hN : S43.NestedDisk) {w : ℂ} (hw : ‖w‖ = 1) : MeasurePreserving (turnLoops w) nest nest := by
  have w0 := ne_of_unit hw
  have e : (P780.dil w).symm = P723.mulS w⁻¹ (inv_ne_zero w0) := by
    ext z
    induction z using OnePoint.rec with
    | infty => exact (P780.back_pole w).trans (P38.affineSphere_infty _ _ _).symm
    | coe z => exact (P780.back_pt w0 z).trans (P723.mulS_pt (hc := inv_ne_zero w0) z).symm
  unfold turnLoops
  rw [e]
  exact P723.disk_law_mul hN (inv_ne_zero w0) one_pos (by rw [norm_inv, hw, inv_one, one_mul]) (P723.nest_spec hN)

theorem turnCore_law (hN : S43.NestedDisk) (hm : E1_marks) {l : ℝ} (hl : 0 < l) (t : ℝ) :
    (coreLaw l).map (fun I => turnCore (I, t)) = coreLaw l := by
  have := (hm l hl).1
  have h2 : Measurable fun p : PField × LoopCollection => turnLoops (P601.finiteLabel t p.1) p.2 :=
    measurable_turnLoops.comp ((measurable_subtype_coe.comp ((P601.measurable_finiteLabel t).comp measurable_fst)).prodMk measurable_snd)
  have h1 : MeasurePreserving (P601.moveVersion t) (discLaw 2 l) (discLaw 2 l) := ⟨P601.measurable_moveVersion t, P601.moveVersion_law hl t⟩
  exact (h1.skew_product (g := fun h Γ => turnLoops (P601.finiteLabel t h) Γ) h2
    (ae_of_all _ fun h => (nest_turn hN (P601.finiteLabel t h).property).map_eq)).map_eq

theorem Gap6_of : P615.Gap6 := by
  intro hN _ hm
  refine ⟨?_, turnCore, univ, measurable_turnCore, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩,
    fun l hl t _ => turnCore_law hN hm hl t, ?_⟩
  · intro n y y' L L' z z' O I I' t z₁ z₁' O₁ O₁' I₁ I₁' _ H H' hz hz' H₁ H₁'
    obtain ⟨a, ha, -⟩ := H.2.2.outer
    obtain ⟨m, hr⟩ := exists_radius ha.radius.2 ha.radius.1
    exact (rim_turn hr H.2.2 hz H₁.2.2).trans (rim_turn hr H'.2.2 hz' H₁'.2.2).symm
  · intro I _ n y L z O t z₁ O₁ I₁ _ H hz H₁
    exact (core_turn H.2.2 hz H₁.2.2).trans (turnCore_eq H.2.2.finite.2 t).symm

end CriticalFK.P1056
#print axioms CriticalFK.P1056.Gap6_of
