import CriticalFK.P760Loops
import CriticalFK.P760Rot
import CriticalFK.P170Cut
import CriticalFK.P613Disk

/-! P760: the side kernel. Two independent uniform fractions `(t, u)`: `u` moves the root, `t` is the other end of the strip. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P760
open S04 S49 P621
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)
attribute [local irreducible] chg

/-- Root motion, jointly in the fraction and the field. -/
def turnRoot (p : ℝ × PField) : PField := P601.moveVersion p.1 p.2

theorem measurable_rootLabel :
    Measurable fun p : ℝ × PField => P601.finiteLabel p.1 p.2 :=
  (P91.measurable_label.comp
    ((P91.measurable_finiteVersion.comp (P601.measurable_circleLen.comp measurable_snd)).prodMk
      (measurable_const.prodMk measurable_fst))).subtype_mk

theorem measurable_turnRoot : Measurable turnRoot := by
  have hm : Measurable fun q : PField × P601.UnitPoint => chg 2 pWin (fun u => (q.2 : ℂ) * u) q.1 :=
    S05M6.measurable_chg_family 2 (fun w => P603.conf_rot w.property)
      (fun u _ => measurable_subtype_coe.mul_const u)
  exact hm.comp (measurable_snd.prodMk measurable_rootLabel)

def inner (z : ℂ) : P601.InteriorMark :=
  ⟨if ‖z‖ < 1 then z else 0, by split_ifs with h; exacts [h, by simp]⟩

theorem inner_eq {z : ℂ} (h : ‖z‖ < 1) : (inner z : ℂ) = z := ite_eq_left h

theorem measurable_inner : Measurable inner :=
  (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_id measurable_const).subtype_mk

abbrev Seed := ℝ × ℝ
def seedLaw : Measure Seed := S08.phaseLaw.prod S08.phaseLaw

section
variable (T : ℝ × PField → DiskState × ℂ)

/-- The marked disk of a sample. -/
def disk (h : PField) (s : Seed) : DiskState × ℂ := T (s.1, turnRoot (s.2, h))

def chart (h : PField) (s : Seed) : Chart := (inner (disk T h s).2, P601.finiteLabel s.2 h)

/-- The side. -/
def side (x : Core × Seed) : SideSample :=
  ((disk T x.1.1 x.2).1, x.2.2, carry (chart T x.1.1 x.2, x.1.2))

variable {T}

theorem measurable_disk (hT : Measurable T) : Measurable fun p : PField × Seed => disk T p.1 p.2 :=
  hT.comp (measurable_snd.fst.prodMk
    (measurable_turnRoot.comp (measurable_snd.snd.prodMk measurable_fst)))

section
attribute [local irreducible] disk inner P601.finiteLabel

theorem measurable_chartMark (hT : Measurable T) :
    Measurable fun p : PField × Seed => inner (disk T p.1 p.2).2 :=
  Measurable.comp (g := inner) (f := fun p : PField × Seed => (disk T p.1 p.2).2)
    measurable_inner (Measurable.snd (measurable_disk hT))

theorem measurable_chartLabel :
    Measurable fun p : PField × Seed => P601.finiteLabel p.2.2 p.1 :=
  Measurable.comp (g := fun q : ℝ × PField => P601.finiteLabel q.1 q.2)
    (f := fun p : PField × Seed => (p.2.2, p.1)) measurable_rootLabel
    (measurable_snd.snd.prodMk measurable_fst)

theorem measurable_chart (hT : Measurable T) :
    Measurable fun p : PField × Seed => chart T p.1 p.2 := by
  have h := Measurable.prodMk (measurable_chartMark hT) measurable_chartLabel
  exact h

end

theorem measurable_side (hT : Measurable T) : Measurable (side T) := by
  have h : Measurable fun x : Core × Seed => (x.1.1, x.2) :=
    measurable_fst.fst.prodMk measurable_snd
  exact ((measurable_disk hT).comp h).fst.prodMk (measurable_snd.snd.prodMk
    (measurable_carry.comp (((measurable_chart hT).comp h).prodMk measurable_fst.snd)))

/-- The kernel: the law of the side of a given core. -/
def sideKernel (hT : Measurable T) : Kernel Core SideSample where
  toFun x := seedLaw.map fun s => side T (x, s)
  measurable' := by
    haveI : SFinite seedLaw := by unfold seedLaw; infer_instance
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have he : (fun x : Core => (seedLaw.map fun s => side T (x, s)) B) =
        fun x => seedLaw (Prod.mk x ⁻¹' (side T ⁻¹' B)) := by
      funext x
      exact Measure.map_apply ((measurable_side hT).comp measurable_prodMk_left) hB
    rw [he]
    exact measurable_measure_prodMk_left (measurable_side hT hB)

instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

theorem sideKernel_markov (hT : Measurable T) : IsMarkovKernel (sideKernel hT) :=
  ⟨fun x => by
    have hm : Measurable fun s => side T (x, s) := (measurable_side hT).comp measurable_prodMk_left
    change IsProbabilityMeasure (seedLaw.map fun s => side T (x, s))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩

/-- The coupling is an image of the core with independent fractions. -/
theorem coupling_eq (hT : Measurable T) (μ : Measure Core) [SFinite μ] :
    μ ⊗ₘ sideKernel hT = (μ.prod seedLaw).map fun x => (x.1, side T x) := by
  haveI := sideKernel_markov hT
  have hm : Measurable fun x : Core × Seed => (x.1, side T x) :=
    measurable_fst.prodMk (measurable_side hT)
  apply Measure.ext_of_lintegral
  intro G hG
  have hF : Measurable fun x : Core × Seed => G (x.1, side T x) := hG.comp hm
  rw [Measure.lintegral_compProd hG, lintegral_map hG hm, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_map (hG.comp measurable_prodMk_left)
    ((measurable_side hT).comp measurable_prodMk_left)

end
end CriticalFK.P760
