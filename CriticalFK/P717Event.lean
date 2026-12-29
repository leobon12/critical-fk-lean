import CriticalFK.P493PlanDefs
import CriticalFK.P493UniformEvent

/-! The bad set of one filling is an event; the perimeter under the column law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P717
open S48 P493

variable {Ω : Type} [MeasurableSpace Ω]

theorem filled_perimeter {X : Type} [MeasurableSpace X] (ρ : Measure X) {p : X → ℕ}
    (hp : Measurable p) : ∀ᵐ z ∂filled ρ p, z.2.1 = p z.1 := by
  have hB : MeasurableSet {z : X × S08.Filling | ¬ z.2.1 = p z.1} :=
    (measurableSet_eq_fun ((measurable_of_countable (fun C : S08.Filling => C.1)).comp
      measurable_snd) (hp.comp measurable_fst)).compl
  rw [ae_iff, filled_apply ρ hp hB]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  have hx : MeasurableSet {C : S08.Filling | (x, C) ∈ {z : X × S08.Filling | ¬ z.2.1 = p z.1}} :=
    hB.preimage (measurable_const.prodMk measurable_id)
  refine (Measure.map_apply (measurable_from_top (f := Sigma.mk (p x))) hx).trans ?_
  convert measure_empty (μ := S03.criticalDisk (p x))
  ext D
  simp

/-- The bad set of one filling is an event up to null sets. -/
theorem planBad_nullMeasurable {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ} (hO : O.Valid T 0 pick k)
    (hpick : Measurable pick) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (C : S08.Filling) :
    NullMeasurableSet (planBad O T pick ε n C) ((O.law.prod tapeLaw).prod T.law) := by
  have := hT.1
  have := hO.2.1
  let g : (O.Out × Tape) × Ω → Ω := fun z => O.tree z.1.1 z.2
  have hπ : Measurable fun z : (O.Out × Tape) × Ω => (z.1.1, z.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hg : Measurable g := hO.2.2.2.2.1.comp hπ
  have hl : ((O.law.prod tapeLaw).prod T.law).map g = T.law := by
    have h := Measure.map_map (μ := (O.law.prod tapeLaw).prod T.law) hO.2.2.2.2.1 hπ
    rw [forget_noise_law, hO.2.2.2.2.2.2.1] at h
    exact h.symm
  have hfill : Measurable fun z : (O.Out × Tape) × Ω => (O.fill n z.1.1 (C, z.1.2)).1 :=
    ((hO.2.2.2.1 n).comp
      (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd))).fst
  have hj : Measurable fun z : (O.Out × Tape) × Ω => (pick (T.path (g z))).getD 0 :=
    (measurable_of_countable (fun x : Option ℕ => x.getD 0)).comp
      (hpick.comp (hT.2.2.1.comp hg))
  exact (measurableSet_eq_fun measurable_const
      ((hO.2.2.1 n).comp measurable_fst.fst)).nullMeasurableSet.inter
    (nullMeasurable_variable_nearOff _ T hT g hg hl _ hfill _ hj hε).compl

#print axioms filled_perimeter
#print axioms planBad_nullMeasurable
end CriticalFK.P717
