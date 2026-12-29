import CriticalFK.P589Surface
import CriticalFK.P502Observations

/-! Finite walk observations in a varying Borel chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P589
open I01

local instance : MetricSpace ST1.Sphere := Lib.CurveBorel.sphMetric
local instance : SecondCountableTopology ST1.Sphere := Lib.CurveBorel.sph_secondCountable

theorem walkPoint_continuous {k : ℕ} (s : FiniteSample k) (w : WalkCode)
    (hw : w.Valid s) : Continuous (walkPoint s w) := by
  have he : walkPoint s w = (ST4.uniformization (ST1.representative s.1.1).1 s.1.2) ∘
      P502.liftWalk s.1.1 w := funext (P502.walkPoint_eq s w)
  rw [he]
  exact (ST4.uniformization _ _).continuous.comp (P502.liftWalk_continuous s w hw)

def chartWalk {k : ℕ} (s : FiniteSample k) (w : WalkCode)
    (f : C(ST1.Sphere, ST1.Sphere)) : C(ℝ, ST1.Sphere) :=
  if hw : w.Valid s then ⟨fun t => f (walkPoint s w t),
    f.continuous.comp (walkPoint_continuous s w hw)⟩
  else ContinuousMap.const ℝ (OnePoint.infty : ST1.Sphere)

theorem chartWalk_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (s : Ω → FiniteSample k) (hs : Measurable s) (w : WalkCode)
    (f : Ω → C(ST1.Sphere, ST1.Sphere)) (hf : Measurable f) :
    Measurable (fun ω => chartWalk (s ω) w (f ω)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hp : Measurable (fun ω => f ω (walkPoint (s ω) w t)) :=
    continuous_eval.measurable.comp
      (hf.prodMk ((P502.walkPoint_measurable w t).comp hs))
  have he (ω : Ω) : chartWalk (s ω) w (f ω) t =
      if w.Valid (s ω) then f ω (walkPoint (s ω) w t) else OnePoint.infty := by
    unfold chartWalk
    split_ifs <;> rfl
  simp_rw [he]
  exact Measurable.ite ((P502.valid_measurableSet w).preimage hs) hp measurable_const

theorem placedPassage_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) (hx : ∀ j, Measurable (x.finite j))
    (g : ReadChart) (hf : ∀ j, Measurable (fun ω => spatialMap g x ω j))
    (j q k : ℕ) : Measurable (fun ω =>
      (placedPassage (fun i => ⟨x.index i, x.finite i ω⟩)
        (spatialMap g x ω) (fun i => T (x.index i))).value j q k) := by
  change Measurable fun ω =>
    ⨅ w : {w : WalkCode // w.Valid (x.finite j ω) ∧
      (tests q k).Reads (fun t => spatialMap g x ω j (walkPoint (x.finite j ω) w t))},
      ENNReal.ofReal ((w.val.steps.length : ℝ) / T (x.index j))
  simp only [iInf_subtype]
  apply Measurable.iInf
  intro w
  apply P502.measurable_iInf_prop _ measurable_const
  have ha := (P502.reads_measurableSet q k).preimage
      (chartWalk_measurable (x.finite j) (hx j) w _ (hf j))
  have hv := (P502.valid_measurableSet w).preimage (hx j)
  convert hv.inter ha using 1
  ext ω
  change (_ ∧ _) ↔ (_ ∧ _)
  by_cases h : w.Valid (x.finite j ω)
  · simp [chartWalk, h]
  · simp [h]

end CriticalFK.P589
