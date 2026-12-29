import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Lifting absolute continuity of an observation while retaining arbitrary
conditional heights. The reference first marginal is left unchanged. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CriticalFK.P03

theorem map_compProd_observation {Y Z W : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    (ν : Measure Y) [SFinite ν] (b : Y → Z) (hb : Measurable b)
    (κ : Kernel Z W) [IsSFiniteKernel κ] :
    (ν ⊗ₘ κ.comap b hb).map (fun p : Y × W => (b p.1, p.2)) =
      ν.map b ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (fun p : Y × W => (b p.1, p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hb]
  rfl

theorem conditional_lift {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (a : X → Z) (ha : Measurable a) (b : Y → Z) (hb : Measurable b)
    (v : X → W) (hv : Measurable v) (e : Z × W → X) (he : Measurable e)
    (her : ∀ x, e (a x, v x) = x) (hac : μ.map a ≪ ν.map b) :
    ∃ Q : Measure (Y × W), IsProbabilityMeasure Q ∧ Q.fst = ν ∧
      μ ≪ Q.map (fun p => e (b p.1, p.2)) := by
  let ρ : Measure (Z × W) := μ.map (fun x => (a x, v x))
  have hp : Measurable (fun x => (a x, v x)) := ha.prodMk hv
  haveI : IsProbabilityMeasure ρ := inferInstance
  have hfst : ρ.fst = μ.map a := by
    change (μ.map (fun x => (a x, v x))).map Prod.fst = μ.map a
    rw [Measure.map_map measurable_fst hp]
    rfl
  let κ := ρ.condKernel
  let Q := ν ⊗ₘ κ.comap b hb
  haveI : IsProbabilityMeasure Q := inferInstance
  refine ⟨Q, inferInstance, Measure.fst_compProd _ _, ?_⟩
  have hρ : ρ ≪ ν.map b ⊗ₘ κ := by
    rw [← ρ.disintegrate κ, hfst]
    exact hac.compProd_left κ
  have hre : ρ.map e = μ := by
    change (μ.map (fun x => (a x, v x))).map e = μ
    rw [Measure.map_map he hp]
    have hid : e ∘ (fun x => (a x, v x)) = id := funext her
    rw [hid, Measure.map_id]
  have hQ : Q.map (fun p : Y × W => (b p.1, p.2)) = ν.map b ⊗ₘ κ :=
    map_compProd_observation ν b hb κ
  have hmap := hρ.map he
  have hm : Measurable (fun p : Y × W => (b p.1, p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  rw [hre, ← hQ, Measure.map_map he hm] at hmap
  exact hmap

end CriticalFK.P03
