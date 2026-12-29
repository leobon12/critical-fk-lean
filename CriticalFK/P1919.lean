import CriticalFK.P1919Law
import CriticalFK.P1919Fresh
import CriticalFK.H23Plan

/-! P1919: `H23.Gap6a`: the exact law of the marked sphere of area one, and its fresh frame given the tree and the finite maps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1919
open S08 S48 I01 P1637 P1699 P534 H23

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {x : RawSurfaceData Ω}

/-- **The exact law.** -/
theorem exact_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) (hx : UnitBare n x) (hf : FramedR x) : ExactSphere x := by
  obtain ⟨Ω₀, Z, _, _, _, _, T, Φ, q, κ, k, hR, h, h0, hq, hμ, ha, ht, hκ, ik, hS, hN⟩ := hf
  intro ℓ hℓ
  have hp := unit_prob hx
  have iκ := hκ.1
  obtain ⟨c, hc⟩ := roots_int h9 hL hC hκ hℓ
  have pS : IsProbabilityMeasure (x.primary.law.map x.sphere) := (Measure.isProbabilityMeasure_map_iff hx.sphere.aemeasurable).2 hp
  have pq : IsProbabilityMeasure (x.primary.law.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 hp
  have e : x.primary.law.map x.sphere = c • exactMeasure ℓ := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have mG : Measurable fun y => ∫⁻ x, refr g x.1.1 ∂κ y :=
      ((refr_measurable hg).comp (measurable_fst.fst : Measurable fun x : CutRecord × ℝ => x.1.1)).lintegral_kernel
    have mg : Measurable fun w : Core Z × S09.SphereMarked => g w.2 := hg.comp measurable_snd
    rw [lintegral_smul_measure, smul_eq_mul, ← hc g hg, ← ha, lintegral_map mG hR, lintegral_map hg hx.sphere]
    have e1 := (lintegral_map (μ := x.primary.law) mg (hq.prodMk hx.sphere)).symm
    refine e1.trans ?_
    rw [hS, Measure.lintegral_compProd mg]
    exact lintegral_congr fun y => drawn_int κ (rootsOf Φ y) hg
  have e2 : c * exactMeasure ℓ univ = 1 := by
    have := congrArg (fun m : Measure S09.SphereMarked => m univ) e
    simpa using this.symm
  rw [e, ENNReal.eq_inv_of_mul_eq_one_left e2]; rfl

/-- **`H23.Gap6a`.** -/
theorem Gap6a_of : CriticalFK.H23.Gap6a :=
  fun h9 hL hC _ _ _ _ _ hx hf => ⟨exact_of h9 hL hC hx hf, fresh_of hx hf⟩

end CriticalFK.P1919
#print axioms CriticalFK.P1919.Gap6a_of
