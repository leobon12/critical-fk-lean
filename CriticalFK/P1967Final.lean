import CriticalFK.P1967Point
import CriticalFK.P1967Push
import CriticalFK.P1967Shape

/-! P1967, the end: **every scene is well formed** (`P1942.Gap5`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1967
open ST2 (HMinusOne localField scalarPlane_spec hOneTest dividedTest ground)
open S08 P495 P1699 P1942
open S10 (AuxiliaryField)

/-- **No part at a point**, for the field of a sphere in a conformal chart of the disk. -/
theorem noPoint (H : HMinusOne) (q : ℝ) {f : ℂ → ℂ} (cf : MoT.Conf f dWin ⊤) {z₀ : ℂ} (hz : z₀ ∈ points dWin) :
    S11.NoPointPart (MoT.chg 2 dWin f (localField q H)) z₀ := by
  intro φ χ hχ hc
  choose θ hθ using fun ε : ℝ => P231.exists_cut φ hχ z₀ ε
  choose Θ hΘ hΘs using fun ε => Lib.N21_2Fin.exists_push cf.diff cf.inj cf.maps (θ ε)
  obtain ⟨C₀, C₁, L, hL, h1⟩ := push_shape cf hz φ hχ hc hθ hΘ
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, _ := h1.mono fun ε h => energy_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hL
  have t1 := weak_zero H (h2.mono fun _ h => h.1) (h2.mono fun _ h => h.2)
  let u : ℂ → ℝ := fun w => (q / 2) * Real.log (ground w)
  have hu : Continuous u := continuous_const.mul (P10.ground_continuous.log fun z => (P10.ground_pos z).ne')
  have t2 := cut_integral φ hχ hc hθ (a := fun z => u (f z)) (hu.comp_continuousOn cf.diff.continuousOn)
  have t3 := cut_integral φ hχ hc hθ (cf.corr_cont 2)
  have t := (t1.add t2).add t3
  rw [add_zero, add_zero] at t
  refine t.congr fun ε => ?_
  rw [P231.asTest_of (θ ε) (hθ ε)]
  refine Eq.trans ?_ ((hΘ ε).apply cf.diff cf.inj cf.maps (cf.corr_cont 2) (localField q H)).symm
  congr 1
  rw [← (hΘ ε).integral cf.diff cf.inj cf.maps u, ← scalarPlane_spec H (Θ ε)]
  change _ = ST2.scalarPlane H (Θ ε) + regular ⊤ u (Θ ε)
  rw [Lib.N25_2.regular_apply (hu.locallyIntegrable.locallyIntegrableOn _)]

/-- **Every scene is well formed.** -/
theorem Gap5_of : CriticalFK.P1942.Gap5 := by
  intro J F hJ hF
  have := hJ.sigma
  have mr : Measurable fun y : Cast => (y.1.1.1.1.1,y.1.1.2) := by fun_prop
  have g1 : ∀ᵐ v ∂J ⊗ₘ freeMarks, RecordGood v.1 :=
    P599.ae_fst_compProd J freeMarks (hJ.good.mono fun _ h => h.2)
  have a := ae_of_ae_map mr.aemeasurable (hF.records.ae_le (g1.and hJ.good'))
  filter_upwards [a, hF.frame, hF.reads] with y ha hf hv
  refine shape_of ha.1 ha.2 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hv fun b z hz => ?_
  obtain ⟨M, φ, cφ, e⟩ := cut_unit (ha.2.cut b)
  have k := noPoint (ST2.recoordinate (ST2.QGamma 2) (here y.1).1.1.1 M) (ST2.QGamma 2) cφ hz
  exact (congrArg (fun h => S11.NoPointPart h z) e).mpr k

end CriticalFK.P1967
#print axioms CriticalFK.P1967.Gap5_of
