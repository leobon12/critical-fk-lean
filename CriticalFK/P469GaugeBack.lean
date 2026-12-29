import CriticalFK.P469GaugeNest
import IGBlueprint.Lib.N78_MxdFol

/-! Recovering ungauged nested data from a good representative of its orbit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

/-- Equality in the gauge gives the exact ambient dilation between two inputs. -/
theorem gauge_eq_dil {G : Set HField} {x y : Duo}
    (hx : x.1 ∈ G) (hy : y.1 ∈ G) (he : gaugeDuo G x = gaugeDuo G y) :
    y = dilDuo (gaugeRadius x.1 * (gaugeRadius y.1)⁻¹) x := by
  rw [gaugeDuo, ite_eq_left hx, gaugeDuo, ite_eq_left hy] at he
  have H := congrArg (dilDuo (gaugeRadius y.1)⁻¹) he
  rw [dilDuo_mul (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos y.1)),
    dilDuo_mul (gaugeRadius_pos y.1) (inv_pos.2 (gaugeRadius_pos y.1)),
    mul_inv_cancel₀ (gaugeRadius_pos y.1).ne', dilDuo_one] at H
  exact H.symm

/-- Line covariance for the two random normalizations gives covariance for
the dilation between the two representatives. -/
theorem curve_gauge_cancel {A B : Curve} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : A.map (S16RB.mul ((r : ℂ)⁻¹)) = B.map (S16RB.mul ((s : ℂ)⁻¹))) :
    B = A.map (S16RB.mul (((r * s⁻¹ : ℝ) : ℂ)⁻¹)) := by
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hm : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hc : (B.map (S16RB.mul ((s : ℂ)⁻¹))).map (S16RB.mul (s : ℂ)) = B := by
    exact Lib.N78_Mxd.map_cancel (continuous_mulSph (inv_ne_zero hn))
      (continuous_mulSph hn) (S16RB.mul_inv_right hn) B
  have he : S16RB.mul (s : ℂ) ∘ S16RB.mul ((r : ℂ)⁻¹) =
      S16RB.mul (((r * s⁻¹ : ℝ) : ℂ)⁻¹) := by
    funext z
    simp only [Function.comp_apply, S16RB.mul_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_inv_rev, inv_inv]
  calc B = (B.map (S16RB.mul ((s : ℂ)⁻¹))).map (S16RB.mul (s : ℂ)) := hc.symm
    _ = (A.map (S16RB.mul ((r : ℂ)⁻¹))).map (S16RB.mul (s : ℂ)) :=
      congrArg (fun C : Curve => C.map (S16RB.mul (s : ℂ))) h.symm
    _ = A.map (S16RB.mul (s : ℂ) ∘ S16RB.mul ((r : ℂ)⁻¹)) :=
      Lib.N15_8Fin.map_comp (continuous_mulSph (inv_ne_zero hm)) (continuous_mulSph hn)
    _ = _ := congrArg (fun f => A.map f) he

theorem gauge_eq_line {G : Set HField} {x y : Duo}
    (hx : x.1 ∈ G) (hy : y.1 ∈ G) (he : gaugeDuo G x = gaugeDuo G y)
    (hlx : line (dilDuo (gaugeRadius x.1) x).2 =
      (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹)))
    (hly : line (dilDuo (gaugeRadius y.1) y).2 =
      (line y.2).map (S16RB.mul ((gaugeRadius y.1 : ℂ)⁻¹))) :
    line y.2 = (line x.2).map
      (S16RB.mul (((gaugeRadius x.1 * (gaugeRadius y.1)⁻¹ : ℝ) : ℂ)⁻¹)) := by
  rw [gaugeDuo, ite_eq_left hx, gaugeDuo, ite_eq_left hy] at he
  have H := congrArg (fun z : Duo => line z.2) he
  rw [hlx, hly] at H
  exact curve_gauge_cancel (gaugeRadius_pos x.1) (gaugeRadius_pos y.1) H

/-- No regularity hypothesis is needed on the second representative. -/
theorem nestLens_of_same_gauge {G : Set HField} {x y : Duo}
    (hx : x.1 ∈ G) (hy : y.1 ∈ G) (he : gaugeDuo G x = gaugeDuo G y)
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hf : trunkLen .left x < ⊤) (hd : P282.Dil 2 x.1)
    (hlx : line (dilDuo (gaugeRadius x.1) x).2 =
      (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹)))
    (hly : line (dilDuo (gaugeRadius y.1) y).2 =
      (line y.2).map (S16RB.mul ((gaugeRadius y.1 : ℂ)⁻¹))) (s : Side) :
    nestLens s y = nestLens s x := by
  have heq := gauge_eq_dil hx hy he
  have hl := gauge_eq_line hx hy he hlx hly
  let a := gaugeRadius x.1 * (gaugeRadius y.1)⁻¹
  have ha : 0 < a := mul_pos (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos y.1))
  have hl' : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹)) :=
    (congrArg (fun q : Duo => line q.2) heq).symm.trans hl
  exact (congrArg (nestLens s) heq).trans (nestLens_dil_of_good ha hg hf hd hl' s)

end CriticalFK.P469

#print axioms CriticalFK.P469.nestLens_of_same_gauge
