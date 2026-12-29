import CriticalFK.P607NodeFields
import CriticalFK.P467Ker

/-! The line in a canonical bead is the median rescaling of its raw line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 P468 P467 P25 IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

theorem inner_unstd (s : Side) (n : ℕ) (ψ : HField) :
    innerField s n ψ = unstdField (s.sign * lm4) (beadOrientation (decide (Even n))) ψ := by
  simp only [innerField, unstdField, beadOrientation, decide_eq_true_eq]
  have hs : shift ψ (-(s.sign * S10.heightGap)) = ψ - regular hWin (fun _ => s.sign * lm4) := by
    ext θ
    simp only [shift, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      N25_2.regular_apply (P202.locInt_const _ _) θ, integral_const_mul]
    change ψ θ + -(s.sign * lm4) * ∫ z, θ z = ψ θ - (s.sign * lm4) * ∫ z, θ z
    ring
  rw [hs]
  split_ifs <;> simp

theorem inner_dp (s : Side) (n : ℕ) {a : ℝ} (ha : 0 < a) (ψ : HField) :
    innerField s n (dp a ψ) = dp a (innerField s n ψ) := by
  rw [inner_aff, inner_aff, dp_aff ha]

theorem bead_forces (s : Side) (e : Bool) :
    wl (beadValues s e) (s.sign * lm4) (beadOrientation e) = s.select 0 (-1) ∧
    wr (beadValues s e) (s.sign * lm4) (beadOrientation e) = s.select (-1) 0 := by
  have h : lm4 ≠ 0 := lm4_pos.ne'
  cases s <;> cases e <;> simp [wl, wr, beadValues, beadOrientation, Side.sign, Side.select, h]
  all_goals field_simp; ring

theorem mass_of_G0 {h : HField} (hh : h ∈ G0) : P282.Mass 2 h := by
  have h1 := (fit hh).2 .left
  have h2 := (fit hh).2 .right
  rw [P282.Mass, P285.lenM_univ]
  exact ⟨h1.1.trans_le le_self_add, ENNReal.add_lt_top.2 ⟨h1.2,h2.2⟩⟩

theorem normalized_line {s : Side} {σ : List ℕ} {v : Node} {x : Duo}
    (hn : σ ≠ []) (hv : bead s x σ = some v) (hg : v.duo.1 ∈ G0)
    {ν : Nd} {ω : Om} {a : ℝ} (ha : 0 < a)
    (he : ∀ z ∈ H, v.chart (pt z) = cuttingTree.ch ν ω (pt (a*z)))
    (hline : graphPath 4
      (Word.adjacent (wl (beadValues s (decide (Even σ.length))) (s.sign * lm4)
        (beadOrientation (decide (Even σ.length))))
        (wr (beadValues s (decide (Even σ.length))) (s.sign * lm4)
        (beadOrientation (decide (Even σ.length)))))
      (dilField (Real.exp_pos (nodeLogScale cuttingTree ν x.1 ω))
        (unstdField (s.sign * lm4) (beadOrientation (decide (Even σ.length)))
          (nodeField cuttingTree ν ω x.2))) =
      (ω ν).map (dilation (Real.exp (nodeLogScale cuttingTree ν x.1 ω)))) :
    nodeLine s σ.length v.duo.2 = (ω ν).map (MoT.S16RB.mul (a : ℂ)⁻¹) := by
  have hf : Conf (localCoord (cuttingTree.ch ν ω)) hWin hWin :=
    ⟨(cuttingTree_ok.gd ν ω).diff, (cuttingTree_ok.gd ν ω).injOn,
      fun z hz => ((cuttingTree_ok.gd ν ω).coe hz).1⟩
  obtain ⟨hG,hm⟩ := median_of_bead_scale hn hv hg hf ha he
  have he' : Real.exp (nodeLogScale cuttingTree ν x.1 ω) = a⁻¹ := by
    rw [nodeLogScale_mass (mass_of_G0 hG)]
    exact congrArg Inv.inv hm
  have hψ := (bead_fields hv hf ha he).2
  rw [nodeLine, if_neg (fun h => hn (List.length_eq_zero_iff.1 h)), hψ, inner_dp s _ ha,
    inner_unstd]
  rw [(bead_forces s (decide (Even σ.length))).1,
    (bead_forces s (decide (Even σ.length))).2] at hline
  have ed : dilField (Real.exp_pos (nodeLogScale cuttingTree ν x.1 ω)) = dp a := by
    funext u
    simp only [he']
    exact N5_3Fin.dilField_pull ha (inv_pos.2 ha) u
  rw [ed, he'] at hline
  have em : dilation a⁻¹ = MoT.S16RB.mul (a : ℂ)⁻¹ := by
    unfold dilation MoT.S16RB.mul
    congr 1
    funext z
    show (a⁻¹ : ℝ) * z = (a : ℂ)⁻¹ * z
    rw [Complex.ofReal_inv]
  rw [← em]
  exact hline

end CriticalFK.P607
#print axioms CriticalFK.P607.inner_unstd
