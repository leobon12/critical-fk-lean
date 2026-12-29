import CriticalFK.P468NodeScale

/-! The normalized bead line in the geometric chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.Anc MoT.S16RB IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

theorem regular_const_apply (c : ℝ) (Φ : HTest) :
    regular hWin (fun _ => c) Φ = c * mass Φ := by
  rw [N25_2.regular_apply (P202.locInt_const c _), integral_const_mul]
  rfl

theorem pull_unstd {F : ℂ → ℂ} (hF : Conf F hWin hWin) (s σ : ℝ) (ψ : HField) :
    pullAdd hWin F (fun _ => 0) (unstdField s σ ψ) =
      unstdField s σ (pullAdd hWin F (fun _ => 0) ψ) := by
  obtain ⟨P, hm, hp⟩ := PlaneTurn.pullAdd_formula hF.diff hF.inj hF.maps
  ext Φ
  rw [hp _ continuousOn_const]
  change σ * (ψ (P Φ) - regular hWin (fun _ => s) (P Φ)) + (∫ z, 0 * Φ z) =
    σ * (pullAdd hWin F (fun _ => 0) ψ Φ - regular hWin (fun _ => s) Φ)
  rw [hp _ continuousOn_const, regular_const_apply, regular_const_apply, hm]
  simp

theorem innerField_unstd (s : Side) (n : ℕ) (ψ : HField) :
    innerField s n ψ = unstdField (s.sign * lm4) (beadOrientation (decide (Even n))) ψ := by
  by_cases he : Even n
  · simp only [innerField, he, ↓reduceIte, decide_true, beadOrientation]
    ext Φ
    change shift ψ (-(s.sign * lm4)) Φ = 1 * (ψ Φ - regular hWin (fun _ => s.sign * lm4) Φ)
    rw [N21_2.shift_apply_window, regular_const_apply]
    ring
  · simp only [innerField, he, ↓reduceIte, decide_false, beadOrientation]
    ext Φ
    change -(shift ψ (-(s.sign * lm4)) Φ) = -1 * (ψ Φ - regular hWin (fun _ => s.sign * lm4) Φ)
    rw [N21_2.shift_apply_window, regular_const_apply]
    ring

theorem bead_wl (s : Side) (e : Bool) :
    wl (beadValues s e) (s.sign * lm4) (beadOrientation e) = s.select 0 (-1) := by
  cases s <;> cases e <;>
    simp [wl, beadValues, beadOrientation, Side.sign, Side.select, lm4_pos.ne'] <;>
      field_simp <;> ring

theorem bead_wr (s : Side) (e : Bool) :
    wr (beadValues s e) (s.sign * lm4) (beadOrientation e) = s.select (-1) 0 := by
  cases s <;> cases e <;>
    simp [wr, beadValues, beadOrientation, Side.sign, Side.select, lm4_pos.ne'] <;>
      field_simp <;> ring

theorem matched_innerField {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : bead s x σ = some v) {ν : Nd} {ω : Om} {a : ℝ} (ha : 0 < a)
    (he : ChartMatch v.chart (cuttingTree.ch ν ω) a) :
    innerField s σ.length v.duo.2 =
      dilField (inv_pos.2 ha)
        (unstdField (s.sign * lm4) (beadOrientation (decide (Even σ.length)))
          (nodeField cuttingTree ν ω x.2)) := by
  have hg := gd_conf_half (cuttingTree_ok.gd ν ω)
  have hh := (bead_auxCharted s x σ hv).trans (he.aux hg ha x.2)
  rw [innerField_unstd, hh, N5_3.dilField_eq_pullAdd]
  simp only [inv_inv]
  exact (pull_unstd (conf_mul_half ha) _ _ _).symm

theorem bead_line_match {s : Side} {x : Duo}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ : List ℕ} (hσ : σ ≠ []) {v : Node} (hv : bead s x σ = some v)
    {ν : Nd} {ω : Om} {a : ℝ} (ha : 0 < a)
    (he : ChartMatch v.chart (cuttingTree.ch ν ω) a)
    (hline : graphPath 4
      (Word.adjacent (wl (beadValues s (decide (Even σ.length))) (s.sign * lm4) (beadOrientation (decide (Even σ.length))))
        (wr (beadValues s (decide (Even σ.length))) (s.sign * lm4) (beadOrientation (decide (Even σ.length)))))
      (dilField (Real.exp_pos (nodeLogScale cuttingTree ν x.1 ω))
        (unstdField (s.sign * lm4) (beadOrientation (decide (Even σ.length))) (nodeField cuttingTree ν ω x.2))) =
      (ω ν).map (dilation (Real.exp (nodeLogScale cuttingTree ν x.1 ω)))) :
    nodeLine s σ.length v.duo.2 = (ω ν).map (mul (a : ℂ)⁻¹) := by
  have hn : σ.length ≠ 0 := by
    cases σ with
    | nil => exact (hσ rfl).elim
    | cons k σ => simp
  have hs := bead_match_scale hg hσ hv ha he
  simp only [hs, bead_wl, bead_wr] at hline
  rw [nodeLine, if_neg hn, matched_innerField hv ha he]
  convert hline using 1
  rw [← Complex.ofReal_inv]
  rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.bead_line_match
