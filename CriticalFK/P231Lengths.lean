import CriticalFK.P231Critical
import CriticalFK.P100Rem
import CriticalFK.P104Test

/-! P231: corresponding critical parents have the same side lengths of the remaining disk, at
every time where both remaining disks have their intrinsic boundary measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap)
open P100 (Cov Scaled Fine2 Cuts Fair hc pc state)

variable {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

/-- The dilation of the half-plane as an automorphism of the disk. -/
theorem exists_dil {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ : DiskAut, autMap δ 1 = 1 ∧ autMap δ (-1) = -1 ∧
    ∀ w ∈ QuantumZipper.H, autMap δ (S04.cayley w) = S04.cayley ((ρ : ℂ) * w) := by
  have hx : ‖(-1 : ℂ)‖ = 1 := by simp
  have hm1 : ‖Complex.I‖ = 1 := Complex.norm_I
  have hm : 0 < Complex.I.im := by simp
  refine ⟨P110.aut hx hm1 hm hρ, by rw [P110.aut_one]; simp, P110.aut_neg_one hx hm1 hm hρ,
    fun w hw => ?_⟩
  have hw0 : 0 < w.im := hw
  have h1 := P100.cayley_inside hw
  rw [P110.aut_apply hx hm1 hm hρ h1.le (P101.cayley_ne_one _), P101.uncayley_cayley hw0.le]
  refine P106.cayley_mo ?_
  rw [Complex.im_ofReal_mul]; exact mul_nonneg hρ.le hw0.le

/-- The explicit charts of the two remaining components. -/
theorem move_hc (k : Cov 2 A c d d') (sc : Scaled c g g') (hg : P106.Gen g) (hg' : P106.Gen g')
    (s : ℝ≥0) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    autMap A (hc d' g' s w) = hc d g (c * s) ((Real.sqrt c : ℂ) * w) := by
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast sc.pos)
  have h1 := k.chart _ (le_of_lt (show 0 < Complex.im _ from (P106.inv_mem hg' s hw).1))
  unfold P100.hc P100.pc
  rw [h1]
  congr 1
  rw [P100.drv_scale sc, QuantumZipper.RS.fwdMapInv_scale hg.drv_cont hg.drv_zero hsq
    s.coe_nonneg hw, Real.sq_sqrt c.coe_nonneg, NNReal.coe_mul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hsq.ne')]

/-- The recorded remaining disks differ by an automorphism, which carries the marks. -/
theorem state_twin (k : Cov 2 A c d d') (sc : Scaled c g g') (hg : Fine2 g) (hg' : Fine2 g')
    (s : ℝ≥0) : ∃ ψ : DiskAut,
    (∀ z : ℂ, ‖z‖ ≤ 1 → componentChart (targetComponent d g (c * s)) (autMap ψ z) =
      autMap A (componentChart (targetComponent d' g' s) z)) ∧
    unitField 2 (state 2 d' g' s).1.1 =
      chg 2 IGBlueprint.dWin (autMap ψ) (unitField 2 (state 2 d g (c * s)).1.1) ∧
    autMap ψ (state 2 d' g' s).1.2 = (state 2 d g (c * s)).1.2 ∧
    autMap ψ (state 2 d' g' s).2 = (state 2 d g (c * s)).2 ∧
    ‖(state 2 d' g' s).1.2‖ = 1 ∧ ‖(state 2 d' g' s).2‖ = 1 ∧
    (state 2 d' g' s).1.2 ≠ (state 2 d' g' s).2 := by
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast sc.pos)
  have hF := P100.target_chart k.marks hg.gen (c * s)
  have hF' := P100.target_chart k.marks' hg'.gen s
  have hU := P100.target_sub d g k.marks hg.fair (c * s)
  have hU' := P100.target_sub d' g' k.marks' hg'.fair s
  obtain ⟨ψ, hψ⟩ := P100.chart_aut A hF hF' hU' (k.target sc hg.fair s)
  obtain ⟨θ', hθ'⟩ := P100.chart_theta k.marks' hg'.gen s
  obtain ⟨δ, d1, d2, d3⟩ := exists_dil (inv_pos.2 hsq)
  have key : ∀ w ∈ QuantumZipper.H, componentChart (targetComponent d g (c * s))
      (autMap (P88.autM ψ (P88.autM θ' δ)) (S04.cayley w)) = hc d g (c * s) w := by
    intro w hw
    have hw' : ((Real.sqrt c)⁻¹ : ℝ) * w ∈ QuantumZipper.H := by
      show 0 < Complex.im _
      rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hsq) hw
    have h1 := (P100.cayley_inside hw).le
    have h2 := (P100.cayley_inside hw').le
    rw [P88.autM_map _ _ h1, P88.autM_map _ _ h1, d3 w hw, hψ _ (P100.aut_le θ' h2), hθ' _ hw',
      move_hc k sc hg.gen hg'.gen s hw', ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsq.ne', Complex.ofReal_one, one_mul]
  have n1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have n2 : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  have t1 := P100.state_target (γ := 2) k.marks hg.gen (c * s) key
  have t2 := P100.state_target (γ := 2) k.marks' hg'.gen s hθ'
  have s1 := P100.state_source (γ := 2) k.marks hg.gen (c * s) key
  have s2 := P100.state_source (γ := 2) k.marks' hg'.gen s hθ'
  rw [P88.autM_map _ _ n1, P88.autM_map _ _ n1, d1] at t1
  rw [P88.autM_map _ _ n2, P88.autM_map _ _ n2, d2] at s1
  refine ⟨ψ, hψ, P100.child_unit (γ := 2) hF hU hF' hU' k.field hψ, by rw [s1, s2],
    by rw [t1, t2], ?_, ?_, ?_⟩
  · rw [s2]; exact P88.autMap_circle θ' (by simp)
  · rw [t2]; exact P88.autMap_circle θ' (by simp)
  · rw [s2, t2]
    intro e
    have := P100.aut_inj θ' n2 n1 e
    norm_num at this

/-- **The side lengths agree** where both remaining disks are intrinsic. -/
theorem split_twin (k : Cov 2 A c d d') (sc : Scaled c g g') (hg : Fine2 g) (hg' : Fine2 g')
    (s : ℝ≥0) (h1 : Intr (state 2 d g (c * s)).1.1) (h2 : Intr (state 2 d' g' s).1.1) :
    splitAt 2 d g (c * s) = splitAt 2 d' g' s := by
  obtain ⟨ψ, -, hu, es, et, n1, n2, hne⟩ := state_twin k sc hg hg' s
  have hb := h1.boundary h2 hu
  have hm := h1.mass h2 hu
  have ha := P104.arc_mass ψ h2.circle n1 n2 hne
  rw [← hb, es, et] at ha
  have ex : (S04.arcMeasure ((state 2 d g (c * s)).1.1.2.2 : Measure ℂ) (state 2 d g (c * s)).1.2
      (state 2 d g (c * s)).2 univ) = S04.arcMeasure ((state 2 d' g' s).1.1.2.2 : Measure ℂ)
        (state 2 d' g' s).1.2 (state 2 d' g' s).2 univ := by
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]; exact ha
  have e1 : ∀ (d : MarkedD) (g : Geometry) (s : ℝ≥0), splitAt 2 d g s =
      ((S04.arcMeasure ((state 2 d g s).1.1.2.2 : Measure ℂ) (state 2 d g s).1.2
        (state 2 d g s).2 univ).toReal, (((state 2 d g s).1.1.2.2 : Measure ℂ) univ).toReal -
        (S04.arcMeasure ((state 2 d g s).1.1.2.2 : Measure ℂ) (state 2 d g s).1.2
          (state 2 d g s).2 univ).toReal) := fun _ _ _ => rfl
  rw [e1, e1, ex, hm]

end CriticalFK.P231
