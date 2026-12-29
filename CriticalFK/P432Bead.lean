import CriticalFK.P432Dom
import CriticalFK.P432Test
import QLE.VdMain
import MoT.SRO3A

/-! P432: the bead of weight 3 lies below the bead of weight 2 near its opening mark. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P432
open S41 P291

/-- The difference of the two radial parts. -/
def rd (b b' : TwoSided) (x : ℝ) : ℝ := hat 2 (wedgeDrift 2 3) b x - hat 2 (wedgeDrift 2 2) b' x

theorem log_cont : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
  refine continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 ?_
  rintro rfl
  rcases hz with h | ⟨x, hx, h⟩
  · have : (0 : ℝ) < (0 : ℂ).im := h
    simp at this
  · exact hx (by simpa using h)

theorem ne_zero_of {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < (0 : ℂ).im := hz
  simp at this

theorem shape_diff {b b' : TwoSided} (h : S06O2.GoodTwo b) (h' : S06O2.GoodTwo b') (Y : HField) :
    beadShape 2 3 (b, Y) = beadShape 2 2 (b', Y) + regular hWin fun z => rd b b' (Real.log ‖z‖) := by
  have c1 : ∀ (d : ℝ) {b : TwoSided}, S06O2.GoodTwo b → Continuous (hat 2 d b) := fun d b h => (SRO3.hat_good zero_le_two d h).1
  have lc := log_cont.mono (subset_union_left (s := points hWin) (t := onLine {0}ᶜ))
  have k : ∀ (d : ℝ) {b : TwoSided}, S06O2.GoodTwo b → ContinuousOn (fun z : ℂ => 0 + hat 2 d b (Real.log ‖z‖) - Q 2 * Real.log ‖z‖) (points hWin) := fun d b h =>
    (continuousOn_const.add ((c1 d h).comp_continuousOn lc)).sub (continuousOn_const.mul lc)
  have k2 : ContinuousOn (fun z : ℂ => rd b b' (Real.log ‖z‖)) (points hWin) := ((c1 _ h).comp_continuousOn lc).sub ((c1 _ h').comp_continuousOn lc)
  unfold beadShape beadOf radField
  rw [add_assoc]
  congr 1
  have e := S03S2.reg_add (W := hWin) (S03S2.loc_cont (k (wedgeDrift 2 2) h')) (S03S2.loc_cont k2)
  refine Eq.trans (S03S2.reg_congr fun z _ => ?_) e
  show 0 + hat 2 (wedgeDrift 2 3) b _ - _ = (0 + hat 2 (wedgeDrift 2 2) b' _ - _) + rd b b' _
  unfold rd; ring

theorem rd_bound {b b' : TwoSided} (h : QLE.Vd.Gd b) (h' : QLE.Vd.Gd b') : ∃ C : ℝ, 0 ≤ C ∧
    (∀ x, rd b b' x ≤ -(1 / 4) * |x| + C) ∧ ∀ x, |rd b b' x| ≤ |x| + C := by
  have d3 : wedgeDrift 2 3 = 1 / 2 := by unfold wedgeDrift; norm_num
  have d2 : wedgeDrift 2 2 = 0 := by unfold wedgeDrift; norm_num
  obtain ⟨C₁, h1⟩ := QLE.Vd.hat_bound 2 (c := 1 / 2) (by norm_num) h (ε := 1 / 8) (by norm_num)
  obtain ⟨C₂, h2⟩ := QLE.Vd.hat_bound 2 (c := 0) le_rfl h' (ε := 1 / 8) (by norm_num)
  refine ⟨|C₁| + |C₂|, by positivity, fun x => ?_, fun x => ?_⟩
  all_goals
    unfold rd
    rw [d3, d2]
    have a1 := abs_le.1 (h1 x)
    have a2 := abs_le.1 (h2 x)
    have a3 := le_abs_self C₁
    have a4 := le_abs_self C₂
    have a5 := abs_nonneg x
  · linarith [a1.2, a2.1]
  · rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The radial part is below. -/
theorem below_shape {b b' : TwoSided} (h : QLE.Vd.Gd b) (h' : QLE.Vd.Gd b') (g : S06O2.GoodTwo b) (g' : S06O2.GoodTwo b') (Y : HField) :
    Below (beadShape 2 3 (b, Y)) (beadShape 2 2 (b', Y)) := by
  obtain ⟨C, -, h1, -⟩ := rd_bound h h'
  intro K
  have lc := log_cont.mono (subset_union_left (s := points hWin) (t := onLine {0}ᶜ))
  have c1 : ∀ (d : ℝ) {b : TwoSided}, S06O2.GoodTwo b → Continuous (hat 2 d b) := fun d b h => (SRO3.hat_good zero_le_two d h).1
  have k2 : ContinuousOn (fun z : ℂ => rd b b' (Real.log ‖z‖)) (points hWin) := ((c1 _ g).comp_continuousOn lc).sub ((c1 _ g').comp_continuousOn lc)
  refine ⟨Real.exp (-(4 * |C + K|)), Real.exp_pos _, fun ψ p0 p1 => ?_⟩
  have e : beadShape 2 3 (b, Y) ψ = beadShape 2 2 (b', Y) ψ + ∫ z, rd b b' (Real.log ‖z‖) * ψ z := by
    rw [shape_diff g g', ← S03A2.reg_apply k2]; rfl
  rw [e, sub_eq_add_neg, ← neg_mul, ← integral_const_mul]
  refine add_le_add_right ?_ _
  have i1 : Integrable fun z => rd b b' (Real.log ‖z‖) * ψ z := by
    have hc : Continuous fun z => rd b b' (Real.log ‖z‖) * ψ z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport ψ
      · exact (k2.continuousAt (hWin.isOpen.mem_nhds (ψ.tsupport_subset hz))).mul ψ.contDiff.continuous.continuousAt
      · have : (fun z => rd b b' (Real.log ‖z‖) * ψ z) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with v hv
          rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
        exact continuousAt_const.congr this.symm
    exact hc.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  refine integral_mono i1 ((ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _) fun z => ?_
  show rd b b' (Real.log ‖z‖) * ψ z ≤ -K * ψ z
  by_cases hz : ψ z = 0
  · rw [hz, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (p0 z)
  have hs : z ∈ points hWin := ψ.tsupport_subset (subset_tsupport _ hz)
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of hs)
  have hlt : ‖z‖ < Real.exp (-(4 * |C + K|)) := by
    by_contra h; exact hz (p1 z (not_lt.1 h))
  have h2 : Real.log ‖z‖ < -(4 * |C + K|) := (Real.log_lt_iff_lt_exp h0).2 hlt
  have h3 := h1 (Real.log ‖z‖)
  have h4 := neg_abs_le (Real.log ‖z‖)
  have h5 := le_abs_self (C + K)
  linarith

theorem log_sg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : |Real.log t| ≤ 2 * t ^ (-(1 / 2) : ℝ) := by
  have hl := Real.log_neg h0 h1
  have h2 := Real.add_one_le_exp (-(1 / 2) * Real.log t)
  rw [mul_comm, ← Real.rpow_def_of_pos h0] at h2
  rw [abs_of_neg hl]
  linarith

theorem one_sg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 1 ≤ t ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by norm_num)

theorem test_shape {b b' : TwoSided} (h : QLE.Vd.Gd b) (h' : QLE.Vd.Gd b') (g : S06O2.GoodTwo b) (g' : S06O2.GoodTwo b') {Y : HField}
    {y : ℝ} (hy : y ≠ 0) (T₀ : Sk03.EdgeTest {y}ᶜ (beadShape 2 2 (b', Y))) (T : Sk03.EdgeTest {0}ᶜ (beadShape 2 3 (b, Y))) :
    Sk03.EdgeTest univ (beadShape 2 3 (b, Y)) := by
  obtain ⟨C, hC, -, h1⟩ := rd_bound h h'
  have lc := log_cont.mono (subset_union_left (s := points hWin) (t := onLine {0}ᶜ))
  have c1 : ∀ (d : ℝ) {b : TwoSided}, S06O2.GoodTwo b → Continuous (hat 2 d b) := fun d b h => (SRO3.hat_good zero_le_two d h).1
  have k2 : ContinuousOn (fun z : ℂ => rd b b' (Real.log ‖z‖)) (points hWin) := ((c1 _ g).comp_continuousOn lc).sub ((c1 _ g').comp_continuousOn lc)
  refine test_cross hy T₀ T (shape_diff g g' Y) k2 (C := 2 + C) (by positivity) fun z hz hz1 => ?_
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of hz)
  refine (h1 _).trans ?_
  have a1 := log_sg h0 hz1
  have a2 := mul_le_mul_of_nonneg_left (one_sg h0 hz1) hC
  show _ ≤ (2 + C) * ‖z‖ ^ (-(1 / 2) : ℝ)
  linarith

/-- **The length of the bead of weight 3 across its mark.** -/
theorem shape_cross {b b' : TwoSided} (h : QLE.Vd.Gd b) (h' : QLE.Vd.Gd b') (g : S06O2.GoodTwo b) (g' : S06O2.GoodTwo b') {Y : HField}
    {y : ℝ} (hy : y ≠ 0) (H₀ : CG {y}ᶜ (beadShape 2 2 (b', Y))) (H : CG {0}ᶜ (beadShape 2 3 (b, Y))) :
    CG univ (beadShape 2 3 (b, Y)) ∧ S04.boundaryCritical hWin univ (beadShape 2 3 (b, Y)) = cr (beadShape 2 3 (b, Y)) :=
  cg_cross hy H₀ H (below_shape h h' g g' Y) (test_shape h h' g g' hy (H₀.good 0).test (H.good 0).test)

end CriticalFK.P432
