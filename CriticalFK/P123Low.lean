import CriticalFK.P123Path
import CriticalFK.S04Statements2
import MoT.S04C1E
import MoT.S03S2G

/-!
# P123: inverse moments of the length of the lateral field near the point 3
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P123

open CriticalFK.S04

/-! ## Elementary -/

theorem mul_le_sq (x y : ℝ≥0∞) : x * y ≤ x ^ (2 : ℝ) + y ^ (2 : ℝ) := by
  have h : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z * z := fun z => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]
  rw [h, h]
  rcases le_total x y with h | h
  · exact (mul_le_mul_left h y).trans le_add_self
  · exact (mul_le_mul_right h x).trans le_self_add

/-- A lower bound for `L` is an upper bound for its negative power. -/
theorem low_pow {A N L : ℝ≥0∞} {q : ℝ} (hq : 0 < q) (h0 : A ≠ 0) (h1 : A ≠ ⊤) (h : N ≤ A * L) :
    L ^ (-q) ≤ A ^ q * N ^ (-q) := by
  have a0 : A ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) h1).ne'
  have a1 : A ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le h1
  have h2 : N ^ q ≤ A ^ q * L ^ q := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]; exact ENNReal.rpow_le_rpow h hq.le
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  calc (L ^ q)⁻¹ = A ^ q * (A ^ q * L ^ q)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl a0) (Or.inl a1), ← mul_assoc, ENNReal.mul_inv_cancel a0 a1, one_mul]
    _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.2 h2) _

theorem sub_mem' {γ : ℝ} (h : Subcritical γ) : γ ∈ Ioo (0 : ℝ) 2 :=
  ⟨(Real.sqrt_nonneg _).trans_lt h.1, h.2⟩

theorem Q_half {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 ≤ γ / 2 * Q γ ∧ γ / 2 * Q γ ≤ 2 := by
  have h : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
    unfold Q QuantumZipper.Qc
    field_simp [hγ.1.ne']
    ring
  rw [h]
  constructor <;> nlinarith [hγ.1, hγ.2]

/-! ## The interval -/

abbrev J3 : Set ℝ := Ioo (5 / 2) (7 / 2)

theorem J3_sub : J3 ⊆ I3 := Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem I3_sub : I3 ⊆ ({0}ᶜ : Set ℝ) := by
  rintro t ht rfl
  have := ht.1
  norm_num at this

/-- The normalized length of the lateral field in the interval. -/
def latLen (γ : ℝ) (Y : HField) : ℝ≥0∞ := boundaryBelow γ ({0}ᶜ : Set ℝ) (latField γ Y) J3

theorem latLen_eq (γ : ℝ) (Y : HField) :
    latLen γ Y = (ENNReal.ofReal (gap γ))⁻¹ * edgeLen γ {0}ᶜ (latField γ Y) J3 := rfl

theorem aem_latLen (γ : ℝ) : AEMeasurable (latLen γ) (gaussField hWin latH) := by
  have h : Measurable fun h : HField => (ENNReal.ofReal (gap γ))⁻¹ * edgeLen γ {0}ᶜ h J3 :=
    ((Measure.measurable_coe measurableSet_Ioo).comp (S03A2M.edge_borel γ S04C1.flat0).1).const_mul _
  exact h.comp_aemeasurable (S04C1.aem_lat γ)

/-- **Comparison at one sample.** -/
theorem lat_ge {γ p : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hp : 0 < p) {Z : Fld B3} {u : ℂ → ℝ} {R : C(ℝ, ℝ)}
    {Y : HField} {D E : ℝ≥0∞} (hu : ContinuousOn u (Metric.ball ((3 : ℝ) : ℂ) 1))
    (hY : restrictField H3 Y = S03F1.evenFld H3 Z + regular H3 fun z => S03S2.evenFn u z - R (Real.log ‖z‖))
    (hD : ∀ w ∈ Metric.closedBall ((3 : ℝ) : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (p * |u w|)) ≤ D)
    (hE : ∀ t ∈ Icc (0 : ℝ) 2, ENNReal.ofReal (Real.exp (p * |R t|)) ≤ E)
    (hZ : Sk03.EdgeGood γ I3 (S03F1.evenFld H3 Z)) (hb : S04C1.Base γ Y)
    (hDt : D ≠ ⊤) (hEt : E ≠ ⊤) :
    boundaryBelow γ I3 (S03F1.evenFld H3 Z) J3 ≤
      ENNReal.ofReal (Real.exp 4) * (D ^ (2 / p) * E ^ (1 / p)) * latLen γ Y := by
  have hle : H3 ≤ hWin := inf_le_right
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp 4) * (D ^ (2 / p) * E ^ (1 / p)) with hA
  have c1 : ContinuousOn (fun z : ℂ => S03S2.evenFn u z - R (Real.log ‖z‖)) (Metric.ball ((3 : ℝ) : ℂ) 1) :=
    (S03S2.evenFn_cont S03S2.ball_star hu).sub ((S03S2.log_cont R).mono ball_nz)
  have c2 : ContinuousOn (fun z : ℂ => (0 : ℝ) - Q γ * Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    S03S2.rad_cont continuous_const (Q γ)
  have c2' : ContinuousOn (fun z : ℂ => (0 : ℝ) - Q γ * Real.log ‖z‖) (points hWin) :=
    c2.mono fun z hz => S03S2.half_nz hz
  let w : ℂ → ℝ := fun z => (S03S2.evenFn u z - R (Real.log ‖z‖)) + (0 - Q γ * Real.log ‖z‖)
  have cw : ContinuousOn w (Metric.ball ((3 : ℝ) : ℂ) 1) := c1.add (c2.mono ball_nz)
  have hin : points H3 ⊆ Metric.ball ((3 : ℝ) : ℂ) 1 := subset_union_left.trans closed_sub
  have e1 : restrictField H3 (latField γ Y) = S03F1.evenFld H3 Z + regular H3 w := by
    show restrictField H3 (Y + regular hWin fun z => (0 : ℝ) - Q γ * Real.log ‖z‖) = _
    rw [S03S2.rest_add hle, S03S2.rest_reg hle (S03S2.loc_cont c2'), hY, add_assoc,
      ← S03S2.reg_add (S03S2.loc_cont (c1.mono hin)) (S03S2.loc_cont (c2'.mono fun z hz => hle hz))]
  have e2 : edgeLen γ I3 (restrictField H3 (latField γ Y)) J3 = edgeLen γ {0}ᶜ (latField γ Y) J3 := by
    rw [(S03A2.edge_local hle (S03A9A.flat_half 3 1) I3_sub hb.edge.self).2,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 J3_sub]
  have key : ∀ t ∈ J3, A⁻¹ ≤ ENNReal.ofReal (Real.exp (γ / 2 * w t)) := by
    intro t ht
    have hB : (t : ℂ) ∈ Metric.ball ((3 : ℝ) : ℂ) 1 := S03A9A.real_ball.2 (J3_sub ht)
    have hC : (t : ℂ) ∈ Metric.closedBall ((3 : ℝ) : ℂ) (1 / 2) := by
      rw [mem_closedBall_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hl := log_window hB
    have h1 := hD _ hC
    have h2 := hE _ hl
    set L := Real.log ‖(t : ℂ)‖ with hL
    have d1 : ENNReal.ofReal (Real.exp (2 * |u t|)) ≤ D ^ (2 / p) := by
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h1 (by positivity))
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; field_simp
    have d2 : ENNReal.ofReal (Real.exp |R L|) ≤ E ^ (1 / p) := by
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h2 (by positivity))
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; field_simp
    have hv : S03S2.evenFn u t = (√2)⁻¹ * 2 * u t := by
      unfold S03S2.evenFn
      rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; ring
    have hv' : |S03S2.evenFn u t| ≤ 2 * |u t| := by
      rw [hv, abs_mul, abs_of_nonneg (by positivity)]
      have : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
      nlinarith [abs_nonneg (u t)]
    have hq := Q_half hγ
    have hg : 0 < γ / 2 := by linarith [hγ.1]
    have hg1 : γ / 2 ≤ 1 := by linarith [hγ.2]
    have hx : -(γ / 2 * w t) ≤ 4 + (2 * |u t| + |R L|) := by
      have f1 : -(γ / 2 * S03S2.evenFn u t) ≤ 2 * |u t| := by
        have := neg_abs_le (S03S2.evenFn u t)
        nlinarith [abs_nonneg (S03S2.evenFn u t)]
      have f2 : γ / 2 * R L ≤ |R L| := by
        have := le_abs_self (R L)
        nlinarith [abs_nonneg (R L)]
      have f3 : γ / 2 * Q γ * L ≤ 4 := by nlinarith [hl.1, hl.2, hq.1, hq.2]
      have : -(γ / 2 * w t) = -(γ / 2 * S03S2.evenFn u t) + γ / 2 * R L + γ / 2 * Q γ * L := by
        simp only [w, ← hL]; ring
      rw [this]; linarith
    have e : ENNReal.ofReal (Real.exp (γ / 2 * w t)) = (ENNReal.ofReal (Real.exp (-(γ / 2 * w t))))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
    rw [e, ENNReal.inv_le_inv]
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)).trans ?_
    rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (mul_le_mul' d1 d2) _
  have hA0 : A ≠ 0 := by
    have hc : ((3 : ℝ) : ℂ) ∈ Metric.closedBall ((3 : ℝ) : ℂ) (1 / 2) :=
      Metric.mem_closedBall_self (by norm_num)
    have d0 : 0 < D := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hD _ hc)
    have e0 : 0 < E := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hE 0 ⟨le_rfl, zero_le_two⟩)
    have h4 : ENNReal.ofReal (Real.exp 4) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    refine mul_ne_zero h4 (mul_ne_zero ?_ ?_)
    · exact (ENNReal.rpow_pos_of_nonneg d0 (by positivity)).ne'
    · exact (ENNReal.rpow_pos_of_nonneg e0 (by positivity)).ne'
  have ht : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hDt) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt))
  have h5 : A⁻¹ * edgeLen γ I3 (S03F1.evenFld H3 Z) J3 ≤ edgeLen γ {0}ᶜ (latField γ Y) J3 := by
    rw [← e2, e1, S03A9A.edge_add (S03A9A.flat_half 3 1) hZ (cw.mono closed_sub)]
    exact S03A9A.dens_ge measurableSet_Ioo key
  have h6 : edgeLen γ I3 (S03F1.evenFld H3 Z) J3 ≤ A * edgeLen γ {0}ᶜ (latField γ Y) J3 := by
    calc _ = A * (A⁻¹ * edgeLen γ I3 (S03F1.evenFld H3 Z) J3) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 ht, one_mul]
      _ ≤ _ := mul_le_mul_right h5 _
  rw [latLen_eq, boundaryBelow, Measure.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right h6 _

end CriticalFK.P123
