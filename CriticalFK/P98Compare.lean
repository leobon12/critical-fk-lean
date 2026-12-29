import MoT.S04C1G
import MoT.S03A4
import MoT.S03A2M

/-! P98: one lateral field against the same field with a bounded radial part; flat sectors. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98

/-! ## One field -/

theorem rad_cont (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) :=
  (S03S2.log_cont X).mono S03S2.half_edge

theorem lat_as_free (γ : ℝ) (Y : HField) (X : C(ℝ, ℝ)) :
    latField γ Y = (Y + S03F3.radFld hWin X) + regular hWin fun z => S03A6B.lg γ z + -X (Real.log ‖z‖) := by
  have h1 : ContinuousOn (S03A6B.lg γ) (points hWin) := S03A6B.lg_cont S03A6B.half_ne0'
  have h2 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := (rad_cont X).mono subset_union_left
  have h3 : regular hWin (fun z => S03A6B.lg γ z + -X (Real.log ‖z‖)) =
      regular hWin (S03A6B.lg γ) + -regular hWin fun z => X (Real.log ‖z‖) := by
    rw [← S03S2.reg_neg (S03S2.loc_cont h2)]
    exact S03S2.reg_add (S03S2.loc_cont h1) (S03S2.loc_cont h2.neg)
  rw [S03A6B.latField_eq, h3]
  unfold S03F3.radFld
  abel

theorem band_log' {E : Type} [Norm E] {x : ℝ} {z : E} (hz : z ∈ S04C1.bd E x) : Real.log ‖z‖ ∈ Icc x (x + 1) := by
  have hn : 0 < ‖z‖ := (Real.exp_pos x).trans_le hz.1
  exact ⟨(Real.le_log_iff_exp_le hn).2 hz.1, (Real.log_le_iff_le_exp hn).2 hz.2⟩

theorem gamma_charge {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 ≤ γ * Q γ ∧ γ * Q γ ≤ 4 := by
  have he : γ * Q γ = 2 + γ ^ 2 / 2 := by
    unfold Q QuantumZipper.Qc
    field_simp [hγ.1.ne']
  rw [he]
  constructor <;> nlinarith [hγ.1, hγ.2, sq_nonneg γ]

theorem density_bound {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {M : ℕ} {X : C(ℝ, ℝ)} (hX : ∀ s ∈ Icc (-4 : ℝ) (-3), |X s| ≤ M) {z : ℂ}
    (hz : Real.log ‖z‖ ∈ Icc (-4 : ℝ) (-3)) : γ * (S03A6B.lg γ z + -X (Real.log ‖z‖)) ≤ 16 + 2 * M := by
  have h1 := gamma_charge hγ
  have h2 := abs_le.1 (hX _ hz)
  have h3 : γ * (S03A6B.lg γ z + -X (Real.log ‖z‖)) = γ * Q γ * (-Real.log ‖z‖) + γ * -X (Real.log ‖z‖) := by
    unfold S03A6B.lg; ring
  have h4 : γ * Q γ * (-Real.log ‖z‖) ≤ 4 * 4 := mul_le_mul h1.2 (by linarith [hz.1]) (by linarith [hz.2]) (by norm_num)
  have h5 : γ * -X (Real.log ‖z‖) ≤ 2 * M := by
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith [h2.1, hγ.1, hγ.2]
  linarith

theorem area_cmp {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {M : ℕ} {X : C(ℝ, ℝ)} (hX : ∀ s ∈ Icc (-4 : ℝ) (-3), |X s| ≤ M) {Y : HField}
    (H : AreaGood γ Y) {A : Set ℂ} (hA : MeasurableSet A) (hAb : A ⊆ S04C1.bd ℂ (-4)) :
    qArea γ (latField γ Y) A ≤ ENNReal.ofReal (Real.exp (16 + 2 * M)) * qArea γ (Y + S03F3.radFld hWin X) A := by
  have h1 : ContinuousOn (S03A6B.lg γ) (points hWin) := S03A6B.lg_cont S03A6B.half_ne0'
  have h2 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := (rad_cont X).mono subset_union_left
  have h4 := (S03A2M.area_add hγ (S03A2M.area_add hγ H h2).1 (u := fun z => S03A6B.lg γ z + -X (Real.log ‖z‖)) (h1.add h2.neg)).2
  rw [lat_as_free γ Y X]
  refine (congrArg (fun m : Measure ℂ => m A) h4).le.trans ?_
  refine S03A6B.dens_le hA fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 := band_log' (hAb hz)
  exact density_bound hγ hX ⟨h3.1, by linarith [h3.2]⟩

theorem edge_cmp {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {M : ℕ} {X : C(ℝ, ℝ)} (hX : ∀ s ∈ Icc (-4 : ℝ) (-3), |X s| ≤ M) {Y : HField}
    (H : EdgeGood γ {0}ᶜ Y) :
    qLen γ (latField γ Y) (S04C1.bd ℝ (-4)) ≤
      ENNReal.ofReal (Real.exp (16 + 2 * M)) * qLen γ (Y + S03F3.radFld hWin X) (S04C1.bd ℝ (-4)) := by
  have h1 : ContinuousOn (S03A6B.lg γ) (points hWin ∪ onLine {0}ᶜ) := S03A6B.lg_cont S03A6B.half_ne0
  have h2 := rad_cont X
  have h5 := (A2d_of hγ S03A6B.flat0 (A2d_of hγ S03A6B.flat0 H h2).1
    (u := fun z => S03A6B.lg γ z + -X (Real.log ‖z‖)) (h1.add h2.neg)).2
  rw [S04C1.qLen_eq, S04C1.qLen_eq, lat_as_free γ Y X]
  refine (congrArg (fun m : Measure ℝ => m (S04C1.bd ℝ (-4))) h5).le.trans ?_
  refine S03A6B.dens_le (isClosed_Icc.preimage continuous_norm).measurableSet fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 := band_log' hx
  have h4 := density_bound hγ hX (z := (x : ℂ)) (by rw [Complex.norm_real]; exact ⟨h3.1, by linarith [h3.2]⟩)
  have h5 : (0 : ℝ) ≤ 16 + 2 * M := by positivity
  have e : γ / 2 * (S03A6B.lg γ (x : ℂ) + -X (Real.log ‖(x : ℂ)‖)) =
      (γ * (S03A6B.lg γ (x : ℂ) + -X (Real.log ‖(x : ℂ)‖))) / 2 := by ring
  show γ / 2 * (S03A6B.lg γ (x : ℂ) + -X (Real.log ‖(x : ℂ)‖)) ≤ _
  rw [e]; linarith

/-! ## Dilations -/

/-- The part of the half-plane near the real line, seen from the origin. -/
def flat (θ : ℝ) : Set ℂ := {z | z.im ≤ θ * ‖z‖}

theorem measurableSet_flat (θ : ℝ) : MeasurableSet (flat θ) :=
  measurableSet_le Complex.measurable_im (measurable_norm.const_mul θ)

theorem flat_one : flat 1 = univ := eq_univ_of_forall fun z => by
  show z.im ≤ 1 * ‖z‖
  rw [one_mul]; exact Complex.im_le_norm z

theorem dil_flat {a θ : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ flat θ) : S03A6B.dil a z ∈ flat θ := by
  have h : z.im ≤ θ * ‖z‖ := hz
  show (S03A6B.dil a z).im ≤ θ * ‖S03A6B.dil a z‖
  rw [S03A6B.norm_dil ha, S03A6B.dil, Complex.im_ofReal_mul]
  nlinarith

end CriticalFK.P98
