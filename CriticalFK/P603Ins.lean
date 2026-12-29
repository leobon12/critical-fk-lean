import CriticalFK.P603Key

/-! P603: turned by a uniform angle, the marked disk is the free field with three insertions (`E1_insert`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.S04

attribute [local irreducible] chg

variable {γ : ℝ}

/-- Insertions at 0 and at two points. -/
def ins2 (γ : ℝ) (p : ℂ × ℂ) (z : ℂ) : ℝ := -γ * Real.log ‖z‖ - γ * Real.log ‖z - p.1‖ - γ * Real.log ‖z - p.2‖

theorem ins2_one (γ : ℝ) (y : ℂ) : ins2 γ (1, y) = ins3 γ y := rfl

theorem loc_ins2 (γ : ℝ) (p : ℂ × ℂ) (U : Window) : LocallyIntegrableOn (ins2 γ p) (points U) := by
  have h0 := loc_log 0 U
  simp only [sub_zero] at h0
  exact ((h0.smul (-γ)).sub ((loc_log p.1 U).smul γ)).sub ((loc_log p.2 U).smul γ)

theorem measurable_reg2 (γ : ℝ) : Measurable fun p : ℂ × ℂ => regular pWin (ins2 γ p) := by
  refine S03S2.meas_reg (u := ins2 γ) ?_ fun p => loc_ins2 γ p pWin
  have h1 : Measurable fun p : (ℂ × ℂ) × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  have h2 : Measurable fun p : (ℂ × ℂ) × ℂ => Real.log ‖p.2 - p.1.1‖ := Real.measurable_log.comp (measurable_snd.sub measurable_fst.fst).norm
  have h3 : Measurable fun p : (ℂ × ℂ) × ℂ => Real.log ‖p.2 - p.1.2‖ := Real.measurable_log.comp (measurable_snd.sub measurable_fst.snd).norm
  exact ((h1.const_mul _).sub (h2.const_mul _)).sub (h3.const_mul _)

/-! ## Turning -/

theorem measurable_turn (γ : ℝ) : Measurable fun q : ℝ × PField => turnBy γ q.1 q.2 := by
  have h := S05M6.measurable_chg_family (U := pWin) (V := pWin) γ (F := fun (θ : ℝ) u => Complex.exp (θ * Complex.I) * u)
    (fun θ => conf_rot (Complex.norm_exp_ofReal_mul_I θ)) fun z _ => by
      have : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) * z := by fun_prop
      exact this.measurable
  exact h.comp measurable_swap

theorem turn_shift (γ θ : ℝ) (k : PField) (a : ℝ) : turnBy γ θ (IGBlueprint.shift k a) = IGBlueprint.shift (turnBy γ θ k) a :=
  S08J.chg_shift (conf_rot (Complex.norm_exp_ofReal_mul_I θ)) k a

theorem turn_comp (γ θ : ℝ) (h : PField) : turnBy γ θ h = comp pWin (fun u => Complex.exp (θ * Complex.I) * u) h := by
  have hc := Complex.norm_exp_ofReal_mul_I θ
  unfold turnBy
  rw [S03S2.chg_eq γ (conf_rot hc) h]
  have : regular pWin (corr γ fun u => Complex.exp (θ * Complex.I) * u) = 0 := by
    have e : corr γ (fun u => Complex.exp (θ * Complex.I) * u) = fun _ => 0 := by
      funext z
      have : deriv (fun u : ℂ => Complex.exp (θ * Complex.I) * u) z = Complex.exp (θ * Complex.I) := by simp
      unfold corr
      rw [this, hc, Real.log_one, mul_zero]
    rw [e]
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]; simp
  rw [this, add_zero]

theorem cont_ins2 (γ : ℝ) {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) : ContinuousOn (ins2 γ p) (points pWin) := by
  have c : ∀ y : ℂ, ‖y‖ = 1 → ContinuousOn (fun z : ℂ => Real.log ‖z - y‖) (points pWin) := fun y hy =>
    (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => by
      have h2 : z = y := h
      have := (mem_p.1 hz).2; rw [h2] at this; linarith)
  exact ((cont_logp.const_mul (-γ)).sub ((c _ h1).const_mul γ)).sub ((c _ h2).const_mul γ)

theorem E_neg (θ : ℝ) : Complex.exp (θ * Complex.I) * E ((-θ : ℝ) : ℂ) = 1 := by
  rw [E_real, ← Complex.exp_add]; push_cast; rw [neg_mul, add_neg_cancel, Complex.exp_zero]

/-- The inserted field, turned. -/
theorem turn_ins (γ θ : ℝ) (h : PField) {y : ℂ} (hy : ‖y‖ = 1) :
    turnBy γ θ (h + regular pWin (ins3 γ y)) =
      comp pWin (fun u => Complex.exp (θ * Complex.I) * u) h + regular pWin (ins2 γ (E ((-θ : ℝ) : ℂ), E ((-θ : ℝ) : ℂ) * y)) := by
  have hc := Complex.norm_exp_ofReal_mul_I θ
  rw [← turn_comp γ θ h, ← ins2_one]
  unfold turnBy
  rw [S03S2.chg_add γ (conf_rot hc) h (cont_ins2 γ norm_one hy)]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  have e : ∀ v : ℂ, ‖Complex.exp (θ * Complex.I) * z - v‖ = ‖z - E ((-θ : ℝ) : ℂ) * v‖ := fun v => by
    rw [show Complex.exp (θ * Complex.I) * z - v = Complex.exp (θ * Complex.I) * (z - E ((-θ : ℝ) : ℂ) * v) by
      rw [mul_sub, ← mul_assoc, E_neg, one_mul], norm_mul, hc, one_mul]
  unfold ins2
  try simp only []
  rw [e 1, e y, mul_one, norm_mul, hc, one_mul]

/-- Turning does not change the perimeter. -/
theorem turn_free (hγ : Subcritical γ) (θ : ℝ) : ∀ᵐ t : ℝ ∂volume.restrict Jc, ∀ᵐ h ∂freeP,
    Pr γ (turnBy γ θ (h + regular pWin (ins3 γ (E t)))) = Pr γ (h + regular pWin (ins3 γ (E t))) := by
  have hm := P90.sub_mem hγ
  have ha : 0 < Q γ - γ := P90.drift_pos hm
  have mt : Measurable fun k : PField => Pr γ (turnBy γ θ k) := (measurable_Pr hγ.2.ne).comp ((measurable_turn γ).comp (measurable_const.prodMk measurable_id))
  let B : Set PField := {k | Pr γ (turnBy γ θ k) = Pr γ k}
  have mB : MeasurableSet B := measurableSet_eq_fun mt (measurable_Pr hγ.2.ne)
  let Φ : PField × ℂ → ℝ≥0∞ := fun q => Bᶜ.indicator 1 q.1
  have mΦ : Measurable Φ := (measurable_one.indicator mB.compl).comp measurable_fst
  have mF : Measurable fun h => ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h := by
    obtain ⟨κ, k1, k2⟩ := exists_area γ
    have h : Measurable fun h => ∫⁻ x, mkA γ Φ (h, x) ∂κ h := (measurable_mkA mΦ γ).lintegral_kernel_prod_right'
    simp only [k2] at h
    exact h
  have hz : ∫⁻ h, ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h ∂beadMeasure γ (Q γ - γ) = 0 := by
    rw [bead_lint2 hm mF]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Xw_fine hγ] with ω hω
    refine (lintegral_congr fun m => ?_).trans lintegral_zero
    have hf := hω.shift hm m
    have : ∫⁻ w, mkA γ Φ (IGBlueprint.shift (Xw γ ω) m, w) ∂qArea γ (IGBlueprint.shift (Xw γ ω) m) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_iff.2 (area_props γ (IGBlueprint.shift (Xw γ ω) m)).1] with w hw
      have hb : Tm γ (IGBlueprint.shift (Xw γ ω) m, w) ∈ B := by
        show (perim γ _).toReal = (perim γ _).toReal
        rw [perim_turn_Tm hγ hf hw, perim_Tm hγ hf hw]
      exact indicator_of_notMem (notMem_compl_iff.2 hb) _
    rw [this, mul_zero]
  rw [bead_free hm ha mΦ] at hz
  have hc : ENNReal.ofReal ((Q γ - γ)⁻¹ * (1 / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h1 := (mul_eq_zero.1 hz).resolve_left hc
  have mN : Measurable fun t : ℝ => ex (-(γ ^ 2 / 2 * Real.log ‖1 - E t‖)) * Nm γ Φ (E t) :=
    ((measurable_ex.comp ((Real.measurable_log.comp (measurable_id.const_sub _).norm).const_mul _).neg).mul (measurable_Nm mΦ γ)).comp measurable_Er
  unfold circ at h1
  filter_upwards [(lintegral_eq_zero_iff mN).1 h1] with t ht
  have h2 : Nm γ Φ (E t) = 0 := (mul_eq_zero.1 ht).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have m1 : Measurable fun q : ℝ × PField => Φ (IGBlueprint.shift (q.2 + regular pWin (ins3 γ (E t))) q.1, E t) :=
    mΦ.comp ((measurable_shift2.comp (((Lib.N25_2.measurable_add_fld _).comp measurable_snd).prodMk measurable_fst)).prodMk measurable_const)
  have m2 : Measurable fun u : ℝ => ex ((γ - (Q γ - γ)) * u) * ∫⁻ h, Φ (IGBlueprint.shift (h + regular pWin (ins3 γ (E t))) u, E t) ∂freeP :=
    (measurable_ex.comp (measurable_id.const_mul _)).mul m1.lintegral_prod_right'
  obtain ⟨u, hu⟩ := ((lintegral_eq_zero_iff m2).1 h2).exists
  have h3 := (mul_eq_zero.1 hu).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  filter_upwards [(lintegral_eq_zero_iff (m1.comp measurable_prodMk_left)).1 h3] with h hh
  have h4 : IGBlueprint.shift (h + regular pWin (ins3 γ (E t))) u ∈ B := by
    by_contra hn
    have : Φ (IGBlueprint.shift (h + regular pWin (ins3 γ (E t))) u, E t) = 1 := indicator_of_mem (s := Bᶜ) hn _
    have h5 : Φ (IGBlueprint.shift (h + regular pWin (ins3 γ (E t))) u, E t) = 0 := hh
    rw [this] at h5; exact one_ne_zero h5
  have h5 : Pr γ (turnBy γ θ _) = Pr γ _ := h4
  rw [turn_shift, Pr_shift hγ.2.ne, Pr_shift hγ.2.ne] at h5
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h5

/-! ## The weight of two points -/

variable {F : PField × ℂ × ℂ → ℝ≥0∞}

/-- The mean over the free field with insertions at `p.1`, `p.2`. -/
def N2 (γ l : ℝ) (F : PField × ℂ × ℂ → ℝ≥0∞) (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (Pr γ (h + regular pWin (ins2 γ p)) ^ ee γ) * F (withPerim γ l (h + regular pWin (ins2 γ p)), p) ∂freeP

theorem measurable_N2 (hγ : γ ≠ 2) (l : ℝ) (hF : Measurable F) : Measurable (N2 γ l F) := by
  have m1 : Measurable fun q : (ℂ × ℂ) × PField => q.2 + regular pWin (ins2 γ q.1) := S03S2.meas_add measurable_snd ((measurable_reg2 γ).comp measurable_fst)
  exact ((((measurable_Pr hγ).comp m1).pow_const _).ennreal_ofReal.mul
    (hF.comp (((measurable_withPerim hγ l).comp m1).prodMk measurable_fst))).lintegral_prod_right'

def W2 (γ l : ℝ) (F : PField × ℂ × ℂ → ℝ≥0∞) (p : ℂ × ℂ) : ℝ≥0∞ := ex (-(γ ^ 2 / 2 * Real.log ‖p.1 - p.2‖)) * N2 γ l F p

theorem measurable_W2 (hγ : γ ≠ 2) (l : ℝ) (hF : Measurable F) : Measurable (W2 γ l F) :=
  (measurable_ex.comp ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).const_mul _).neg).mul (measurable_N2 hγ l hF)

theorem norm_Eneg (θ : ℝ) : ‖E ((-θ : ℝ) : ℂ)‖ = 1 := norm_Er _

theorem withPerim_turn (l θ : ℝ) {k : PField} (h : Pr γ (turnBy γ θ k) = Pr γ k) : turnBy γ θ (withPerim γ l k) = withPerim γ l (turnBy γ θ k) := by
  have : (perim γ (turnBy γ θ k)).toReal = (perim γ k).toReal := h
  unfold withPerim
  rw [turn_shift, this]

theorem meas_ins_int (hγ : γ ≠ 2) (l : ℝ) (hF : Measurable F) (p : ℂ × ℂ) : Measurable fun h : PField =>
    ENNReal.ofReal (Pr γ (h + regular pWin (ins2 γ p)) ^ ee γ) * F (withPerim γ l (h + regular pWin (ins2 γ p)), p) := by
  have m1 : Measurable fun h : PField => h + regular pWin (ins2 γ p) := Lib.N25_2.measurable_add_fld _
  exact (((measurable_Pr hγ).comp m1).pow_const _).ennreal_ofReal.mul (hF.comp (((measurable_withPerim hγ l).comp m1).prodMk measurable_const))

/-- The field with the root at 1, turned, has the insertions at `x`, `xy`. -/
theorem turn_mean (hγ : Subcritical γ) (l : ℝ) (hF : Measurable F) (θ : ℝ) {y : ℂ} (hy : ‖y‖ = 1)
    (ht : ∀ᵐ h ∂freeP, Pr γ (turnBy γ θ (h + regular pWin (ins3 γ y))) = Pr γ (h + regular pWin (ins3 γ y))) :
    ∫⁻ h, Kr γ l (fun q => F (turnBy γ θ q.1, E ((-θ : ℝ) : ℂ), E ((-θ : ℝ) : ℂ) * q.2)) (h + regular pWin (ins3 γ y), y) ∂freeP =
      N2 γ l F (E ((-θ : ℝ) : ℂ), E ((-θ : ℝ) : ℂ) * y) := by
  unfold N2
  rw [← (mp_rot (Complex.norm_exp_ofReal_mul_I θ)).lintegral_comp (meas_ins_int hγ.2.ne l hF _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ht] with h hh
  rw [← turn_ins γ θ h hy, hh]
  unfold Kr
  try simp only []
  rw [withPerim_turn l θ hh]

theorem meas_turnF (hF : Measurable F) (γ θ : ℝ) :
    Measurable fun q : PField × ℂ => F (turnBy γ θ q.1, E ((-θ : ℝ) : ℂ), E ((-θ : ℝ) : ℂ) * q.2) :=
  hF.comp (((measurable_turn γ).comp (measurable_const.prodMk measurable_fst)).prodMk (measurable_const.prodMk (measurable_snd.const_mul _)))

/-- One angle. -/
theorem one_angle (hγ : Subcritical γ) {C : ℝ} (hC : ∀ l : ℝ, 0 < l → ∀ G : PField × ℂ → ℝ≥0∞, Measurable G →
    ∫⁻ d, G (discOf γ d, farEnd d.2) ∂markedDisk γ l =
      ENNReal.ofReal (C * l ^ 2) * circ fun y => ex (-(γ ^ 2 / 2 * Real.log ‖1 - y‖)) * ∫⁻ h, Kr γ l G (h + regular pWin (ins3 γ y), y) ∂freeP)
    {l : ℝ} (hl : 0 < l) (hF : Measurable F) (θ : ℝ) :
    ∫⁻ d, F (turnBy γ θ (discOf γ d), E ((-θ : ℝ) : ℂ), E ((-θ : ℝ) : ℂ) * farEnd d.2) ∂markedDisk γ l =
      ENNReal.ofReal (C * l ^ 2) * circ fun y => W2 γ l F (E ((-θ : ℝ) : ℂ), y) := by
  refine (hC l hl _ (meas_turnF hF γ θ)).trans ?_
  rw [← circ_rot (fun y => W2 γ l F (E ((-θ : ℝ) : ℂ), y)) (-θ)]
  congr 1
  unfold circ
  refine lintegral_congr_ae ?_
  filter_upwards [turn_free hγ θ] with t ht
  have e0 : ‖1 - E t‖ = ‖E ((-θ : ℝ) : ℂ) - E ((-θ : ℝ) : ℂ) * E t‖ := by
    rw [show E ((-θ : ℝ) : ℂ) - E ((-θ : ℝ) : ℂ) * E t = E ((-θ : ℝ) : ℂ) * (1 - E t) by ring, norm_mul, norm_Eneg, one_mul]
  unfold W2
  rw [turn_mean hγ l hF θ (norm_Er t) ht, e0]

/-! ## The uniform angle -/

theorem marked_sfin (hγ : Subcritical γ) (l : ℝ) : SFinite (markedDisk γ l) := by
  let κ : Kernel DiskState (DiskState × ℂ) := ⟨fun d => (d.2.1 : Measure ℂ).map (Prod.mk d), P607.measurable_finite_graph measurable_snd.fst⟩
  have : IsSFiniteKernel κ := P430.sFinite_kernel κ fun d => by
    change IsFiniteMeasure ((d.2.1 : Measure ℂ).map (Prod.mk d))
    infer_instance
  have := P101.disk_prob (γ := γ) (Or.inl hγ) l
  exact inferInstanceAs (SFinite ((diskLaw γ l).bind κ))

theorem lint_angle (f : ℝ → ℝ≥0∞) : ∫⁻ θ, f θ ∂angleLaw = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioo 0 (2 * π), f θ := by
  unfold angleLaw
  rw [lintegral_smul_measure, ENNReal.ofReal_inv_of_pos Real.two_pi_pos]; rfl

instance : SFinite angleLaw := by unfold angleLaw; infer_instance

/-- **The turned marked disk.** -/
theorem spun_free (hγ : Subcritical γ) : ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → ∀ F : PField × ℂ × ℂ → ℝ≥0∞, Measurable F →
    ∫⁻ p, F (turnBy γ p.1 (discOf γ p.2), E ((-p.1 : ℝ) : ℂ), E ((-p.1 : ℝ) : ℂ) * farEnd p.2.2) ∂angleLaw.prod (markedDisk γ l) =
      ENNReal.ofReal (C * l ^ 2) * circ fun x => circ fun y => W2 γ l F (x, y) := by
  obtain ⟨C, hC, h⟩ := disk_free hγ
  refine ⟨(2 * π)⁻¹ * C, by positivity, fun l hl F hF => ?_⟩
  have := marked_sfin hγ l
  have hd := (P601.E1_chart_of γ (Or.inl hγ) l hl).1
  have mfar : Measurable farEnd := by
    unfold farEnd
    have : Measurable fun z : ℂ => star z := continuous_star.measurable
    fun_prop
  have mL : AEMeasurable (fun p : ℝ × (DiskState × ℂ) => F (turnBy γ p.1 (discOf γ p.2), E ((-p.1 : ℝ) : ℂ), E ((-p.1 : ℝ) : ℂ) * farEnd p.2.2))
      (angleLaw.prod (markedDisk γ l)) := by
    have h1 : AEMeasurable (fun p : ℝ × (DiskState × ℂ) => discOf γ p.2) (angleLaw.prod (markedDisk γ l)) :=
      hd.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : Measurable fun p : ℝ × (DiskState × ℂ) => E ((-p.1 : ℝ) : ℂ) := measurable_Er.comp measurable_fst.neg
    exact hF.comp_aemeasurable (((measurable_turn γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk h1)).prodMk
      (h2.aemeasurable.prodMk (h2.mul (mfar.comp measurable_snd.snd)).aemeasurable))
  rw [lintegral_prod _ mL, lint_angle]
  simp only [one_angle hγ h hl hF]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, circ_neg (fun x => circ fun y => W2 γ l F (x, y)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_assoc]

theorem cis_E (x : ℝ) : cis x = E x := by unfold cis E; rw [mul_comm]

theorem inserted_eq (γ : ℝ) (x y : ℂ) (p : MoT.HalfPath × PField) : inserted γ x y p = glue p + regular pWin (ins2 γ (x, y)) := by
  unfold inserted glue radP
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont (cont_radF p.1)) (loc_ins2 γ (x, y) pWin)]
  congr 1
  exact S03S2.reg_congr fun z _ => by unfold ins2 radF; ring

/-- **`S49.E1_insert`**, with no hypotheses. -/
theorem E1_insert_of : CriticalFK.S49.E1_insert := by
  intro γ hγ
  obtain ⟨C, hC, h⟩ := spun_free hγ
  refine ⟨C * (2 * π) ^ 2, by positivity, fun l hl F hF => ?_⟩
  have h1 := h l hl F hF
  simp only [cis_E]
  rw [h1]
  have h2 := hγ.2.ne
  have e : ∀ x y : ℂ, x ≠ y → ∫⁻ b, ENNReal.ofReal (‖x - y‖ ^ (-(γ ^ 2 / 2)) * (perim γ (inserted γ x y b)).toReal ^ (2 / γ * (Q γ - 2 * γ))) *
      F (withPerim γ l (inserted γ x y b), x, y) ∂MoT.wiener.prod halfLat = W2 γ l F (x, y) := fun x y hxy => by
    have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have m1 : Measurable fun h : PField => h + regular pWin (ins2 γ (x, y)) := Lib.N25_2.measurable_add_fld _
    have m2 : Measurable fun h : PField => ENNReal.ofReal (Pr γ (h + regular pWin (ins2 γ (x, y))) ^ ee γ) * F (withPerim γ l (h + regular pWin (ins2 γ (x, y))), x, y) :=
      (((measurable_Pr h2).comp m1).pow_const _).ennreal_ofReal.mul (hF.comp (((measurable_withPerim h2 l).comp m1).prodMk measurable_const))
    unfold W2 N2 freeP
    rw [lintegral_map m2 measurable_glue, ← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine lintegral_congr fun b => ?_
    rw [inserted_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), mul_assoc, Real.rpow_def_of_pos hn]
    try simp only []
    congr 1
    unfold ex; congr 2; ring
  let R : ℝ × ℝ → ℝ≥0∞ := fun p => W2 γ l F (E p.1, E p.2)
  have mR : Measurable R := (measurable_W2 h2 l hF).comp ((measurable_Er.comp measurable_fst).prodMk (measurable_Er.comp measurable_snd))
  have ac : angleLaw ≪ volume.restrict (Ioo 0 (2 * π)) := by unfold angleLaw; exact Measure.smul_absolutelyContinuous
  have ae1 : ∀ᵐ p ∂angleLaw.prod angleLaw, E (p.1 : ℂ) ≠ E (p.2 : ℂ) := by
    refine Measure.AbsolutelyContinuous.ae_le (ac.prod ac) ?_
    have ms : MeasurableSet {p : ℝ × ℝ | E (p.1 : ℂ) ≠ E (p.2 : ℂ)} :=
      (measurableSet_eq_fun (measurable_Er.comp measurable_fst) (measurable_Er.comp measurable_snd)).compl
    refine (Measure.ae_prod_iff_ae_ae ms).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hyx he
    refine hyx ?_
    have h1 : E ((y - π : ℝ) : ℂ) = E ((x - π : ℝ) : ℂ) := by rw [sub_eq_add_neg, sub_eq_add_neg, E_add, E_add, he]
    have h2 := E_injr (x := y - π) (y := x - π) ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ h1
    linarith
  rw [lintegral_congr_ae (ae1.mono fun p hp => e _ _ hp)]
  show _ = _ * ∫⁻ p, R p ∂angleLaw.prod angleLaw
  rw [lintegral_prod _ mR.aemeasurable, lint_angle]
  simp only [lint_angle]
  have e2 : ∀ x : ℝ, ∫⁻ y in Ioo 0 (2 * π), R (x, y) = circ fun y => W2 γ l F (E x, y) := fun x => circ_std fun y => W2 γ l F (E x, y)
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, circ_std (fun x => circ fun y => W2 γ l F (x, y)), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end CriticalFK.P603
