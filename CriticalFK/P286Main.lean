import CriticalFK.P286Equal
import CriticalFK.P286Keep

/-! P286, 26: the assembly of Q1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk15
open CriticalFK.S41 (NearBelow chainWeight disksLaw chainLaw rate chainBy weldInt Q3_chain disksUpTo)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve}

theorem sf_Nd (H : Full γ G) : SFinite (Nd γ G) := by
  have := H.toSetup.walk.prob
  unfold Nd; infer_instance
theorem sf_Wd (γ : ℝ) : SFinite (Wd γ) := by unfold Wd; infer_instance

theorem ind_mul (B₁ B₂ : Set (Chain (Bead γ))) : ((B₁ ×ˢ B₂).indicator fun _ => (1 : ℝ≥0∞)) =
    fun y : DD γ => B₁.indicator (fun _ => 1) y.1 * B₂.indicator (fun _ => 1) y.2 := by
  funext y
  by_cases h1 : y.1 ∈ B₁ <;> by_cases h2 : y.2 ∈ B₂ <;> simp [indicator, h1, h2]

theorem ind_le (B : Set (Chain (Bead γ))) (C : Chain (Bead γ)) : B.indicator (fun _ => (1 : ℝ≥0∞)) C ≤ 1 := by
  by_cases h : C ∈ B <;> simp [indicator, h]

theorem univ_ind : ((univ : Set (DD γ)).indicator fun _ => (1 : ℝ≥0∞)) = fun y => (fun _ : Chain (Bead γ) => (1 : ℝ≥0∞)) y.1 * (fun _ : Chain (Bead γ) => (1 : ℝ≥0∞)) y.2 := by
  funext y; simp

abbrev mN (γ : ℝ) (G : Set Curve) : Measure (DD γ) := ww γ (A₀ γ) (Nd γ G)
abbrev mW (γ : ℝ) (G : Set Curve) : Measure (DD γ) := ww γ (grn γ G) (Wd γ)

theorem Full.len_Nd (H : Full γ G) {F F' : DD γ → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ x : DD γ, 0 < ell (cu γ) γ x → ell (cu γ) γ x ≠ ⊤ → F x = F' x) : ∫⁻ x, F x ∂Nd γ G = ∫⁻ x, F' x ∂Nd γ G := by
  rw [lint_Nd H hF, lint_Nd H hF']
  exact lintegral_congr_ae ((H.toSetup.ae_two (p := fun u r => F (Up γ G u r) = F' (Up γ G u r))
    fun r hr u hu => h _ (hr.up_pos H.geom H.c0 hu) (hr.fin H.geom H.c1 u)).mono fun u hu => lintegral_congr_ae hu)

theorem Full.len_Wd (H : Full γ G) {F F' : DD γ → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ x : DD γ, 0 < ell (cu γ) γ x → ell (cu γ) γ x ≠ ⊤ → F x = F' x) : ∫⁻ x, F x ∂Wd γ = ∫⁻ x, F' x ∂Wd γ := by
  rw [lint_Wd hF, lint_Wd hF']
  refine weld_congr (p := fun T x => ell (cu γ) γ x = ENNReal.ofReal T) ?_ fun T hT x hx => h x (hx ▸ ENNReal.ofReal_pos.2 hT) (hx ▸ ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  exact (weld_len H.chain H.near T hT).mono fun r hr => hr.mono fun r' hr' => hr'.1

/-! ## Total masses -/

theorem Full.tot_N (H : Full γ G) : mN γ G univ = A₀ γ * grn γ G := by
  rw [← lintegral_one, ww_lint _ _ measurable_const]
  simp only [mul_one]
  rw [lint_Nd H (meas_e γ)]; rfl

theorem Full.tot_W (H : Full γ G) : mW γ G univ = grn γ G * A₀ γ := by
  rw [← lintegral_one, ww_lint _ _ measurable_const]
  simp only [mul_one]
  have e : ∫⁻ x, nexp (ell (cu γ) γ x) ∂Wd γ = ∫⁻ x, ev γ 0 (fun y => (fun _ => 1) y.1 * (fun _ => 1) y.2) x ∂Wd γ :=
    H.len_Wd (meas_e γ) (meas_ev' 0 (g := fun y => (fun _ : Chain (Bead γ) => (1 : ℝ≥0∞)) y.1 * (fun _ : Chain (Bead γ) => (1 : ℝ≥0∞)) y.2)
      ((measurable_const : Measurable fun _ : DD γ => (1 : ℝ≥0∞)).mul measurable_const)) fun x h0 _ => by
      unfold ev; rw [ENNReal.ofReal_zero, ite_eq_left h0]; exact ((congrArg (· * _) (one_mul (1 : ℝ≥0∞))).trans (one_mul _)).symm
  rw [e, rho_eq H.chain H.near le_rfl measurable_const measurable_const]; rfl

/-! ## One level -/

/-- What a measure sees below `s`, beyond `s`. -/
def Qs (γ s : ℝ) (μ : Measure (DD γ)) : Measure (DD γ) := (μ.restrict {x | ENNReal.ofReal s < ell (cu γ) γ x}).map (kk (cu γ) γ s)

theorem Qs_app (s : ℝ) (μ : Measure (DD γ)) {B : Set (DD γ)} (hB : MeasurableSet B) :
    Qs γ s μ B = μ {x | ENNReal.ofReal s < ell (cu γ) γ x ∧ kk (cu γ) γ s x ∈ B} := by
  unfold Qs
  rw [Measure.map_apply (meas_kk _ γ s) hB, Measure.restrict_apply (meas_kk _ γ s hB)]
  congr 1; ext x; exact and_comm

theorem Full.level_eq (H : Full γ G) {s : ℝ} (hs : 0 < s) : Qs γ s (mN γ G) = Qs γ s (mW γ G) := by
  have := sf_Nd H
  have := sf_Wd γ
  have fN : IsFiniteMeasure (mN γ G) := ⟨by rw [H.tot_N]; exact ENNReal.mul_lt_top H.A_mem.2.lt_top H.grn_mem.2.lt_top⟩
  have fW : IsFiniteMeasure (mW γ G) := ⟨by rw [H.tot_W]; exact ENNReal.mul_lt_top H.grn_mem.2.lt_top H.A_mem.2.lt_top⟩
  have f1 : IsFiniteMeasure (Qs γ s (mN γ G)) := by unfold Qs; infer_instance
  have f2 : IsFiniteMeasure (Qs γ s (mW γ G)) := by unfold Qs; infer_instance
  refine eq_of_rect ?_ fun B₁ B₂ h1 h2 => ?_
  · rw [Qs_app s _ MeasurableSet.univ, Qs_app s _ MeasurableSet.univ, ww_ev _ _ s MeasurableSet.univ, ww_ev _ _ s MeasurableSet.univ, univ_ind,
      bey_eq H s measurable_const measurable_const, rho_eq H.chain H.near hs.le measurable_const measurable_const, mul_comm, H.mass hs.le]
  · have m1 : Measurable (B₁.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator h1
    have m2 : Measurable (B₂.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator h2
    rw [Qs_app s _ (h1.prod h2), Qs_app s _ (h1.prod h2), ww_ev _ _ s (h1.prod h2), ww_ev _ _ s (h1.prod h2), ind_mul,
      bey_eq H s m1 m2, rho_eq H.chain H.near hs.le m1 m2, mul_comm]
    exact H.bound hs m1 m2 (ind_le B₁) (ind_le B₂)

/-! ## The whole -/

theorem Full.JJ_N (H : Full γ G) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂disksLaw γ, JJ (cu γ) γ (Up γ G u r) = Up γ G u r := by
  have := H.toSetup.walk.prob
  have ms : MeasurableSet {q : RawChain (Dec hWin 1) × ℝ | ∀ i, (q.1 i).isSome → lab q.1 i ≠ q.2} := by
    have e : {q : RawChain (Dec hWin 1) × ℝ | ∀ i, (q.1 i).isSome → lab q.1 i ≠ q.2} =
        ⋂ i, (Prod.fst ⁻¹' {r | (r i).isSome})ᶜ ∪ {q | lab q.1 i = q.2}ᶜ := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
      exact forall_congr' fun i => imp_iff_not_or
    rw [e]
    exact MeasurableSet.iInter fun i => ((S15A4.meas_isSome i).preimage measurable_fst).compl.union
      (measurableSet_eq_fun ((S15A4.meas_lab i).comp measurable_fst) measurable_snd).compl
  have h1 := (Measure.ae_ae_comm (μ := disksLaw γ) (ν := volume.restrict (Ioi (0 : ℝ))) ms).1 (.of_forall fun r => ae_no_label r)
  refine h1.mono fun u hu => ?_
  filter_upwards [hu, H.geo] with r h2 h3
  obtain ⟨a, b⟩ := h3.open H.geom H.c1 h2
  exact JJ_eq a b

theorem Full.JJ_W (H : Full γ G) : ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂chainBy γ (chainWeight γ) .right T,
    ∀ᵐ r' ∂chainBy γ (chainWeight γ) .left T, JJ (cu γ) γ (plainBeads γ r, plainBeads γ r') = (plainBeads γ r, plainBeads γ r') := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_open_by H.chain H.near .right .right, ae_open_by H.chain H.near .left .left] with T hT h1 h2
  filter_upwards [weld_len H.chain H.near T hT, h1] with r h3 h4
  filter_upwards [h3, h2] with r' h5 h6
  refine JJ_eq h4 ?_
  rw [h5.1, ← h5.2]; exact h6

theorem meas_J (γ : ℝ) : Measurable (JJ (cu γ) γ) := (meas_JJ (cu γ) γ).mono (info_le (meas_ell _ γ) (meas_kk _ γ)) le_rfl

theorem Full.measure_eq (H : Full γ G) : mN γ G = mW γ G := by
  have fN : IsFiniteMeasure (mN γ G) := ⟨by rw [H.tot_N]; exact ENNReal.mul_lt_top H.A_mem.2.lt_top H.grn_mem.2.lt_top⟩
  have fW : IsFiniteMeasure (mW γ G) := ⟨by rw [H.tot_W]; exact ENNReal.mul_lt_top H.grn_mem.2.lt_top H.A_mem.2.lt_top⟩
  refine Measure.ext fun B hB => ?_
  have h1 := unique' (meas_ell (cu γ) γ) (meas_kk (cu γ) γ) (kk_kk (cu γ) γ) (μ := mN γ G) (ν := mW γ G)
    (by rw [H.tot_N, H.tot_W, mul_comm]) (fun q hq C hC => by
      rw [← Qs_app _ _ hC, ← Qs_app _ _ hC, H.level_eq (by exact_mod_cast hq)]) (meas_JJ (cu γ) γ) hB
  have mI : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB
  have mJ : Measurable fun x => B.indicator (fun _ => (1 : ℝ≥0∞)) (JJ (cu γ) γ x) := mI.comp (meas_J γ)
  have gen : ∀ (c : ℝ≥0∞) (M : Measure (DD γ)), ww γ c M B = c * ∫⁻ x, nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) x ∂M ∧
      ww γ c M (JJ (cu γ) γ ⁻¹' B) = c * ∫⁻ x, nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) (JJ (cu γ) γ x) ∂M := fun c M => by
    refine ⟨?_, ?_⟩
    · rw [← ww_lint c M mI, lintegral_indicator_const hB, one_mul]
    · rw [← ww_lint c M mJ]
      have : (fun x => B.indicator (fun _ => (1 : ℝ≥0∞)) (JJ (cu γ) γ x)) = (JJ (cu γ) γ ⁻¹' B).indicator fun _ => 1 := rfl
      rw [this, lintegral_indicator_const (meas_J γ hB), one_mul]
  have m1 : Measurable fun x : DD γ => nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) x := (meas_e γ).mul mI
  have m2 : Measurable fun x : DD γ => nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) (JJ (cu γ) γ x) := (meas_e γ).mul mJ
  have eN : mN γ G B = mN γ G (JJ (cu γ) γ ⁻¹' B) := by
    rw [(gen _ _).1, (gen _ _).2, lint_Nd H m1, lint_Nd H m2]
    exact congrArg _ (lintegral_congr_ae (H.JJ_N.mono fun u hu => lintegral_congr_ae (hu.mono fun r hr => by beta_reduce; rw [hr])))
  have eW : mW γ G B = mW γ G (JJ (cu γ) γ ⁻¹' B) := by
    rw [(gen _ _).1, (gen _ _).2, lint_Wd m1, lint_Wd m2]
    exact congrArg _ (weld_congr (F := fun x => nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) x)
      (F' := fun x => nexp (ell (cu γ) γ x) * B.indicator (fun _ => 1) (JJ (cu γ) γ x)) (p := fun _ x => JJ (cu γ) γ x = x) H.JJ_W fun T _ x hx => by beta_reduce; rw [hx])
  rw [eN, eW, h1]

/-- **The two sides agree.** -/
theorem Full.final (H : Full γ G) {F : DD γ → ℝ≥0∞} (hF : Measurable F) : A₀ γ * ∫⁻ x, F x ∂Nd γ G = grn γ G * ∫⁻ x, F x ∂Wd γ := by
  let F' : DD γ → ℝ≥0∞ := fun x => F x * (nexp (ell (cu γ) γ x))⁻¹
  have mF' : Measurable F' := hF.mul (meas_e γ).inv
  have h := congrArg (fun μ : Measure (DD γ) => ∫⁻ x, F' x ∂μ) H.measure_eq
  beta_reduce at h
  rw [ww_lint _ _ mF', ww_lint _ _ mF'] at h
  have e : ∀ x : DD γ, 0 < ell (cu γ) γ x → ell (cu γ) γ x ≠ ⊤ → nexp (ell (cu γ) γ x) * F' x = F x := fun x _ hx => by
    show nexp _ * (F x * (nexp _)⁻¹) = F x
    rw [mul_left_comm, ENNReal.mul_inv_cancel (fun h0 => hx (MoT.POIA.nexp_eq_zero.1 h0)) (ne_top_of_le_ne_top ENNReal.one_ne_top (nexp_le_one _)), mul_one]
  have mp : Measurable fun x : DD γ => nexp (ell (cu γ) γ x) * F' x := (meas_e γ).mul mF'
  rwa [H.len_Nd mp hF e, H.len_Wd mp hF e] at h

end CriticalFK.P286
