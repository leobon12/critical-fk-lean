import CriticalFK.P214Push
import CriticalFK.P212Layer
import Mathlib.MeasureTheory.Function.Jacobian

/-! **Conformal covariance**: the image of a two-valued map of the round disk is a two-valued map of the Jordan
window. All clauses of `TwoValuedMap` are transported; uniqueness is not used here. The map is read on the field of
the window (`back` is its transport to the disk), so that almost sure properties need not be events. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open LQGMetric (ZBAdmissible measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- Hitting a compact set is an event. -/
theorem measurable_hit_compact {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {A : Layer | (A.trace ∩ K).Nonempty} := by
  have e : {A : Layer | (A.trace ∩ K).Nonempty} =
      ⋂ n : ℕ, {A : Layer | (A.trace ∩ Metric.thickening (1 / ((n : ℝ) + 1)) K).Nonempty} := by
    ext A
    simp only [mem_iInter]
    constructor
    · rintro ⟨z, h1, h2⟩ n
      exact ⟨z, h1, Metric.self_subset_thickening (by positivity) K h2⟩
    · intro h
      by_contra hn
      have hd : Disjoint A.trace K := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
      obtain ⟨δ, hδ, hdis⟩ := hd.symm.exists_thickenings hK A.closed.isClosed
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      obtain ⟨z, h1, h2⟩ := h n
      exact disjoint_left.1 hdis (Metric.thickening_mono hn.le K h2) (Metric.self_subset_thickening hδ _ h1)
  rw [e]
  exact MeasurableSet.iInter fun n => P202.measurable_layer_hit Metric.isOpen_thickening

theorem measurable_push {f : ℂ → ℂ} (hc : ContinuousOn f cD) : Measurable (push f) := by
  have h1 : Measurable[_, planeHitting] fun A : Layer => (push f A).trace := by
    refine @measurable_generateFrom Layer (Set ℂ) _ _ _ ?_
    rintro _ ⟨O, hO, rfl⟩
    obtain ⟨O', hO', he⟩ := (continuousOn_iff'.1 hc) O hO
    obtain ⟨F, hF, -, hFU, -⟩ := hO'.exists_iUnion_isClosed
    have e : (fun A : Layer => (push f A).trace) ⁻¹' {S | (S ∩ O).Nonempty} =
        ⋃ n, {A : Layer | (A.trace ∩ (F n ∩ cD)).Nonempty} := by
      ext A
      simp only [mem_iUnion]
      show (closure (f '' (A.trace ∩ cD)) ∩ O).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff hO]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzO⟩
        have h2 : z ∈ O' ∩ cD := he ▸ ⟨hzO, hz.2⟩
        rw [← hFU] at h2
        obtain ⟨n, hn⟩ := mem_iUnion.1 h2.1
        exact ⟨n, z, hz.1, hn, hz.2⟩
      · rintro ⟨n, z, hz, hn, hzc⟩
        have h2 : z ∈ f ⁻¹' O ∩ cD := he ▸ ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hzc⟩
        exact ⟨f z, ⟨z, ⟨hz, hzc⟩, rfl⟩, h2.1⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => measurable_hit_compact ((isCompact_closedBall _ _).inter_left (hF n))
  have h2 : Measurable fun A : Layer => (push f A).label :=
    measurable_pi_iff.2 fun n => measurable_mean_at dWin (Function.invFunOn f D (rationalPoint n))
  refine Measurable.of_le_map (sup_le ?_ ?_)
  · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]; exact h1.le_map
  · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]; exact h2.le_map

variable {f : ℂ → ℂ} {U : Window}

theorem adm_disk : ZBAdmissible dWin := LQGMetric.zbAdmissible_of_isBounded round_isJordanWindow.2
theorem adm_of (hf : JordanConformalMap f U) : ZBAdmissible U := LQGMetric.zbAdmissible_of_isBounded hf.1.2

/-- The field of the disk, from the field of the window. -/
def back (hf : JordanConformalMap f U) (k : Fld U) : Fld dWin := distPullback (U := dWin) (V := U) (conf hf) k

/-- A test of the window, carried to the disk. -/
def tst (hf : JordanConformalMap f U) (φ : Test U) : Test dWin := confPushTest (U := U) (V := dWin) (conf_inv hf) φ

theorem measurable_back (hf : JordanConformalMap f U) : Measurable (back hf) :=
  measurable_distPullback (U := dWin) (V := U) (conf hf)

theorem push_tst (hf : JordanConformalMap f U) (φ : Test U) :
    confPushTest (U := dWin) (V := U) (conf hf) (tst hf φ) = φ := by
  have key : ∀ (g : ℂ → ℂ) (h : IsConformalBijection g (points U) (points dWin)),
      g = Function.invFunOn f ((dWin : Window) : Set ℂ) →
      confPushTest (U := dWin) (V := U) (conf hf) (confPushTest (U := U) (V := dWin) h φ) = φ := by
    rintro _ h rfl
    exact SupercriticalConformalCovariance.Reversal.confPushTest_inverse_right (U := dWin) (V := U) (conf hf) φ
  exact key _ (conf_inv hf) (by rw [show ((dWin : Window) : Set ℂ) = D from points_dWin])

theorem back_tst (hf : JordanConformalMap f U) (k : Fld U) (φ : Test U) : back hf k (tst hf φ) = k φ := by
  show k (confPushTest (U := dWin) (V := U) (conf hf) (tst hf φ)) = _
  rw [push_tst]

theorem back_law (hf : JordanConformalMap f U) (c : ℝ) :
    (gffLaw U fun _ => c).map (back hf) = gffLaw dWin fun _ => c := by
  have h1 := P202.isProbability_gff (adm_of hf) c
  refine Lib.N27_1Fin.map_eq_gff adm_disk (P202.locInt_const _ _) (Lib.N26_1Fin.gff_of_char adm_disk
    (P202.locInt_const _ _) (measurable_back hf) fun φ => ?_)
  have h2 := P202.gff_char_const (adm_of hf) c (confPushTest (U := dWin) (V := U) (conf hf) φ)
  have h3 : ∫ y, (confPushTest (U := dWin) (V := U) (conf hf) φ) y = ∫ x, φ x := by
    have := integral_mul_confPushTest (U := dWin) (V := U) (conf hf) φ fun _ => 1
    simpa only [one_mul] using this
  have h4 := Lib.N4_1.greenCov_subdomain_transport (U := dWin) (V := U) (conf hf) (D := points dWin) (E := points U)
    Subset.rfl dWin.isOpen U.isOpen (conf hf).2.image_eq φ φ
  rw [h3, h4] at h2
  rw [integral_const_mul]
  exact h2

/-- The deterministic clauses for the image of a valid layer. -/
theorem push_valid (hf : JordanConformalMap f U) {A : Layer} (h1 : ValidLayer dWin A) (h2 : volume (A.trace ∩ points dWin) = 0)
    (h3 : IsConnected (A.trace ∪ (points dWin)ᶜ)) {p q : ℝ}
    (h4 : ∀ n, CellIndex dWin A n → A.label n = p ∨ A.label n = q) :
    ValidLayer U (push f A) ∧ volume ((push f A).trace ∩ points U) = 0 ∧
      IsConnected ((push f A).trace ∪ (points U)ᶜ) ∧
      ∀ n, CellIndex U (push f A) n → (push f A).label n = p ∨ (push f A).label n = q := by
  have hA := neat_of h1
  have hT := push_trace hf hA
  have hrim : frontier (points U) ⊆ (push f A).trace := by
    rw [hT, ← rim_image hf]; exact image_mono hA.1
  refine ⟨⟨hrim, ?_, fun n hn => ?_, fun z hz => P202.exists_cell hz, fun n m hnm => ?_⟩, ?_, ?_, fun n hn => ?_⟩
  · rw [hT, ← image_cD hf]; exact image_mono hA.2
  · rw [P202.points_cell hn]; exact isConnected_connectedComponentIn_iff.2 hn.1
  · exact disjoint_left.2 fun z hz hz' => hnm (P202.cell_unique hz hz')
  · have e : (push f A).trace ∩ points U = f '' (A.trace ∩ points dWin) := by
      rw [points_dWin]
      ext x
      constructor
      · rintro ⟨hx, hxU⟩
        exact ⟨_, ⟨(mem_push hf hA hxU).1 hx, g_mem hf hxU⟩, f_g hf hxU⟩
      · rintro ⟨z, ⟨hz, hzD⟩, rfl⟩
        exact ⟨(mem_push' hf hA hzD).2 hz, hf.2.2.2.1.mapsTo hzD⟩
    rw [e]
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h2
    have hd : DifferentiableOn ℝ f D := hf.2.1.restrictScalars ℝ
    exact hd.mono fun z hz => by have := hz.2; rwa [points_dWin] at this
  · -- the retraction of the plane onto the closed disk
    let ρ : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
    have hρ : Continuous ρ :=
      ((continuous_const.max continuous_norm).inv₀ fun z => (lt_max_of_lt_left one_pos).ne').smul continuous_id
    have hρ1 : ∀ z, ‖z‖ ≤ 1 → ρ z = z := fun z hz => by
      show (max 1 ‖z‖)⁻¹ • z = z
      rw [max_eq_left hz, inv_one, one_smul]
    have hAc : IsConnected A.trace := by
      have e : ρ '' (A.trace ∪ (points dWin)ᶜ) = A.trace := by
        rw [points_dWin]
        ext z
        constructor
        · rintro ⟨w, hw | hw, rfl⟩
          · rw [hρ1 w (mem_closedBall_zero_iff.1 (hA.2 hw))]; exact hw
          · have hw1 : 1 ≤ ‖w‖ := not_lt.1 fun h => hw (mem_ball_zero_iff.2 h)
            refine hA.1 (mem_sphere_zero_iff_norm.2 ?_)
            show ‖(max 1 ‖w‖)⁻¹ • w‖ = 1
            rw [max_eq_right hw1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
        · exact fun hz => ⟨z, Or.inl hz, hρ1 z (mem_closedBall_zero_iff.1 (hA.2 hz))⟩
      rw [← e]; exact h3.image ρ hρ.continuousOn
    have hBc : IsConnected (push f A).trace := by rw [hT]; exact hAc.image f ((contc hf).mono hA.2)
    have hfr : IsConnected (frontier (points U)) := by
      rw [← rim_image hf]
      refine (isConnected_sphere ?_ 0 zero_le_one).image f ((contc hf).mono Metric.sphere_subset_closedBall)
      rw [Complex.rank_real_complex]; norm_num
    have hC := Lib.N8_2Jordan.isPreconnected_compl U.isOpen hfr.isPreconnected
    obtain ⟨x, hx⟩ := hfr.nonempty
    have hxU : x ∈ (points U)ᶜ := by
      have h5 : x ∈ closure (points U) \ points U := U.isOpen.frontier_eq ▸ hx
      exact h5.2
    exact ⟨hBc.nonempty.mono subset_union_left, hBc.isPreconnected.union x (hrim hx) hxU hC⟩
  · have hz : Function.invFunOn f D (rationalPoint n) ∈ points dWin \ A.trace :=
      image_off hf hA ▸ mem_image_of_mem _ hn.1
    obtain ⟨j, hj⟩ := P202.exists_cell hz
    have e : (push f A).label n = A.label j := P202.layerMean_of_mem hj
    rw [e]
    exact h4 j (P202.index_of_mem hj)

/-- The conditional characteristic function of `TwoValuedCoupling`. -/
def cf (W : Window) (φ : Test W) (A : Layer) : ℂ :=
  charGaussian (∫ z, layerMean W A z * φ z) (greenCov (points W \ A.trace) φ φ)

theorem aesm_cf (W : Window) (ν : Measure Layer) (φ : Test W) : AEStronglyMeasurable (cf W φ) ν := by
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  exact (hcc.measurable.comp_aemeasurable
    ((P202.measurable_mean φ).aemeasurable.prodMk (P202.aemeasurable_off ν φ))).aestronglyMeasurable

theorem meas_ch (W : Window) (φ : Test W) : Measurable fun T : Fld W => cis (T φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)

theorem cf_push (hf : JordanConformalMap f U) {A : Layer} (hA : Neat A) (φ : Test U) :
    cf dWin (tst hf φ) A = cf U φ (push f A) := by
  have e1 : ∫ z, layerMean dWin A z * (tst hf φ) z = ∫ z, layerMean U (push f A) z * φ z := by
    refine (integral_mul_confPushTest (U := U) (V := dWin) (conf_inv hf) φ (layerMean dWin A)).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show layerMean dWin A (Function.invFunOn f D z) * φ z = layerMean U (push f A) z * φ z
    by_cases hz : z ∈ points U
    · rw [push_mean hf hA hz]
    · rw [show φ z = 0 from by_contra fun h => hz (φ.tsupport_subset (subset_tsupport _ h)), mul_zero, mul_zero]
  have e2 : greenCov (points dWin \ A.trace) (tst hf φ) (tst hf φ) = greenCov (points U \ (push f A).trace) φ φ :=
    Lib.N4_1.greenCov_subdomain_transport (U := U) (V := dWin) (conf_inv hf)
      (D := points U \ (push f A).trace) (E := points dWin \ A.trace) sdiff_subset
      (U.isOpen.sdiff (push f A).closed.isClosed) (dWin.isOpen.sdiff A.closed.isClosed) (image_off hf hA) φ φ
  unfold cf
  rw [e1, e2]

/-- **The image of a two-valued map of the disk.** -/
theorem push_map (hf : JordanConformalMap f U) {c a b : ℝ} {F : Fld dWin → Layer} (hF : TwoValuedMap dWin c a b F) :
    TwoValuedMap U c a b fun k => push f (F (back hf k)) := by
  obtain ⟨hFm, h1, -, h3, h4⟩ := hF
  have hp := P202.isProbability_gff (adm_of hf) c
  have hpd := P202.isProbability_gff adm_disk c
  have hpm := measurable_push (contc hf)
  have hG : Measurable fun k : Fld U => push f (F (back hf k)) := hpm.comp (hFm.comp (measurable_back hf))
  have hr : Measurable fun k : Fld U => (k, push f (F (back hf k))) := measurable_id.prodMk hG
  have hrd : Measurable fun h : Fld dWin => (h, F h) := measurable_id.prodMk hFm
  -- the almost sure clauses, read on the field of the window
  have h5 : ∀ᵐ k ∂gffLaw U (fun _ => c), ValidLayer dWin (F (back hf k)) ∧
      volume ((F (back hf k)).trace ∩ points dWin) = 0 ∧ IsConnected ((F (back hf k)).trace ∪ (points dWin)ᶜ) ∧
      ∀ n, CellIndex dWin (F (back hf k)) n → (F (back hf k)).label n = c - a ∨ (F (back hf k)).label n = c + b := by
    have h6 := ae_of_ae_map hrd.aemeasurable h3
    rw [← back_law hf c] at h6
    exact ae_of_ae_map (measurable_back hf).aemeasurable h6
  refine ⟨hG, (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hp, ?_, ?_, fun B hB φ => ?_⟩
  · rw [Measure.map_map measurable_fst hr]; exact Measure.map_id
  · refine P212.ae_graph_of hG (p := fun _ A => ValidLayer U A ∧ volume (A.trace ∩ points U) = 0 ∧
      IsConnected (A.trace ∪ (points U)ᶜ) ∧ ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) ?_
    filter_upwards [h5] with k hk
    exact push_valid hf hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  · have hE : MeasurableSet (F ⁻¹' (push f ⁻¹' B)) := hFm (hpm hB)
    have l1 : ∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂(gffLaw U fun _ => c).map (fun k => (k, push f (F (back hf k)))) =
        ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cis (back hf k (tst hf φ)) ∂gffLaw U fun _ => c := by
      rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) (measurable_snd hB)
        ((meas_ch U φ).comp measurable_fst).aestronglyMeasurable hr.aemeasurable]
      simp only [back_tst]
      rfl
    have l2 : ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cis (back hf k (tst hf φ)) ∂gffLaw U (fun _ => c) =
        ∫ h in F ⁻¹' (push f ⁻¹' B), cis (h (tst hf φ)) ∂gffLaw dWin fun _ => c := by
      rw [← back_law hf c]
      exact (setIntegral_map (f := fun h : Fld dWin => cis (h (tst hf φ))) hE
        (meas_ch dWin _).aestronglyMeasurable (measurable_back hf).aemeasurable).symm
    have l3 : ∫ h in F ⁻¹' (push f ⁻¹' B), cis (h (tst hf φ)) ∂gffLaw dWin (fun _ => c) =
        ∫ h in F ⁻¹' (push f ⁻¹' B), cf dWin (tst hf φ) (F h) ∂gffLaw dWin fun _ => c := by
      have h6 := h4 (push f ⁻¹' B) (hpm hB) (tst hf φ)
      rw [setIntegral_map (f := fun x : Fld dWin × Layer => cis (x.1 (tst hf φ))) (measurable_snd (hpm hB))
        ((meas_ch dWin _).comp measurable_fst).aestronglyMeasurable hrd.aemeasurable] at h6
      refine Eq.trans h6 ?_
      exact setIntegral_map (f := fun x : Fld dWin × Layer => cf dWin (tst hf φ) x.2) (measurable_snd (hpm hB))
        ((aesm_cf dWin _ _).comp_measurable measurable_snd) hrd.aemeasurable
    have l4 : ∫ h in F ⁻¹' (push f ⁻¹' B), cf dWin (tst hf φ) (F h) ∂gffLaw dWin (fun _ => c) =
        ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cf dWin (tst hf φ) (F (back hf k)) ∂gffLaw U fun _ => c := by
      rw [← back_law hf c]
      exact setIntegral_map (f := fun h : Fld dWin => cf dWin (tst hf φ) (F h)) hE
        ((aesm_cf dWin _ _).comp_measurable hFm) (measurable_back hf).aemeasurable
    have l5 : ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cf dWin (tst hf φ) (F (back hf k)) ∂gffLaw U (fun _ => c) =
        ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cf U φ (push f (F (back hf k))) ∂gffLaw U fun _ => c :=
      integral_congr_ae ((ae_restrict_of_ae h5).mono fun k hk => cf_push hf (neat_of hk.1) φ)
    have l6 : ∫ x in Prod.snd ⁻¹' B, cf U φ x.2 ∂(gffLaw U fun _ => c).map (fun k => (k, push f (F (back hf k)))) =
        ∫ k in back hf ⁻¹' (F ⁻¹' (push f ⁻¹' B)), cf U φ (push f (F (back hf k))) ∂gffLaw U fun _ => c :=
      setIntegral_map (f := fun x : Fld U × Layer => cf U φ x.2) (measurable_snd hB)
        ((aesm_cf U _ _).comp_measurable measurable_snd) hr.aemeasurable
    exact l1.trans (l2.trans (l3.trans (l4.trans (l5.trans l6.symm))))

end CriticalFK.P214
