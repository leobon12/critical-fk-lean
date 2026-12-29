import CriticalFK.P290Main
import CriticalFK.P290Meas

/-! P290, 38: near the critical value the integrals over the whole chain and over one cut disk are close, up to small shifts of the tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

/-- **Rare events of the whole chain.** -/
theorem rare_big (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ⊤) : ∃ e : ℝ≥0∞, 0 < e ∧ ∀ᶠ γ in lim2, NearBelow γ →
    ∀ (s : Side) (G : Bead γ → ℝ≥0∞), Measurable G → ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ ≤ e →
      kap γ * disksUpTo γ ({r | 1 ≤ sumOf G (sector γ (sideOf s) r)} ∩ Sq γ α β) ≤ δ := by
  have hk := ne1_one_pos
  have hk' : ne1 1 ≠ ⊤ := ((ne1_le 1).trans_lt ENNReal.one_lt_top).ne
  set δ' := ne1 1 * δ / 2 with hd
  have hd' : 0 < δ' := ENNReal.half_pos (ENNReal.mul_pos hk.ne' hδ.ne').ne'
  have hdt : δ' ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top hk' hδ') two_ne_zero
  obtain ⟨C, hC, ev⟩ := rare_chain I.hL I.hQ I.hC I.hCL I.h1 I.hm I.h4 I.ht hα hαβ hd'
  refine ⟨δ' / (C + 1), ENNReal.div_pos hd'.ne' (ENNReal.add_ne_top.2 ⟨hC.ne, ENNReal.one_ne_top⟩), ?_⟩
  filter_upwards [ev] with γ h1 hγ s G hG hs
  obtain ⟨c, hW⟩ := exists_weld I.h1 hγ
  have h2 := h1 hγ s G hG
  have h3 : C * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ ≤ δ' := by
    calc _ ≤ (C + 1) * (δ' / (C + 1)) := mul_le_mul' (self_le_add_right _ _) hs
      _ ≤ δ' := ENNReal.mul_div_le
  have h4 : kap γ * ∫⁻ r in Sq γ α β, ne1 (sumOf G (sector γ (sideOf s) r)) ∂disksUpTo γ ≤ ne1 1 * δ :=
    h2.trans ((add_le_add le_rfl h3).trans (ENNReal.add_halves _).le)
  have mS := measurableSet_Sq γ α β
  have ms : AEMeasurable (fun r => sector γ (sideOf s) r) (disksUpTo γ) := by
    cases s
    exacts [measurable_fst.comp_aemeasurable hW.meas, measurable_snd.comp_aemeasurable hW.meas]
  have a1 : AEMeasurable (fun r => ne1 (sumOf G (sector γ (sideOf s) r))) ((disksUpTo γ).restrict (Sq γ α β)) :=
    ((measurable_ne1.comp (S13V.meas_sumOf hG)).comp_aemeasurable ms).restrict
  have h5 := mul_le_mul' (le_refl (kap γ)) (mul_meas_ge_le_lintegral₀ a1 (ne1 1))
  have h5 := h5.trans h4
  rw [Measure.restrict_apply' mS, mul_left_comm] at h5
  refine ((ENNReal.mul_le_mul_iff_right hk.ne' hk').1 (le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono ?_))) h5))
  exact fun p hp => ⟨ne1_mono hp.1, hp.2⟩

/-- **The exceptional event is rare**: all parameters at once. -/
theorem exists_params (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {η cut : ℝ} (hη : 0 < η) (hcut : 0 < cut) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ⊤) :
    ∃ (c : ℝ) (b : ℝ≥0∞) (d : ℝ), 0 < c ∧ c ≤ cut ∧ b ≠ 0 ∧ b ≠ ⊤ ∧ ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * b⁻¹ ≤ ENNReal.ofReal η ∧ 0 < d ∧
      ∀ᶠ γ in lim2, NearBelow γ → ∀ M : NSet γ, (∀ᵐ h ∂Bd γ, h ∈ M.N) → ∀ s : Side,
        kap γ * disksUpTo γ ({r | 1 ≤ sumOf (topB M (smallA M s c d) (smallA_inv M s c d)) (sector γ (sideOf s) r)} ∩ Sq γ α β) ≤ δ ∧
        kap γ * disksUpTo γ ({r | 1 ≤ sumOf (fun x => b * wtB M x) (sector γ (sideOf s) r)} ∩ Sq γ α β) ≤ δ := by
  obtain ⟨e, he, ev⟩ := rare_big I hα hαβ hδ hδ'
  obtain ⟨b, b0, b1, hb⟩ := wt_small I.hL I.hQ he
  have hbt : b ≠ ⊤ := (b1.trans_lt ENNReal.one_lt_top).ne
  obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 < u ∧ ENNReal.ofReal u * b⁻¹ ≤ ENNReal.ofReal η := by
    have hb' : 0 < b.toReal := ENNReal.toReal_pos b0.ne' hbt
    refine ⟨η * b.toReal, by positivity, ?_⟩
    rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal hbt, mul_assoc, ENNReal.mul_inv_cancel b0.ne' hbt, mul_one]
  let c := min cut (u ^ (4 : ℝ))
  have hc : 0 < c := lt_min hcut (Real.rpow_pos_of_pos u0 _)
  have hcu : c ^ (1 / 4 : ℝ) ≤ u := by
    refine (Real.rpow_le_rpow hc.le (min_le_right _ _) (by norm_num)).trans ?_
    rw [← Real.rpow_mul u0.le]; norm_num
  obtain ⟨d1, k1, h1⟩ := small_side I.hL I.hQ hc he .left
  obtain ⟨d2, k2, h2⟩ := small_side I.hL I.hQ hc he .right
  refine ⟨c, b, min d1 d2, hc, min_le_left _ _, b0.ne', hbt, (mul_le_mul' (ENNReal.ofReal_le_ofReal hcu) le_rfl).trans hu, lt_min k1 k2, ?_⟩
  filter_upwards [ev, hb, h1, h2] with γ e1 e2 e3 e4 hγ M hM s
  constructor
  · refine e1 hγ s _ (topB_meas _ _ (smallA_meas _ _ _ _)) ?_
    rw [topB_int _ _ (smallA_meas _ _ _ _)]
    cases s
    · exact le_trans (measure_mono (t := {h | c ≤ (per γ h).toReal ∧ (len γ .left h).toReal ≤ d1}) fun h hh => ⟨hh.2.1, hh.2.2.trans (min_le_left _ _)⟩) e3
    · exact le_trans (measure_mono (t := {h | c ≤ (per γ h).toReal ∧ (len γ .right h).toReal ≤ d2}) fun h hh => ⟨hh.2.1, hh.2.2.trans (min_le_right _ _)⟩) e4
  · refine e1 hγ s _ (measurable_const.mul (measurable_wtB _)) (le_trans (lintegral_mono_ae ?_) e2)
    filter_upwards [hM] with h hh
    show ne1 (b * wtB M (Bead.of γ h)) ≤ _
    unfold wtB; rw [lenB_of _ _ hh, lenB_of _ _ hh]; exact le_rfl

variable {γ : ℝ} {M : NSet γ}

theorem winB_le {φ : ℝ → ℝ} (h : ∀ x, φ x ≤ 1) (t s : Side) (g : BeadTest) (C : Chain (Bead γ)) : winB M φ t s g C ≤ 1 := by
  unfold winB
  exact mul_le_one' (ENNReal.ofReal_le_one.2 (h _)) (lapB_le _ _ _)

/-- Products of the numbers. -/
theorem prod_est {u v ω : ℝ} (hv : 0 ≤ v) (hω : 0 ≤ ω) (h : u ≤ v + ω) {a a' b b' : ℝ≥0∞} (ha : a ≤ a') (hb : b ≤ b') (ha' : a' ≤ 1) (hb' : b' ≤ 1) :
    ENNReal.ofReal u * (a * b) ≤ ENNReal.ofReal v * (a' * b') + ENNReal.ofReal ω := by
  calc _ ≤ (ENNReal.ofReal v + ENNReal.ofReal ω) * (a' * b') := by
        rw [← ENNReal.ofReal_add hv hω]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) (mul_le_mul' ha hb)
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (mul_le_one' ha' hb'))

/-- The rearrangement of a product of two windows. -/
theorem win_prod {φ χ : ℝ → ℝ} (h : ∀ x, 0 ≤ φ x) (g g' : BeadTest) (C C' : Chain (Bead γ)) :
    winB M φ .left .right g C * winB M χ .right .left g' C' =
      ENNReal.ofReal (φ (sumOf (lenB M .left) C).toReal * χ (sumOf (lenB M .right) C').toReal) * (lapB M .right g C * lapB M .left g' C') := by
  unfold winB; rw [ENNReal.ofReal_mul (h _)]; ring

/-- The rest bounds the other beads. -/
theorem rest_le {r : RawChain (Dec hWin 1)} (s : Side) {n' : ℕ} (h : n' ≠ mainIdx γ (fields r)) {y : ℝ × Dec hWin 1} (hy : r n' = some y) :
    len γ s y.2.1 ≤ restLen γ (fields r) := by
  unfold restLen
  refine le_trans ?_ (ENNReal.le_tsum n')
  rw [ite_eq_right h]
  unfold perim; rw [P287.fields_some hy, Option.elim_some]
  cases s; exacts [self_le_add_right _ _, self_le_add_left _ _]

/-- The length of the chain and of the main bead. -/
theorem len_close {r : RawChain (Dec hWin 1)} {α β d : ℝ} (hα : 0 < α) (hr : r ∈ Sq γ α β) (hd : 0 ≤ d) (s : Side) {l : ℝ} {x : Dec hWin 1}
    (hn : r (mainIdx γ (fields r)) = some (l, x)) (h : restLen γ (fields r) ≤ ENNReal.ofReal d) :
    |(chainLen γ s (fields r)).toReal - (len γ s x.1).toReal| ≤ d := by
  have hf : chainLen γ s (fields r) ≠ ⊤ := fun h0 => by
    have h1 : (chainLen γ s (fields r)).toReal ∈ Icc α β := by cases s; exacts [hr.1, hr.2]
    rw [h0] at h1
    exact absurd h1.1 (not_le.2 hα)
  have e : chainLen γ s (fields r) = len γ s x.1 + ∑' n, if n = mainIdx γ (fields r) then 0 else ((fields r) n).elim 0 fun p => len γ s p.2 := by
    unfold chainLen
    rw [ENNReal.tsum_eq_add_tsum_ite (mainIdx γ (fields r)), P287.fields_some hn]
    refine congrArg _ (tsum_congr fun n => ?_)
    by_cases k : n = mainIdx γ (fields r)
    · rw [ite_eq_left k, ite_eq_left k]
    · rw [ite_eq_right k, ite_eq_right k]
  have a1 : ∑' n, (if n = mainIdx γ (fields r) then 0 else ((fields r) n).elim 0 fun p => len γ s p.2) ≤ ENNReal.ofReal d := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) h
    by_cases k : n = mainIdx γ (fields r)
    · rw [ite_eq_left k, ite_eq_left k]
    · rw [ite_eq_right k, ite_eq_right k]
      unfold perim
      cases fields r n with
      | none => exact le_rfl
      | some p => cases s; exacts [self_le_add_right _ _, self_le_add_left _ _]
  rw [e] at hf ⊢
  have h2 := ENNReal.add_ne_top.1 hf
  rw [ENNReal.toReal_add h2.1 h2.2, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal hd a1

end CriticalFK.P290
