import CriticalFK.P860ChordDet
import CriticalFK.P860Law
import CriticalFK.P302VarLaw
import CriticalFK.P25Std

/-!
# P860: the count of the image of one chord in a chart, almost surely
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric IGBlueprint InteractingSLE InteractingSLE.Ito CriticalFK.P302 CriticalFK.P25
open scoped NNReal ENNReal

namespace CriticalFK.P860

theorem measurable_coord {f : SphereMap} (hf : Gd f) : Measurable (IGBlueprint.H.indicator (localCoord f)) := by
  classical
  have h : IGBlueprint.H.indicator (localCoord f) = IGBlueprint.H.piecewise (localCoord f) (fun _ => (0 : ℂ)) := by
    ext z; simp [Set.indicator, Set.piecewise]
  rw [h]
  exact hf.diff.continuousOn.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) QuantumZipper.isOpen_H.measurableSet

theorem measurableSet_Rg {f : SphereMap} (hf : Gd f) (X : ℂ) (R : ℝ) (k : ℕ) : MeasurableSet (Rg f X R k) := by
  have h1 : Rg f X R k = IGBlueprint.H ∩ ((IGBlueprint.H.indicator (localCoord f)) ⁻¹' closedBall X (3 * R) ∩
      {w | 1 / ((k : ℝ) + 1) ≤ ‖w‖ ∧ ‖w‖ ≤ k + 1}) := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by show IGBlueprint.H.indicator (localCoord f) w ∈ closedBall X (3 * R); rw [indicator_of_mem h1]; exact h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      have h2' : IGBlueprint.H.indicator (localCoord f) w ∈ closedBall X (3 * R) := h2
      rw [indicator_of_mem h1] at h2'
      exact h2'
  rw [h1]
  exact QuantumZipper.isOpen_H.measurableSet.inter ((measurable_coord hf isClosed_closedBall.measurableSet).inter
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)).measurableSet)

/-- The area bound. -/
theorem area_Rg {f : SphereMap} (hf : Gd f) (X : ℂ) (R : ℝ) (k : ℕ) :
    ∫⁻ w in Rg f X R k, (1 + ‖deriv (localCoord f) w‖ₑ ^ 2) ≠ ⊤ := by
  set O := IGBlueprint.H ∩ localCoord f ⁻¹' ball X (3 * R + 1) with hOd
  have hO : IsOpen O := hf.diff.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_ball
  have h1 : Rg f X R k ⊆ O := fun w hw => ⟨hw.1, lt_of_le_of_lt hw.2.1 (by linarith)⟩
  have h2 := QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hO (hf.diff.mono inter_subset_left) (hf.injOn.mono inter_subset_left)
  have h3 : volume (localCoord f '' O) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (x := X) (r := 3 * R + 1)).ne (measure_mono ?_)
    rintro _ ⟨w, hw, rfl⟩; exact hw.2
  have h4 : volume (Rg f X R k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : ℂ)) (r := (k : ℝ) + 1)).ne (measure_mono fun w hw => ?_)
    rw [mem_closedBall_zero_iff]; exact hw.2.2.2
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
  exact ENNReal.add_ne_top.2 ⟨h4, ne_top_of_le_ne_top (h2 ▸ h3) (lintegral_mono_set h1)⟩

/-- The first value of the observable on the ring. -/
theorem N0_le {ρL ρR : Fin 1 → ℝ} (hL : Wt ρL) (hR : Wt ρR) {k : ℕ} {z : ℂ} (hz : 0 < z.im) (h1 : 1 / ((k : ℝ) + 1) ≤ ‖z‖)
    (h2 : ‖z‖ ≤ k + 1) : N0 (fun _ => 0) (fun _ => 0) ρL ρR z ≤ Real.exp (Real.log (k + 1)) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) h1
  set L := Real.log ((k : ℝ) + 1) with hL'
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have a1 : Real.log ‖z‖ ≤ L := Real.log_le_log hzn h2
  have a2 : -L ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (by positivity) h1
    rwa [one_div, Real.log_inv] at this
  have a3 : Real.log z.im ≤ L := (Real.log_le_log hz ((le_abs_self _).trans (Complex.abs_im_le_norm z))).trans a1
  unfold N0 obs lobs
  refine Real.exp_le_exp.2 ?_
  simp only [coordF, Fin.sum_univ_one, Fin.isValue, Complex.ofReal_zero, sub_zero, mul_zero, Complex.zero_re, zero_add]
  rcases hL with h | h <;> rcases hR with h' | h' <;> rw [h, h'] <;> linarith

/-- The evolution of the word with one force point on each side. -/
theorem evo_adj {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X' : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {l r : ℝ}
    (hEv : Evolves 4 (Word.adjacent l r) P F (Stage.toDrive ∘ X') B) : IsIntegratedSLEEvolution 4 (nL := 1) (nR := 1) (fun _ => 0) (fun _ => 0) (fun _ => l) (fun _ => r) P F
      (fun t ω => (X' ω).W t) (fun i t ω => (X' ω).V .left i t) (fun i t ω => (X' ω).V .right i t) B (fun ω => (X' ω).life) := by
  have h1 : IsIntegratedSLEEvolution 4 (nL := 1) (nR := 1) (Word.adjacent l r).xL (Word.adjacent l r).xR (Word.adjacent l r).ρL (Word.adjacent l r).ρR P F
    (fun t ω => (X' ω).W t) (fun i t ω => (X' ω).V .left i t) (fun i t ω => (X' ω).V .right i t) B (fun ω => (X' ω).life) := hEv.2
  have a1 : ((Word.adjacent l r).xL : Fin 1 → ℝ) = fun _ => 0 := funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have a2 : ((Word.adjacent l r).xR : Fin 1 → ℝ) = fun _ => 0 := funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have a3 : ((Word.adjacent l r).ρL : Fin 1 → ℝ) = fun _ => l := funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have a4 : ((Word.adjacent l r).ρR : Fin 1 → ℝ) = fun _ => r := funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  rw [a1, a2, a3, a4] at h1
  exact h1

open Classical in
/-- The driving data of a random stage are measurable. -/
theorem measurable_data {Ω : Type} [MeasurableSpace Ω] {X' : Ω → Stage} (hXm : Measurable X') : Measurable fun ω => ((X' ω).W, (X' ω).V) := by
  have h1 : Measurable fun d : Drive => (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) := comap_measurable _
  have h2 : Measurable fun a : Stage => a.toDrive := measurable_fst.comp Lib.PathMeasurable.measurable_obs
  exact ((measurable_fst.comp h1).prodMk ((measurable_fst.comp measurable_snd).comp h1)).comp (h2.comp hXm)

/-- Brownian paths are Hölder continuous. -/
theorem hol_bm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) ∧ ∀ N : ℕ, Hol (rpath (B · ω)) N := by
  have ha : ∀ n : ℕ, (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1) < 1 / 2 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  filter_upwards [ae_all_iff.2 fun n : ℕ => QuantumZipper.RS.bm_holder hB (ha n), hB.cont] with ω hh hc
  refine ⟨hc, fun N a ha' => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / 2 - a by linarith)
  obtain ⟨Ch, hCh⟩ := hh n (N : ℝ≥0)
  refine ⟨|Ch|, by positivity, ?_⟩
  have key : ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, t < s → |s - t| ≤ 1 / 2 →
      |rpath (B · ω) s - rpath (B · ω) t| ≤ |Ch| * |s - t| ^ a := by
    intro s hs t ht hts hst
    rw [abs_of_pos (sub_pos.2 hts)] at hst ⊢
    have h1 := hCh t.toNNReal (by rw [Real.toNNReal_le_iff_le_coe]; simpa using ht.2) (s - t).toNNReal (Real.toNNReal_pos.2 (sub_pos.2 hts)) (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_pos.2 hts).le]; simpa using hst)
    rw [← Real.toNNReal_add ht.1 (sub_pos.2 hts).le, add_sub_cancel, Real.coe_toNNReal _ (sub_pos.2 hts).le] at h1
    refine h1.trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge (sub_pos.2 hts) (by linarith) (show a ≤ 1 / 2 - 1 / ((n : ℝ) + 1) by linarith)
    have h3 := le_abs_self Ch
    have h4 : 0 ≤ (s - t) ^ a := Real.rpow_nonneg (sub_pos.2 hts).le _
    have h5 : 0 ≤ (s - t) ^ (1 / 2 - 1 / ((n : ℝ) + 1)) := Real.rpow_nonneg (sub_pos.2 hts).le _
    exact (mul_le_mul_of_nonneg_right h3 h5).trans (mul_le_mul_of_nonneg_left this (abs_nonneg _))
  intro s hs t ht hst
  rcases lt_trichotomy t s with h | rfl | h
  · exact key s hs t ht h hst
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm (rpath (B · ω) s), abs_sub_comm s]; rw [abs_sub_comm s] at hst
    exact key t ht s hs h hst

/-- The count on the sample space of the evolution. -/
theorem ae_core {f : SphereMap} (hf : Gd f) {l r : ℝ} (hl : l = 0 ∨ l = -1) (hr : r = 0 ∨ r = -1) {X : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {k : ℕ} (hfar : Far f X R₀ k) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X' : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} (hXm : Measurable X')
    (hE : IsIntegratedSLEEvolution 4 (nL := 1) (nR := 1) (fun _ => 0) (fun _ => 0) (fun _ => l) (fun _ => r) P F
      (fun t ω => (X' ω).W t) (fun i t ω => (X' ω).V .left i t) (fun i t ω => (X' ω).V .right i t) B (fun ω => (X' ω).life))
    (hae : ∀ᵐ ω ∂P, (X' ω).generated) (hlife : ∀ᵐ ω ∂P, (X' ω).life = ⊤)
    (hinj : ∀ᵐ ω ∂P, InjOn (X' ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X' ω).life})
    (hsimple : ∀ᵐ ω ∂P, (X' ω).path.Simple ∧ halfChord (X' ω).path) :
    ∀ᵐ ω ∂P, TCq (fun q => f ((X' ω).path.run q)) X R₀ := by
  have hD := measurable_data hXm
  have hWm : ∀ t, Measurable fun ω => (X' ω).W t := fun t => (measurable_pi_apply t).comp (measurable_fst.comp hD)
  have hVm : ∀ (s : Side) (i : ℕ) (t : ℝ≥0), Measurable fun ω => (X' ω).V s i t := fun s i t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp (measurable_snd.comp hD)))
  have hBm : ∀ t, Measurable (B t) := fun t => (hE.1.2.1 t).mono (F.le t) le_rfl
  have hBH := hol_bm hE.1.1
  have hlW : Wt (fun _ : Fin 1 => l) := hl
  have hrW : Wt (fun _ : Fin 1 => r) := hr
  have hint := ae_integral_finite hE hlife hWm (fun i t => hVm .left i t) (fun i t => hVm .right i t) hBm
    (g := fun w => 1 + ‖deriv (localCoord f) w‖ₑ ^ 2) (measurable_const.add ((measurable_deriv _).enorm.pow_const 2)) (measurableSet_Rg hf X R₀ k)
    (fun z hz => hz.1) (fun z hz => N0_le hlW hrW hz.1 hz.2.2.1 hz.2.2.2) (area_Rg hf X R₀ k)
  filter_upwards [hint, hBH, hae, hlife, hinj, hsimple, hE.2.2.2.2] with ω h1 h2 h3 h5 h6 h7 h8
  rw [h5] at h8
  have h6' : InjOn (X' ω).η univ := h6.mono fun t _ => by show (t : ℝ≥0∞) ≤ (X' ω).life; rw [h5]; exact le_top
  have hT := fun (z : ℂ) (hz : 0 < z.im) (s : ℝ≥0) hs => le_Tsup (ρL := fun _ => l) (ρR := fun _ => r) (W := fun t ω => (X' ω).W t)
    (VL := fun i t ω => (X' ω).V .left i t) (VR := fun i t ω => (X' ω).V .right i t) (B := B) (ω := ω) h8 h2.1 hz (s := s) hs
  exact tcq_path hf h3 h5 h6' h7.1 h7.2 hlW hrW h8 h2.2 hR₀ hfar hT h1

/-- **The chord theorem.** The chart is fixed. -/
theorem ae_tcq {f : SphereMap} (hf : Gd f) {l r : ℝ} (hl : l = 0 ∨ l = -1) (hr : r = 0 ∨ r = -1) {X : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {k : ℕ} (hfar : Far f X R₀ k) {F' : Curve → Prop} (hF' : Measurable F')
    (hF : ∀ c : Curve, halfChord c → TCq (fun q => f (c.run q)) X R₀ → F' c) :
    ∀ᵐ c ∂chordal 4 (Word.adjacent l r), F' c := by
  have h4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  set w := Word.adjacent l r with hwd
  have hw : w.legal := Lib.N7_1.legal_adj (by rcases hl with h | h <;> rw [h] <;> norm_num) (by rcases hr with h | h <;> rw [h] <;> norm_num)
  obtain ⟨e, X', hR, hX, hmap⟩ : IsStageLaw 4 w (stageLaw 4 w) :=
    Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw four_pos hw.1)
  have hlife : ∀ᵐ ω ∂e.law, (X' ω).life = ⊤ := by
    have h1 := Lib.N6_3.ae_life_legal (k := 4) four_pos hw
    rw [← hmap] at h1
    exact ae_of_ae_map hX h1
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X' ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X' ω).life} := by
    have h1 := Lib.N7_4Fin.ae_inj_ord h4 (Lib.N5_2.ready_of_legal hw)
    rw [← hmap] at h1
    exact ae_of_ae_map hX h1
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR
  have := hEv.1
  have hpath : AEMeasurable Stage.path (e.law.map X') := by
    rw [hmap]; exact Lib.PathMeasurable.aemeasurable_path four_pos hw.1
  have e2 : chordal 4 w = e.law.map (Stage.path ∘ X') := by
    show (stageLaw 4 w).map Stage.path = _
    rw [← hmap, AEMeasurable.map_map_of_aemeasurable hpath hX]
  have hsimple : ∀ᵐ ω ∂e.law, (X' ω).path.Simple ∧ halfChord (X' ω).path := by
    have h1 := Lib.N7_4.ae_simple_halfChord_legal h4 hw
    rw [e2] at h1
    exact ae_of_ae_map (hpath.comp_aemeasurable hX) h1
  have hc := ae_core hf hl hr hR₀ hfar hXm (evo_adj hEv) (hae.mono fun _ h => h.2) hlife hinj hsimple
  rw [e2, ae_map_iff (hpath.comp_aemeasurable hX) (measurableSet_setOfPred.2 hF')]
  filter_upwards [hc, hsimple] with ω h1 h2
  exact hF _ h2.2 h1

end CriticalFK.P860
