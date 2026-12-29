import CriticalFK.P435Ext

/-! P435, second cut, part 28: the limit of Q8 for all integrable weights, the second one moved by a small amount. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant state Window1)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {w₁ : Win} {B : HField → ℝ≥0∞} {b : ℝ≥0∞}

def nn (κ : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in Ioi 0, κ x

theorem nn_shift (ψ : ℝ → ℝ≥0∞) {h : ℝ} (h0 : 0 ≤ h) : nn (fun m => ψ (m + h)) ≤ nn ψ := by
  unfold nn
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self ((Ioi (0 : ℝ)).indicator ψ) h]
  refine lintegral_mono fun x => ?_
  by_cases hx : 0 < x
  · show (Ioi (0 : ℝ)).indicator (fun m => ψ (m + h)) x ≤ _
    rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), indicator_of_mem (show x + h ∈ Ioi (0 : ℝ) from add_pos_of_pos_of_nonneg hx h0)]
  · show (Ioi (0 : ℝ)).indicator (fun m => ψ (m + h)) x ≤ _
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]; exact zero_le

theorem ed_tri (a b c : ℝ → ℝ≥0∞) (x : ℝ) : ed a c x ≤ ed a b x + ed b c x := by
  unfold ed
  calc (a x - c x) + (c x - a x) ≤ ((a x - b x) + (b x - c x)) + ((c x - b x) + (b x - a x)) := add_le_add tsub_le_tsub_add_tsub tsub_le_tsub_add_tsub
    _ = _ := by ring

theorem shift_lim (φ : Window1) {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0)) : Tendsto (fun n => nn (ed (fun m => en φ (m + h n)) (en φ))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := φ.cont.bounded_above_of_compact_support φ.compact
  obtain ⟨R, hR⟩ := φ.compact.isCompact.bddAbove
  have hz : ∀ x, R < x → φ.fn x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => absurd (hR h) (not_le.2 hx)
  have hr : ∀ n m, ed (fun m => en φ (m + h n)) (en φ) m = ENNReal.ofReal |φ.fn (m + h n) - φ.fn m| := fun n m => ed_real (φ.nonneg _) (φ.nonneg _)
  have e0 : (0 : ℝ≥0∞) = ∫⁻ x in Ioi (0 : ℝ), 0 := by simp
  unfold nn
  rw [e0]
  refine tendsto_lintegral_of_dominated_convergence ((Iic R).indicator fun _ => ENNReal.ofReal (M + M))
    (fun n => measurable_ed ((measurable_en φ).comp (measurable_id.add_const _)) (measurable_en φ)) (fun n => ae_of_all _ fun m => ?_) ?_ (ae_of_all _ fun m => ?_)
  · show ed (fun m => en φ (m + h n)) (en φ) m ≤ _
    rw [hr]
    by_cases hm : m ≤ R
    · rw [indicator_of_mem (show m ∈ Iic R from hm)]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
      · simpa using hM (m + h n)
      · simpa using hM m
    · rw [hz m (not_le.1 hm), hz _ ((not_le.1 hm).trans_le (le_add_of_nonneg_right (h0 n)))]; simp
  · rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · show Tendsto (fun n => ed (fun m => en φ (m + h n)) (en φ) m) atTop (𝓝 0)
    simp only [hr]
    have h1 : Tendsto (fun n => |φ.fn (m + h n) - φ.fn m|) atTop (𝓝 |φ.fn (m + 0) - φ.fn m|) :=
      (((φ.cont.tendsto _).comp (tendsto_const_nhds.add hh)).sub_const _).abs
    rw [add_zero, sub_self, abs_zero] at h1
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this

/-- One comparison of the functional at two pairs of weights. -/
theorem UU_cmp (hB : Measurable B) {C : ℝ≥0∞} (hC : ∀ (l : ℝ) (_ : 0 < l) (κ ψ : ℝ → ℝ≥0∞), Measurable κ → Measurable ψ → UU w₁ B l κ ψ ≤ C * nn κ * nn ψ)
    {l : ℝ} (hl : 0 < l) {κ κ' ψ ψ' e : ℝ → ℝ≥0∞} {f : ℝ → ℝ≥0∞} (mκ : Measurable κ) (mκ' : Measurable κ') (mψ : Measurable ψ) (mψ' : Measurable ψ') (me : Measurable e) (mf : Measurable f)
    (h1 : ∀ x, κ x ≤ κ' x + e x) (h2 : ∀ x, ψ x ≤ ψ' x + f x) :
    UU w₁ B l κ ψ ≤ UU w₁ B l κ' ψ' + (C * nn κ' * nn f + C * nn e * nn ψ) := by
  calc UU w₁ B l κ ψ ≤ UU w₁ B l κ' ψ + UU w₁ B l e ψ := UU_κ hB l mψ mκ' h1
    _ ≤ (UU w₁ B l κ' ψ' + UU w₁ B l κ' f) + UU w₁ B l e ψ := by gcongr; exact UU_ψ hB l mκ' mψ' h2
    _ ≤ (UU w₁ B l κ' ψ' + C * nn κ' * nn f) + C * nn e * nn ψ := by
        gcongr
        · exact hC l hl _ _ mκ' mf
        · exact hC l hl _ _ me mψ
    _ = _ := add_assoc _ _ _

/-- One comparison of the limits. -/
theorem lim_cmp {c x x' y y' C η K P : ℝ≥0∞} (h1 : x ≤ x' + η) (h2 : y ≤ y' + C * η) (hx : x' ≤ K) (hy : y ≤ P) : c * x * y ≤ c * x' * y' + c * (K * C + P) * η := by
  calc c * x * y ≤ c * (x' + η) * y := by gcongr
    _ = c * x' * y + c * η * y := by ring
    _ ≤ c * x' * (y' + C * η) + c * η * P := by gcongr
    _ = c * x' * y' + (c * x' * C * η + c * η * P) := by ring
    _ ≤ c * x' * y' + (c * K * C * η + c * η * P) := by gcongr
    _ = _ := by ring

/-- **The limit of Q8 for integrable weights.** -/
theorem q8_ext {C₀ : ℝ} (hC₀ : 0 < C₀) (hZ : Q8at C₀) (h8 : CriticalFK.S41.Q8_bound) (w : Win) (Ls : List (ℕ × List Cj)) {κ ψ : ℝ → ℝ≥0∞}
    (mκ : Measurable κ) (mψ : Measurable ψ) (fκ : nn κ ≠ ⊤) (fψ : nn ψ ≠ ⊤) {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : Tendsto l atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => UU w₁ (Ag w (Ls.map smt)) (l n) κ fun m => ψ (m + l n * s)) atTop (𝓝 (ENNReal.ofReal C₀ * nn κ * WW w₁ (Ag w (Ls.map smt)) ψ)) := by
  set B := Ag w (Ls.map smt) with hB'
  have hB : Measurable B := measurable_Ag _ _
  have hb : ∀ g, B g ≤ pb w (Ls.map smt).length := Ag_le _ _
  obtain ⟨C, hC, hU⟩ := UU_le w₁ h8 hB hb (pb_ne _ _)
  obtain ⟨C₂, hC₂, hW⟩ := WW_le (w₁ := w₁) hb
  set D := C₂ * pb w (Ls.map smt).length with hD
  have hDf : D ≠ ⊤ := ENNReal.mul_ne_top hC₂ (pb_ne _ _)
  set c := ENNReal.ofReal C₀
  set K := nn κ + 1 with hK
  set P := nn ψ + 1 with hP
  have fK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨fκ, ENNReal.one_ne_top⟩
  have fP : P ≠ ⊤ := ENNReal.add_ne_top.2 ⟨fψ, ENNReal.one_ne_top⟩
  have hWf : WW w₁ B ψ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hDf fψ) (hW ψ mψ)
  refine approx_lim (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fκ) hWf) fun ε hε => ?_
  set E := C * (2 * K + P) + c * (K * D + D * P) with hE
  have fE : E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top fK, fP⟩),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top fK hDf, ENNReal.mul_ne_top hDf fP⟩)⟩
  obtain ⟨η', h1, h2, h3⟩ := small fE hε
  set η := min η' 1 with hη
  have η0 : η ≠ 0 := (lt_min (pos_iff_ne_zero.2 h1) one_pos).ne'
  have η1 : η ≤ 1 := min_le_right _ _
  have h4 : E * η ≤ ε := le_trans (by gcongr; exact min_le_left _ _) h3
  obtain ⟨φ, hφ⟩ := exists_win mκ fκ η0
  obtain ⟨ϕ, hϕ⟩ := exists_win mψ fψ η0
  have mφ := measurable_en φ
  have mϕ := measurable_en ϕ
  have mψn : ∀ n, Measurable fun m => ψ (m + l n * s) := fun n => mψ.comp (measurable_id.add_const _)
  have a1 : nn κ ≤ nn (en φ) + η := (int_ψ mφ (le_ed κ (en φ))).trans (by unfold nn; gcongr)
  have a2 : nn (en φ) ≤ nn κ + η := (int_ψ mκ (le_ed' κ (en φ))).trans (by unfold nn; gcongr)
  have a3 : nn (en φ) ≤ K := a2.trans (by rw [hK]; gcongr)
  have a4 : nn (en ϕ) ≤ P := (int_ψ mψ (le_ed' ψ (en ϕ))).trans (by rw [hP]; unfold nn; gcongr; exact hϕ.trans η1)
  have a5 : nn κ ≤ K := le_self_add
  have a6 : nn ψ ≤ P := le_self_add
  have w1 : WW w₁ B ψ ≤ WW w₁ B (en ϕ) + D * η := (WW_ψ hB mϕ (le_ed ψ (en ϕ))).trans (by gcongr; exact (hW _ (measurable_ed mψ mϕ)).trans (by gcongr))
  have w2 : WW w₁ B (en ϕ) ≤ WW w₁ B ψ + D * η := (WW_ψ hB mψ (le_ed' ψ (en ϕ))).trans (by gcongr; exact (hW _ (measurable_ed mψ mϕ)).trans (by gcongr))
  have w3 : WW w₁ B ψ ≤ D * P := (hW _ mψ).trans (by gcongr; exact a6)
  have w4 : WW w₁ B (en ϕ) ≤ D * P := (hW _ mϕ).trans (by gcongr; exact a4)
  have E1 : c * (K * D + D * P) * η ≤ ε := le_trans (by gcongr; exact le_add_self) h4
  have E2 : C * (2 * K + P) * η ≤ ε := le_trans (by gcongr; exact le_self_add) h4
  refine ⟨fun n => UU w₁ B (l n) (en φ) (en ϕ), c * nn (en φ) * WW w₁ B (en ϕ), q8_list hC₀ hZ h8 w Ls φ ϕ hl h0, ?_, ?_, ?_⟩
  · have hls : Tendsto (fun n => l n * s) atTop (𝓝 0) := by simpa using h0.mul_const s
    have hls0 : ∀ n, 0 ≤ l n * s := fun n => mul_nonneg (hl n).le hs
    filter_upwards [(shift_lim ϕ hls0 hls).eventually (gt_mem_nhds (pos_iff_ne_zero.2 η0))] with n hn
    have hd : nn (ed (fun m => ψ (m + l n * s)) (en ϕ)) ≤ 2 * η := by
      refine (int_ψ (measurable_ed (mψn n) (mϕ.comp (measurable_id.add_const (l n * s)))) (ed_tri _ (fun m => en ϕ (m + l n * s)) _)).trans ?_
      rw [two_mul]
      refine add_le_add ((nn_shift (ed ψ (en ϕ)) (hls0 n)).trans hϕ) hn.le
    have mdn := measurable_ed (mψn n) mϕ
    have md := measurable_ed mκ mφ
    have fin : ∀ {x y : ℝ≥0∞}, x ≤ K → y ≤ P → C * x * nn (ed (fun m => ψ (m + l n * s)) (en ϕ)) + C * nn (ed κ (en φ)) * y ≤ ε := fun {x y} hx hy => by
      calc _ ≤ C * K * (2 * η) + C * η * P := by gcongr; exact hφ
        _ = C * (2 * K + P) * η := by ring
        _ ≤ ε := E2
    exact ⟨(UU_cmp hB hU (hl n) mκ mφ (mψn n) mϕ md mdn (le_ed κ (en φ)) (le_ed _ (en ϕ))).trans (by gcongr; exact fin a3 ((nn_shift ψ (hls0 n)).trans a6)),
      (UU_cmp hB hU (hl n) mφ mκ mϕ (mψn n) md mdn (le_ed' κ (en φ)) (le_ed' _ (en ϕ))).trans (by gcongr; exact fin a5 a4)⟩
  · exact (lim_cmp a1 w1 a3 w3).trans (by gcongr)
  · exact (lim_cmp a2 w2 a5 w4).trans (by gcongr)

end CriticalFK.P435
