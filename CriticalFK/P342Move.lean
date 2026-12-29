import CriticalFK.P35SlabClass
import CriticalFK.P53ConformalClass

/-! P342: for a fixed finite end w outside the patch, the maximum sampler moved to w, with its charge, has the null sets of the
ordinary field with a free height. Local comparison with zero boundary fields in two translated disks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P342
open S15 MoT.S03S2

theorem gff_null {D U : Window} (hD : Greenian D) (hUD : insideCompactly U D) (hne : (points U).Nonempty) (ρ : Test U)
    (hρ : (∫ z, ρ z) = 1) {A : Set (Fld U)} (hA : MeasurableSet A) (hpin : ∀ k, S01.pin ρ k ∈ A ↔ k ∈ A) :
    (∀ᵐ k ∂S01.pinnedReference U ρ, k ∈ A) ↔ ∀ᵐ h ∂gffLaw D 0, restrictField U h ∈ A := by
  have h := P53.pinned_gff_equivalent hD hUD hne ρ hρ
  have hs : U ≤ D := subset_closure.trans hUD.2
  have h2 := ae_map_iff (μ := gffLaw D 0) (p := fun k => k ∈ A) (P50.measurable_pin_restrict hs ρ).aemeasurable hA
  rw [← P35.ae_congr_class h, h2]
  exact eventually_congr (ae_of_all _ fun h => hpin _)

/-- The logarithm cut off near 0. -/
def cutLog (ε : ℝ) (z : ℂ) : ℝ := -(2 * Real.log (max ε ‖z‖))

theorem cutLog_lip {ε : ℝ} (hε : 0 < ε) : LipschitzWith (Real.toNNReal (2 / ε)) (cutLog ε) := by
  have key : ∀ a b : ℝ, ε ≤ a → ε ≤ b → Real.log a - Real.log b ≤ |a - b| / ε := by
    intro a b ha hb
    have ha' := hε.trans_le ha
    have hb' := hε.trans_le hb
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hε hb)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have h1 := key _ _ (le_max_left ε ‖x‖) (le_max_left ε ‖y‖)
  have h2 := key _ _ (le_max_left ε ‖y‖) (le_max_left ε ‖x‖)
  rw [abs_sub_comm] at h2
  have h3 : |max ε ‖x‖ - max ε ‖y‖| ≤ dist x y := by
    have h4 := abs_max_sub_max_le_abs ‖x‖ ‖y‖ ε
    rw [max_comm ‖x‖, max_comm ‖y‖] at h4
    exact h4.trans ((abs_norm_sub_norm_le x y).trans (dist_eq_norm x y).ge)
  have h4 := div_le_div_of_nonneg_right h3 hε.le
  have e : 2 / ε * dist x y = 2 * (dist x y / ε) := by ring
  rw [e]
  unfold cutLog
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The patch seen from w. -/
def seen (U : Window) (w : ℂ) : Window := ⟨(fun z => z + w) ⁻¹' points U, U.isOpen.preimage (by fun_prop)⟩

theorem seen_closure {U : Window} {w : ℂ} : closure (points (seen U w)) = (fun z => z + w) ⁻¹' closure (points U) :=
  ((Homeomorph.addRight w).preimage_closure (points U)).symm

theorem seen_conf {U : Window} (w : ℂ) : MoT.Conf (fun z : ℂ => z - w) U (seen U w) :=
  ⟨by fun_prop, fun x _ y _ h => sub_left_inj.1 h, fun z hz => by change z - w + w ∈ points U; rwa [sub_add_cancel]⟩

/-- Change of coordinate and of the charge term on the patch. -/
def back (U : Window) (w : ℂ) (k : Fld (seen U w)) : Fld U :=
  MoT.S03F1.comp U (fun z => z - w) (k + regular (seen U w) (fun z => -(2 * Real.log ‖z‖)))

theorem measurable_back (U : Window) (w : ℂ) : Measurable (back U w) :=
  (MoT.S03F1.measurable_comp (seen_conf w)).comp (Lib.N25_2.measurable_add_fld _)

theorem back_shift {U : Window} (w : ℂ) (k : Fld (seen U w)) (c : ℝ) : back U w (shift k c) = shift (back U w k) c := by
  unfold back
  rw [P53.shift_add_field, P53.comp_shift (seen_conf w)]

/-- The class of a patch does not feel the translation and the charge term. -/
theorem move_null {U : Window} {w : ℂ} (hK : IsCompact (closure (points U))) (hw : w ∉ closure (points U))
    (hne : (points U).Nonempty) (ρ : Test U) (hρ : (∫ z, ρ z) = 1) (σ : Test (seen U w)) (hσ : (∫ z, σ z) = 1)
    {B : Set (Fld U)} (hB : MeasurableSet B) (hs : ∀ k c, shift k c ∈ B ↔ k ∈ B) :
    (∀ᵐ k ∂S01.pinnedReference (seen U w) σ, back U w k ∈ B) ↔ ∀ᵐ k ∂S01.pinnedReference U ρ, k ∈ B := by
  have hKV : IsCompact (closure (points (seen U w))) := by
    rw [seen_closure]; exact (Homeomorph.addRight w).isCompact_preimage.2 hK
  obtain ⟨s, hs0, hsV⟩ : ∃ s : ℝ, 0 < s ∧ closure (points (seen U w)) ⊆ Metric.ball 0 s := by
    obtain ⟨s, h⟩ := hKV.isBounded.subset_ball 0
    exact ⟨max s 1, lt_max_of_lt_right one_pos, h.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ points (seen U w), ε ≤ ‖z‖ := by
    have h0 : (0 : ℂ) ∈ (closure (points (seen U w)))ᶜ := by
      rw [seen_closure]; change ¬ (0 + w ∈ closure (points U)); rwa [zero_add]
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 h0
    refine ⟨ε, hε, fun z hz => not_lt.1 fun hlt => h ?_ (subset_closure hz)⟩
    rwa [Metric.mem_ball, dist_zero_right]
  have hr : 0 < s + 1 := by linarith
  let D₀ : Window := S01.diskWindow 0 (s + 1)
  let D₁ : Window := S01.diskWindow 0 s
  let Dw : Window := S01.diskWindow w (s + 1)
  have hVD₁ : seen U w ≤ D₁ := subset_closure.trans hsV
  have hD₁₀ : D₁ ≤ D₀ := Metric.ball_subset_ball (by linarith)
  have hVD₀ : insideCompactly (seen U w) D₀ := ⟨hKV, hsV.trans (Metric.ball_subset_ball (by linarith))⟩
  have hUDw : insideCompactly U Dw := ⟨hK, fun z hz => by
    have h1 : z - w ∈ closure (points (seen U w)) := by
      rw [seen_closure]; change z - w + w ∈ closure (points U); rwa [sub_add_cancel]
    have h2 := Metric.ball_subset_ball (show s ≤ s + 1 by linarith) (hsV h1)
    change dist z w < s + 1
    rw [dist_eq_norm]
    have h3 : dist (z - w) 0 < s + 1 := h2
    rwa [dist_zero_right] at h3⟩
  have hneV : (points (seen U w)).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z - w, (seen_conf w).maps hz⟩
  have hD : MoT.ConfOnto (fun z : ℂ => z - w) Dw D₀ := by
    refine ⟨by fun_prop, fun z hz => ?_, fun x _ y _ h => sub_left_inj.1 h, fun z hz => ⟨z + w, ?_, by simp⟩⟩
    · have h : dist z w < s + 1 := hz
      change dist (z - w) 0 < s + 1
      rwa [dist_zero_right, ← dist_eq_norm]
    · have h : dist z 0 < s + 1 := hz
      change dist (z + w) w < s + 1
      rwa [dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
  have hGD₀ := P53.disk_greenian 0 hr
  have mBack := measurable_back U w hB
  -- 1. from the pinned field to the disk
  have s1 := gff_null hGD₀ hVD₀ hneV σ hσ (A := back U w ⁻¹' B) mBack fun k => by
    change back U w (shift k _) ∈ B ↔ _
    rw [back_shift, hs]; rfl
  -- 2. the charge term
  have hZ := Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero hGD₀.2
  have hc := MoT.S03F4.local_equiv (MoT.S03F2.Cell.disk 0 (s + 1)) hs0 (show s < s + 1 by linarith) hZ
    (g := cutLog ε) ((cutLog_lip hε).locallyLipschitz.locallyLipschitzOn)
  have mCr : Measurable fun k : Fld D₁ => MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) :=
    (MoT.S03F1.measurable_comp (seen_conf w)).comp (Lib.N2_3R.measurable_restrictField hVD₁)
  have hA : MeasurableSet {k : Fld D₁ | MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) ∈ B} := mCr hB
  have hloc : LocallyIntegrableOn (cutLog ε) (points D₀) := loc_cont (cutLog_lip hε).continuous.continuousOn
  have m1 : Measurable fun h : Fld D₀ => restrictField D₁ (h + regular D₀ (cutLog ε)) :=
    (Lib.N2_3R.measurable_restrictField hD₁₀).comp (Lib.N25_2.measurable_add_fld _)
  have m2 : Measurable fun h : Fld D₀ => restrictField D₁ h := Lib.N2_3R.measurable_restrictField hD₁₀
  have t1 := ae_map_iff (μ := gffLaw D₀ 0) (p := fun k => k ∈ {k : Fld D₁ | MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) ∈ B}) m1.aemeasurable hA
  have t2 := ae_map_iff (μ := gffLaw D₀ 0) (p := fun k => k ∈ {k : Fld D₁ | MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) ∈ B}) m2.aemeasurable hA
  have s2 : (∀ᵐ h ∂gffLaw D₀ 0, restrictField (seen U w) h ∈ back U w ⁻¹' B) ↔
      ∀ᵐ h ∂gffLaw D₀ 0, MoT.S03F1.comp U (fun z => z - w) h ∈ B := by
    have e1 : ∀ h : Fld D₀, back U w (restrictField (seen U w) h) =
        MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) (restrictField D₁ (h + regular D₀ (cutLog ε)))) := by
      intro h
      rw [rest_rest hVD₁ hD₁₀, rest_add (hVD₁.trans hD₁₀), rest_reg (hVD₁.trans hD₁₀) hloc, back]
      congr 2
      refine reg_congr fun z hz => ?_
      change _ = -(2 * Real.log (max ε ‖z‖))
      rw [max_eq_right (hεV z hz)]
    have e2 : ∀ h : Fld D₀, MoT.S03F1.comp U (fun z => z - w) h =
        MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) (restrictField D₁ h)) := by
      intro h
      rw [rest_rest hVD₁ hD₁₀, comp_rest (seen_conf w) (hVD₁.trans hD₁₀)]
    have t3 : (∀ᵐ h ∂gffLaw D₀ 0, restrictField D₁ (h + regular D₀ (cutLog ε)) ∈ {k : Fld D₁ | MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) ∈ B}) ↔
        ∀ᵐ h ∂gffLaw D₀ 0, restrictField D₁ h ∈ {k : Fld D₁ | MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) k) ∈ B} :=
      t1.symm.trans ((P35.ae_congr_class hc).trans t2)
    refine Iff.trans (eventually_congr (ae_of_all _ fun h => ?_)) (t3.trans (eventually_congr (ae_of_all _ fun h => ?_)))
    · change back U w (restrictField (seen U w) h) ∈ B ↔ _
      rw [e1]; rfl
    · change MoT.S03F1.comp U (fun z => z - w) (restrictField (seen U w) (restrictField D₁ h)) ∈ B ↔ _
      rw [← e2]
  -- 3. the translated disk
  have hUDw' : U ≤ Dw := subset_closure.trans hUDw.2
  have hg := comp_zb hD.conf hD.2.image_eq (Lib.N25_2.gff_gffLaw hGD₀.2 locallyIntegrableOn_zero)
  have hl : (gffLaw D₀ 0).map (MoT.S03F1.comp Dw (fun z => z - w)) = gffLaw Dw 0 :=
    Lib.N25_2.map_eq_gffLaw_zero (P53.disk_greenian w hr).2 (gff_iff_zb.mp hg).2
  have hRB : MeasurableSet {h : Fld Dw | restrictField U h ∈ B} := Lib.N2_3R.measurable_restrictField hUDw' hB
  have s3 : (∀ᵐ h ∂gffLaw Dw 0, restrictField U h ∈ B) ↔ ∀ᵐ h ∂gffLaw D₀ 0, MoT.S03F1.comp U (fun z => z - w) h ∈ B := by
    have t := ae_map_iff (μ := gffLaw D₀ 0) (p := fun h => h ∈ {h : Fld Dw | restrictField U h ∈ B})
      (MoT.S03F1.measurable_comp hD.conf).aemeasurable hRB
    rw [hl] at t
    refine t.trans (eventually_congr (ae_of_all _ fun h => ?_))
    change restrictField U (MoT.S03F1.comp Dw (fun z => z - w) h) ∈ B ↔ _
    rw [P53.rest_comp hD.conf hUDw']
  have s4 := gff_null (P53.disk_greenian w hr) hUDw hne ρ hρ hB fun k => hs k _
  exact s1.trans (s2.trans (s3.symm.trans s4.symm))

end CriticalFK.P342
