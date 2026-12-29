import CriticalFK.P787Base

/-! P787, the disk side: `centredDisk` by the absolute height, and its integral. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P787
open S49 P605
open P616 (dil)

theorem centredDisk_eq {b : Collar → ℝ} {K l : ℝ} {p : PolarSample} (hw : Continuous (deficit p.1))
    (he : edgeValue l p.2.1 = edge b l (collar p.2.1)) : centredDisk K l p = disk b K l (up b l p) := by
  obtain ⟨w, G, M⟩ := p
  have hd : away b l (up b l (w, G, M)) = lastTime w M := by
    simp only [away, up, add_sub_cancel_left]
  have he' : edgeValue l G = edge b l (collar G) := he
  unfold disk
  rw [hd]
  by_cases h : K < lastTime w M
  · rw [ite_eq_left h]
    refine Prod.ext (by show edgeValue l G + M = _; rw [he']; rfl) ?_
    show (if K < lastTime w M then chg 2 (coreWin K) (dil (lastTime w M)) (polarDisk l (w, G, M)) else 0) = _
    rw [ite_eq_left h, centred hw l M G h.le, he']
    show _ = chg 0 (coreWin K) (dil (max K (lastTime w M))) G + radF K (w, edge b l (collar G) + M)
    rw [max_eq_right h.le, radF_eq K hw]
    rfl
  · rw [ite_eq_right h]
    refine Prod.ext (by show edgeValue l G + M = _; rw [he']; rfl) ?_
    show (if K < lastTime w M then _ else (0 : Fld (coreWin K))) = _
    rw [ite_eq_right h]

theorem ae_centredDisk {b : Collar → ℝ} (hb : BoundaryFactor b) (K : ℝ) {l : ℝ} (hl : 0 < l) :
    centredDisk K l =ᵐ[polarLaw] fun p => disk b K l (up b l p) := by
  have h1 : ∀ᵐ p ∂polarLaw, Continuous (deficit p.1) := Measure.quasiMeasurePreserving_fst.ae ae_cont
  have h2 : ∀ᵐ p ∂polarLaw, ∀ l : ℝ, 0 < l → edgeValue l p.2.1 = edge b l (collar p.2.1) :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hb.2)
  filter_upwards [h1, h2] with p h1 h2
  exact centredDisk_eq h1 (h2 l hl)

/-- Heights above the circle against absolute heights. -/
theorem int_up {b : Collar → ℝ} (hb : Measurable b) (l : ℝ) {H : Smp → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H (up b l p) ∂polarLaw =
      ∫⁻ w, ∫⁻ G, ∫⁻ h, (Ioi (edge b l (collar G))).indicator (fun h => H (w, G, h)) h ∂volume ∂halfLat ∂radLaw := by
  have h1 : Measurable fun p => H (up b l p) := hH.comp (measurable_up hb l)
  show ∫⁻ p, H (up b l p) ∂(radLaw.prod (halfLat.prod (volume.restrict (Ioi 0)))) = _
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h2 : Measurable fun q : PField × ℝ => H (up b l (w, q)) := h1.comp measurable_prodMk_left
  rw [lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun G => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (lintegral_add_left_eq_self
    (fun h => (Ioi (edge b l (collar G))).indicator (fun h => H (w, G, h)) h) (edge b l (collar G)))
  refine lintegral_congr fun M => ?_
  by_cases hM : 0 < M
  · rw [indicator_of_mem (mem_Ioi.2 hM), indicator_of_mem (mem_Ioi.2 (lt_add_of_pos_right _ hM))]; rfl
  · rw [indicator_of_notMem (by simpa using hM), indicator_of_notMem (by simpa using hM)]

theorem int_disk {b : Collar → ℝ} (hb : Measurable b) {K : ℝ} (l m : ℝ) {F : ℝ × Fld (coreWin K) → ℝ≥0∞} (hF : Measurable F) (hs : ∀ x, m < |x.1| → F x = 0) :
    ∫⁻ p, F (disk b K l (up b l p)) ∂polarLaw = ∫⁻ x, full b K l F x ∂base m := by
  have hm := measurable_full hb l hF
  have hd : Measurable fun x => F (disk b K l x) := hF.comp (measurable_disk hb K l)
  rw [int_up hb l hd, base, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h2 : Measurable fun q : PField × ℝ => full b K l F (w, q) := hm.comp measurable_prodMk_left
  rw [lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun G => ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun h => ?_
  have e : (Ioi (edge b l (collar G))).indicator (fun h => F (disk b K l (w, G, h))) h = full b K l F (w, G, h) := rfl
  by_cases hh : h ∈ Icc (-m) m
  · rw [indicator_of_mem hh]; exact e
  · rw [indicator_of_notMem hh]
    refine e.trans ?_
    have h0 : (disk b K l (w, G, h)).1 = h := by unfold disk; split_ifs <;> rfl
    have h1 : F (disk b K l (w, G, h)) = 0 :=
      hs _ (by rw [h0]; exact not_le.1 fun hle => hh (abs_le.1 hle))
    unfold full; rw [h1, ite_self]

end CriticalFK.P787
