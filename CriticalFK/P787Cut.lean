import CriticalFK.P787Base

/-! P787, the cut side: `cutIntegral` and `badMass` on the space of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P787
open S49 P605
open P616 (dil)

/-- Order of integration: (paths, height) outside against field outside. -/
theorem int_swap (m : ℝ) {H : Smp → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a, ∫⁻ G, H (a.1, G, a.2) ∂halfLat ∂radHeight m = ∫⁻ x, H x ∂base m := by
  have h1 : Measurable fun p : (Rad × ℝ) × PField => H (p.1.1, p.2, p.1.2) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  rw [radHeight, lintegral_prod _ h1.lintegral_prod_right'.aemeasurable, base, lintegral_prod _ hH.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h2 : Measurable fun q : PField × ℝ => H (w, q) := hH.comp measurable_prodMk_left
  rw [lintegral_prod_symm _ h2.aemeasurable]

theorem badMass_eq {b : Collar → ℝ} (hb : Measurable b) (m l R : ℝ) :
    badMass m l R b = ∫⁻ x, bad b l R x ∂base m := by
  rw [← int_swap m (measurable_bad hb l R)]
  refine lintegral_congr fun a => ?_
  have h : Measurable fun c : Collar => if good b l R a c then (0 : ℝ≥0∞) else 1 :=
    Measurable.ite (measurable_prodMk_left (measurableSet_good b hb l R)) measurable_const measurable_const
  exact lintegral_map h measurable_collar

/-- On the kept samples the cut test reads the disk. -/
theorem cutTest_eq {b : Collar → ℝ} {K l R : ℝ} (hKR : K < R) (F : ℝ × Fld (coreWin K) → ℝ≥0∞) {a : Rad × ℝ}
    (ha : Continuous (deficit a.1)) (G : PField) :
    cutTest K l R b F a (collar G, P605.inner K R G) = kept b K l R F (a.1, G, a.2) := by
  unfold cutTest kept
  by_cases h : good b l R a (collar G)
  · have hT : R < away b l (a.1, G, a.2) := h.2
    rw [ite_eq_left h, ite_eq_left h]
    congr 1
    unfold disk
    rw [ite_eq_left (hKR.trans hT)]
    show paint K a.1 a.2 (zoom K (away b l (a.1, G, a.2) - R) (P605.inner K R G)) = _
    rw [zoom_inner hKR.le hT.le]
    unfold paint seen
    rw [max_eq_right (hKR.trans hT).le, radF_eq K ha]
  · rw [ite_eq_right h, ite_eq_right h]

theorem measurable_inner {K R : ℝ} (hKR : K ≤ R) : Measurable (P605.inner K R) :=
  measurable_chg 0 (P616.conf_core hKR)

theorem measurable_zoom (K : ℝ) {s : ℝ} (hs : 0 ≤ s) : Measurable (zoom K s) :=
  measurable_chg 0 (conf_zoom K hs)

/-- For fixed paths and height the cut test is measurable: on the event the zoom goes inwards. -/
theorem measurable_cutTest {b : Collar → ℝ} (hb : Measurable b) {K : ℝ} (l R : ℝ) {F : ℝ × Fld (coreWin K) → ℝ≥0∞}
    (hF : Measurable F) (a : Rad × ℝ) : Measurable (cutTest K l R b F a) := by
  let s : Collar → ℝ := fun c => max 0 (lastTime a.1 (a.2 - edge b l c) - R)
  have hs : Measurable s := measurable_const.max
    ((measurable_lastTime.comp (measurable_const.prodMk (measurable_const.sub (measurable_const.sub hb)))).sub_const R)
  have h1 : Measurable fun q : Fld (coreWin K) × ℝ => chg 0 (coreWin K) (dil (max 0 q.2)) q.1 :=
    S05M6.measurable_chg_family 0 (fun t => conf_zoom K (le_max_left 0 t))
      fun z _ => (measurable_dil z).comp (measurable_const.max measurable_id)
  have h2 : Measurable fun q : Collar × Fld (coreWin K) =>
      if good b l R a q.1 then F (paint K a.1 a.2 (chg 0 (coreWin K) (dil (max 0 (s q.1))) q.2)) else 0 := by
    refine Measurable.ite ((measurable_prodMk_left.comp measurable_fst) (measurableSet_good b hb l R)) ?_ measurable_const
    exact hF.comp (measurable_const.prodMk (measurable_addF.comp
      ((h1.comp (measurable_snd.prodMk (hs.comp measurable_fst))).prodMk measurable_const)))
  convert h2 using 1
  funext q
  unfold cutTest
  by_cases h : good b l R a q.1
  · have h0 : 0 ≤ lastTime a.1 (a.2 - edge b l q.1) - R := (sub_pos.2 h.2).le
    rw [ite_eq_left h, ite_eq_left h]
    simp only [s, max_eq_right h0]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem cutIntegral_eq {b : Collar → ℝ} (hb : Measurable b) {K R : ℝ} (hKR : K < R) (m l : ℝ)
    {F : ℝ × Fld (coreWin K) → ℝ≥0∞} (hF : Measurable F) :
    cutIntegral K m l R b F (joint K R) = 2 * ∫⁻ x, kept b K l R F x ∂base m := by
  rw [← int_swap m (measurable_kept hb l R hF)]
  unfold cutIntegral
  congr 1
  have ha : ∀ᵐ a ∂radHeight m, Continuous (deficit a.1) := Measure.quasiMeasurePreserving_fst.ae ae_cont
  refine lintegral_congr_ae (ha.mono fun a ha => ?_)
  show ∫⁻ q, cutTest K l R b F a q ∂joint K R = _
  unfold P605.joint
  rw [lintegral_map (measurable_cutTest hb l R hF a) (measurable_collar.prodMk (measurable_inner hKR.le))]
  exact lintegral_congr fun G => cutTest_eq hKR F ha G

end CriticalFK.P787
