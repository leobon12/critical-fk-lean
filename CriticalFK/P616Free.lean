import CriticalFK.P616Final
import CriticalFK.P616Weights
import CriticalFK.P612SphereRim

/-! P616: `Limited` gives `InsideFree` on the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection)

theorem conf_ring {W : Window} {r : ℝ} {U L : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (h : RingChart r U L p a) (hU : U ⊆ points W) {s : ℝ} (hs : r ≤ s) :
    Conf a (ringWin s) W := by
  have hm : ∀ z ∈ points (ringWin s), z ∈ ring r := fun z hz => ⟨hs.trans_lt (interior_subset hz).1, (interior_subset hz).2⟩
  exact ⟨h.hol.mono hm, h.inj.mono fun z hz => Or.inl (hm z hz), fun z hz => hU (h.image ▸ mem_image_of_mem a (hm z hz))⟩

/-- On the sphere the outside has no hole. -/
theorem hole_whole {y : CField × LoopCollection} {L : ST3.Loop} {p : ℂ} {O : Rim} {I : Core}
    (H : LoopHole deletedPlane pole y.1 y.2 L p O I) : Whole O := by
  have hp : pole ∉ L.trace := fun hp => by
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a, ha, -, hf, -, -⟩ := H.outer
  have h0 : O.1 = 0 := norm_eq_zero.1 (P613.inverse_edge_sphere H.simple hp H.around ha).1
  refine ⟨h0, fun n m hnm => ?_⟩
  have hn : ‖O.1‖ ≤ radius n := by rw [h0, norm_zero]; exact (radius_mem n).1
  rw [hf, rimFields, rimFields, if_pos hn, if_pos (hn.trans hnm)]
  exact S03S2.rest_chg 2 (conf_ring ha inter_subset_left hn) (ringWin_le hnm) _

/-- A weight and a bounded test: equality for all functions of the outside. -/
theorem one_weight {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) {w : Rim → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∫⁻ r, w r.rim * gauge r.core.1 ∂J < ⊤) {G : Core → ℝ≥0∞} (hG : Measurable G) (hG1 : ∀ I, G I ≤ 1)
    (H : ∀ Φ : Probe, ∫⁻ r, w r.rim * Φ.val r.rim * (gauge r.core.1 * G r.core) ∂J =
      ∫⁻ r, w r.rim * Φ.val r.rim * refresh (fun I => gauge I.1 * G I) r.core ∂J) {F : Rim → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F r.rim * (w r.rim * (gauge r.core.1 * G r.core)) ∂J = ∫⁻ r, F r.rim * (w r.rim * refresh (fun I => gauge I.1 * G I) r.core) ∂J := by
  have h0 : ∀ᵐ r ∂J, Whole r.rim := hJ.valid.mono fun r h => hole_whole (y := r.1.1) h
  have hr := hJ.meas.2.2.1
  have hc := hJ.meas.2.2.2
  have hGg : Measurable fun I : Core => gauge I.1 * G I := gauge_meas.mul hG
  obtain ⟨R, hR, hRe⟩ := refresh_meas hGg
  have mA : AEMeasurable (fun r : Rec deletedPlane => w r.rim * (gauge r.core.1 * G r.core)) J :=
    (hw.comp_aemeasurable hr).mul (hGg.comp_aemeasurable hc)
  have mB : AEMeasurable (fun r : Rec deletedPlane => w r.rim * refresh (fun I => gauge I.1 * G I) r.core) J := by
    refine ((hw.comp_aemeasurable hr).mul (hR.comp_aemeasurable hc)).congr (hJ.valid.mono fun r h => ?_)
    exact congrArg (w r.rim * ·) (hRe r.core (ENNReal.toReal_pos h.finite.1.1.ne' h.finite.1.2.1.ne))
  have go : ∀ {A : Rec deletedPlane → ℝ≥0∞}, AEMeasurable A J → ∀ {f : Rim → ℝ≥0∞}, Measurable f →
      ∫⁻ O, f O ∂(J.withDensity A).map Rec.rim = ∫⁻ r, f r.rim * A r ∂J := fun {A} hA {f} hf => by
    rw [lintegral_map' hf.aemeasurable (hr.mono_ac (withDensity_absolutelyContinuous _ _))]
    refine (lintegral_withDensity_eq_lintegral_mul₀ hA (hf.comp_aemeasurable hr)).trans ?_
    exact lintegral_congr fun r => mul_comm _ _
  let one : Probe := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => 1,
    continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hone : ∀ O, one.val O = 1 := fun O => by simp [Probe.val, one]
  have eqv : ∀ Φ : Probe, ∫⁻ O, Φ.val O ∂(J.withDensity fun r => w r.rim * (gauge r.core.1 * G r.core)).map Rec.rim =
      ∫⁻ O, Φ.val O ∂(J.withDensity fun r => w r.rim * refresh (fun I => gauge I.1 * G I) r.core).map Rec.rim := fun Φ => by
    rw [go mA (val_meas Φ), go mB (val_meas Φ)]
    refine Eq.trans (lintegral_congr fun r => ?_) ((H Φ).trans (lintegral_congr fun r => ?_)) <;> ring
  have fA : IsFiniteMeasure ((J.withDensity fun r => w r.rim * (gauge r.core.1 * G r.core)).map Rec.rim) := by
    refine ⟨?_⟩
    rw [← lintegral_one, go mA measurable_const]
    refine (lintegral_mono fun r => ?_).trans_lt hfin
    rw [one_mul]
    exact mul_le_mul_right ((mul_le_mul_right (hG1 _) _).trans (mul_one _).le) _
  have fB : IsFiniteMeasure ((J.withDensity fun r => w r.rim * refresh (fun I => gauge I.1 * G I) r.core).map Rec.rim) := by
    refine ⟨?_⟩
    have h := eqv one
    simp only [hone, lintegral_one] at h
    rw [← h]; exact measure_lt_top _ _
  have ac : ∀ {A : Rec deletedPlane → ℝ≥0∞}, ∀ᵐ O ∂(J.withDensity A).map Rec.rim, Whole O := fun {A} => by
    rw [ae_map_iff (hr.mono_ac (withDensity_absolutelyContinuous _ _)) measurableSet_whole]
    exact (withDensity_absolutelyContinuous J A).ae_le h0
  have key := probes_determine ac ac eqv
  rw [← go mA hF, ← go mB hF, key]

/-- **Continuous tests with weights are enough.** -/
theorem insideFree_of_limited {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (H : Limited J) : InsideFree J := by
  obtain ⟨w, hw, hs, hfin, H⟩ := H
  have hr := hJ.meas.2.2.1
  have hc := hJ.meas.2.2.2
  have hmass : ∀ᵐ r ∂J, mass 2 r.core.1 < ⊤ ∧ 0 < (perim 2 r.core.1).toReal := hJ.valid.mono fun r h =>
    ⟨h.finite.1.2.2, ENNReal.toReal_pos h.finite.1.1.ne' h.finite.1.2.1.ne⟩
  have mr : ∀ {G : Core → ℝ≥0∞}, Measurable G → AEMeasurable (fun r : Rec deletedPlane => refresh G r.core) J := fun {G} hG => by
    obtain ⟨R, hR, he⟩ := refresh_meas hG
    exact (hR.comp_aemeasurable hc).congr (hmass.mono fun r h => he _ h.2)
  -- one weight, all tests of the inside
  have step : ∀ (m : ℕ) (F : Rim → ℝ≥0∞) (G : Core → ℝ≥0∞), Measurable F → Measurable G →
      ∫⁻ r, F r.rim * w m r.rim * G r.core ∂J = ∫⁻ r, F r.rim * w m r.rim * refresh G r.core ∂J := fun m F G hF hG => by
    have hFw : AEMeasurable (fun r : Rec deletedPlane => F r.rim * w m r.rim) J := (hF.mul (hw m)).comp_aemeasurable hr
    have h1 : ∀ k, ∫⁻ r, F r.rim * w m r.rim * trim G k r.core ∂J = ∫⁻ r, F r.rim * w m r.rim * refresh (trim G k) r.core ∂J := fun k => by
      have hP := part_meas hG k
      have h := one_weight hJ (hw m) (hfin m) hP (part_le G k) (fun Φ => H m Φ _ hP (part_le G k)) hF
      have e1 : ∫⁻ r, F r.rim * w m r.rim * trim G k r.core ∂J =
          k * ∫⁻ r, F r.rim * (w m r.rim * (gauge r.core.1 * part G k r.core)) ∂J := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
        refine lintegral_congr_ae (hmass.mono fun r hm => ?_)
        simp only [trim_eq G k hm.1]; ring
      have e2 : ∫⁻ r, F r.rim * w m r.rim * refresh (trim G k) r.core ∂J =
          k * ∫⁻ r, F r.rim * (w m r.rim * refresh (fun I => gauge I.1 * part G k I) r.core) ∂J := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
        refine lintegral_congr_ae (hmass.mono fun r hm => ?_)
        simp only
        rw [refresh_congr hm.2 (fun I hI => trim_eq G k hI), refresh_smul (fun I => gauge I.1 * part G k I) (gauge_meas.mul hP) k]; ring
      rw [e1, e2, h]
    calc _ = ∫⁻ r, ⨆ k, F r.rim * w m r.rim * trim G k r.core ∂J :=
          lintegral_congr_ae (hmass.mono fun r hm => by simp only; rw [← ENNReal.mul_iSup, trim_sup G hm.1])
      _ = ⨆ k, ∫⁻ r, F r.rim * w m r.rim * trim G k r.core ∂J :=
          lintegral_iSup' (fun k => hFw.mul ((trim_meas hG k).comp_aemeasurable hc)) (ae_of_all _ fun r _ _ h => mul_le_mul_right (trim_mono G _ h) _)
      _ = ⨆ k, ∫⁻ r, F r.rim * w m r.rim * refresh (trim G k) r.core ∂J := iSup_congr h1
      _ = ∫⁻ r, ⨆ k, F r.rim * w m r.rim * refresh (trim G k) r.core ∂J :=
          (lintegral_iSup' (fun k => hFw.mul (mr (trim_meas hG k))) (ae_of_all _ fun r _ _ h => mul_le_mul_right (refresh_mono G _ h) _)).symm
      _ = _ := lintegral_congr_ae (hmass.mono fun r hm => by simp only; rw [← ENNReal.mul_iSup, ← refresh_sup hG hm.2])
  -- the first good weight
  let A : ℕ → Set Rim := fun m => {O | w m O ≠ 0 ∧ w m O ≠ ⊤}
  have hA : ∀ m, MeasurableSet (A m) := fun m => (hw m (measurableSet_singleton 0)).compl.inter (hw m (measurableSet_singleton ⊤)).compl
  let v : ℕ → Rim → ℝ≥0∞ := fun m => (disjointed A m).indicator fun O => (w m O)⁻¹
  have hv : ∀ m, Measurable (v m) := fun m => (hw m).inv.indicator (.disjointed hA m)
  have hsum : ∀ O, (∃ m, w m O ≠ 0 ∧ w m O ≠ ⊤) → ∑' m, v m O * w m O = 1 := fun O hO => by
    have hm : O ∈ ⋃ m, disjointed A m := by rw [iUnion_disjointed]; exact mem_iUnion.2 hO
    obtain ⟨m, hm⟩ := mem_iUnion.1 hm
    rw [tsum_eq_single m fun j hj => ?_]
    · have h := disjointed_subset A m hm
      simp only [v, indicator_of_mem hm]
      exact ENNReal.inv_mul_cancel h.1 h.2
    · have : O ∉ disjointed A j := fun h => (disjoint_left.1 (disjoint_disjointed A hj) h) hm
      simp only [v, indicator_of_notMem this, zero_mul]
  intro F G hF hG
  have cut : ∀ X : Rec deletedPlane → ℝ≥0∞, AEMeasurable X J → ∫⁻ r, F r.rim * X r ∂J = ∑' m, ∫⁻ r, F r.rim * v m r.rim * w m r.rim * X r ∂J :=
    fun X hX => by
      refine Eq.trans ?_ (lintegral_tsum (f := fun m r => F r.rim * v m r.rim * w m r.rim * X r)
        fun m => (((hF.mul (hv m)).mul (hw m)).comp_aemeasurable hr).mul hX)
      refine lintegral_congr_ae (hs.mono fun r h => ?_)
      simp only [mul_assoc (F r.rim)]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hsum _ h, one_mul]
  refine (cut (fun r => G r.core) (hG.comp_aemeasurable hc)).trans (Eq.trans ?_ (cut (fun r => refresh G r.core) (mr hG)).symm)
  exact tsum_congr fun m => step m (fun O => F O * v m O) G (hF.mul (hv m)) hG

end CriticalFK.P616
