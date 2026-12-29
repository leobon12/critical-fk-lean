import CriticalFK.P615FreeAll
import CriticalFK.P616Weights
import CriticalFK.P615MapGood

/-! P615: the law of the cut of depth `n` from a reader. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

variable {n : ℕ}

def record (C : CutReader n) (q : Core × ℝ) : Rec pWin := ((q.1, C.loop q.1), C.pos (q.1, C.base q.1, q.2), C.at' q.1 (C.base q.1) q.2)
def cutLaw (C : CutReader n) (l : ℝ) : Measure (Rec pWin) := ((coreLaw l).prod (volume.restrict (Ico (0 : ℝ) 1))).map (record C)

theorem measurable_record (C : CutReader n) : Measurable (record C) :=
  (measurable_fst.prodMk (C.mloop.comp measurable_fst)).prodMk
    ((C.mpos.comp (measurable_fst.prodMk ((C.mbase.comp measurable_fst).prodMk measurable_snd))).prodMk C.measurable_base_at)

theorem cutLaw_int (C : CutReader n) (l : ℝ) {Φ : Rec pWin → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ r, Φ r ∂cutLaw C l = ∫⁻ y, (∫⁻ t in Ico (0 : ℝ) 1, Φ (record C (y, t))) ∂coreLaw l := by
  have m : Measurable fun q => Φ (record C q) := hΦ.comp (measurable_record C)
  rw [cutLaw, lintegral_map hΦ (measurable_record C), lintegral_prod _ m.aemeasurable]

/-- What holds for the records of all good cores holds almost surely. -/
theorem cut_ae (C : CutReader n) {l : ℝ} (hl : 0 < l) {P : Rec pWin → Prop} (h : ∀ y ∈ C.good, ∀ t ∈ Ico (0 : ℝ) 1, P (record C (y, t))) :
    ∀ᵐ r ∂cutLaw C l, P r := by
  have mS : MeasurableSet (C.good ×ˢ Ico (0 : ℝ) 1) := C.full.1.prod measurableSet_Ico
  refine ae_map_good (measurable_record C) mS ?_ fun q hq => h q.1 hq.1 q.2 hq.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (C.full.2 l hl), Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)]
    with q h1 h2
  exact ⟨h1, h2⟩

theorem cutLaw_free {C : CutReader n} (h : FreeAt C) {l : ℝ} (hl : 0 < l) : InsideFree (cutLaw C l) := by
  intro F G hF hG
  obtain ⟨R, mR, hR⟩ := P616.refresh_meas hG
  have e1 : ∫⁻ r : Rec pWin, F r.rim * refresh G r.core ∂cutLaw C l = ∫⁻ r : Rec pWin, F r.rim * R r.core ∂cutLaw C l := by
    refine lintegral_congr_ae (cut_ae C hl fun y hy t ht => ?_)
    show F _ * refresh G (C.at' y (C.base y) t).2 = F _ * R (C.at' y (C.base y) t).2
    rw [hR _ (CutReader.at_hole hy (C.mbas y hy) ht).per_pos]
  have m1 : Measurable fun r : Rec pWin => F r.rim * G r.core := (hF.comp measurable_snd.snd.fst).mul (hG.comp measurable_snd.snd.snd)
  have m2 : Measurable fun r : Rec pWin => F r.rim * R r.core := (hF.comp measurable_snd.snd.fst).mul (mR.comp measurable_snd.snd.snd)
  rw [e1, cutLaw_int C l m1, cutLaw_int C l m2]
  refine (h l hl F G hF hG).trans (lintegral_congr_ae ((C.full.2 l hl).mono fun y hy => setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_))
  show F _ * refresh G (C.at' y (C.base y) t).2 = F _ * R (C.at' y (C.base y) t).2
  rw [hR _ (CutReader.at_hole hy (C.mbas y hy) ht).per_pos]
  rfl

theorem cutLaw_cut (hc : E2_count) (C : CutReader n) {l : ℝ} (hl : 0 < l) : DiskCut l (aroundAt n) (cutLaw C l) := by
  have mr := measurable_record C
  refine ⟨hc.2.1 n, ?_, ⟨measurable_fst.aemeasurable, measurable_snd.fst.aemeasurable, measurable_snd.snd.fst.aemeasurable,
    measurable_snd.snd.snd.aemeasurable⟩, ?_, fun G hG => ?_⟩
  · have mk1 : Measurable fun y : Core => (y, C.loop y) := measurable_id.prodMk C.mloop
    have e1 : (cutLaw C l).map Prod.fst = (coreLaw l).map fun y => (y, C.loop y) := by
      rw [cutLaw, Measure.map_map measurable_fst mr]
      have : (Prod.fst ∘ record C) = (fun y => (y, C.loop y)) ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map mk1 measurable_fst, Measure.map_fst_prod]
      simp
    rw [e1, ← Measure.bind_dirac_eq_map _ mk1]
    refine Measure.bind_congr_right ?_
    filter_upwards [C.full.2 l hl] with y hy
    rw [C.count y hy, Measure.map_dirac' measurable_prodMk_left]
  · exact cut_ae C hl fun y hy t ht => (CutReader.at_hole hy (C.mbas y hy) ht).2.2
  · let G' : Rec pWin → ℝ≥0∞ := fun r => ∫⁻ t in Ico (0 : ℝ) 1, G (r.1, C.pos (r.1.1, C.base r.1.1, t))
    have mG' : Measurable G' := by
      have m : Measurable fun q : Rec pWin × ℝ => G (q.1.1, C.pos (q.1.1.1, C.base q.1.1.1, q.2)) :=
        hG.comp (measurable_fst.fst.prodMk (C.mpos.comp (measurable_fst.fst.fst.prodMk ((C.mbase.comp measurable_fst.fst.fst).prodMk measurable_snd))))
      exact m.lintegral_prod_right'
    have e : ∫⁻ r : Rec pWin, (∫⁻ t in Ico (0 : ℝ) 1, G (r.1, r.chart (label 2 r.core.1 t))) ∂cutLaw C l = ∫⁻ r, G' r ∂cutLaw C l := by
      refine lintegral_congr_ae (cut_ae C hl fun y hy s hs => ?_)
      have H0 := C.hole y hy _ (C.mbas y hy)
      have H1 := CutReader.at_hole hy (C.mbas y hy) hs
      let r₀ : Rec pWin := ((y, C.loop y), C.base y, C.cut (y, C.base y))
      have r := P612.root_integral_eq (Or.inl rfl) (ρ := pt 1) (r := record C (y, s)) (r' := r₀) H1.2.2 H0.2.2 rfl hG
      refine r.trans (setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_)
      have h := CutReader.label_pos hy (C.mbas y hy) ht (z₁ := r₀.chart (label 2 r₀.core.1 t))
        ⟨r₀.chart, Classical.epsilon_spec (H0.2.2.inner.imp fun _ h => h.1), rfl⟩
      show G (r₀.1, r₀.chart (label 2 r₀.core.1 t)) = G ((y, C.loop y), C.pos (y, C.base y, t))
      rw [h]
    have m3 : Measurable fun r : Rec pWin => G (r.1, r.2.1) := hG.comp (measurable_fst.prodMk measurable_snd.fst)
    rw [e, cutLaw_int C l m3, cutLaw_int C l mG']
    refine lintegral_congr fun y => ?_
    show ∫⁻ t in Ico (0 : ℝ) 1, G ((y, C.loop y), C.pos (y, C.base y, t)) =
      ∫⁻ _ in Ico (0 : ℝ) 1, (∫⁻ t in Ico (0 : ℝ) 1, G ((y, C.loop y), C.pos (y, C.base y, t)))
    rw [lintegral_const, CutReader.unit_mass, mul_one]

end CriticalFK.P615
