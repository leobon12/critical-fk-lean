import CriticalFK.P615Joint
import CriticalFK.P615Transfer
import CriticalFK.P616Weights

/-! P615: from depth `n` to depth `n + 1`. -/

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

/-- The inside is a good core. -/
theorem inside_ae {C : CutReader n} (h : FreeAt C) {l : ℝ} (hl : 0 < l) {E : Set Core} (hE : Full E) :
    ∀ᵐ q ∂(coreLaw l).prod rootLaw, (C.at' q.1 (C.base q.1) q.2).2 ∈ E := by
  have mi : Measurable (Eᶜ.indicator (1 : Core → ℝ≥0∞)) := measurable_one.indicator hE.1.compl
  have h1 := h l hl (fun _ => 1) _ measurable_const mi
  have h0 : C.cutInt l (fun q => (1 : ℝ≥0∞) * refresh (Eᶜ.indicator 1) q.2) = C.cutInt l fun _ => 0 := by
    refine lintegral_congr_ae ((C.full.2 l hl).mono fun y hy => setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_)
    have hp := (CutReader.at_hole hy (C.mbas y hy) ht).per_pos
    show 1 * (_ * ∫⁻ I, Eᶜ.indicator 1 I ∂coreLaw (per (C.at' y (C.base y) t).2)) = 0
    rw [lintegral_indicator_one hE.1.compl, show coreLaw (per (C.at' y (C.base y) t).2) Eᶜ = 0 from hE.2 _ hp, mul_zero, mul_zero]
  have hz : C.cutInt l (fun _ => 0) = 0 := by simp [CutReader.cutInt]
  rw [h0, hz] at h1
  have m : Measurable fun q : Core × ℝ => (1 : ℝ≥0∞) * Eᶜ.indicator (1 : Core → ℝ≥0∞) (C.at' q.1 (C.base q.1) q.2).2 :=
    (mi.comp C.measurable_base_at.snd).const_mul 1
  have h2 : ∫⁻ q, (1 : ℝ≥0∞) * Eᶜ.indicator (1 : Core → ℝ≥0∞) (C.at' q.1 (C.base q.1) q.2).2 ∂(coreLaw l).prod rootLaw = 0 := by
    rw [lintegral_prod _ m.aemeasurable]; exact h1
  filter_upwards [(lintegral_eq_zero_iff m).1 h2] with q hq
  by_contra hn
  have : (1 : ℝ≥0∞) * Eᶜ.indicator (1 : Core → ℝ≥0∞) (C.at' q.1 (C.base q.1) q.2).2 = 0 := hq
  rw [indicator_of_mem (show (C.at' q.1 (C.base q.1) q.2).2 ∈ Eᶜ from hn)] at this
  simp at this

/-- The two cuts one after the other. -/
def twice (C₀ : CutReader 0) (h : Rim × Rim → Rim) (F : Rim → ℝ≥0∞) (G : Core → ℝ≥0∞) (q : Rim × Core) : ℝ≥0∞ :=
  ∫⁻ t, F (h (q.1, (C₀.at' q.2 (C₀.base q.2) t).1)) * G (C₀.at' q.2 (C₀.base q.2) t).2 ∂rootLaw

theorem deep_form (hN : NestStep n) {C : CutReader n} (hC : FreeAt C) (C₀ : CutReader 0) (C' : CutReader (n + 1)) {l : ℝ} (hl : 0 < l) :
    ∃ h : Rim × Rim → Rim, Measurable h ∧ ∀ (F : Rim → ℝ≥0∞) (G : Core → ℝ≥0∞), Measurable F → Measurable G →
      C'.cutInt l (fun q => F q.1 * G q.2) = C.cutInt l (twice C₀ h F G) := by
  obtain ⟨E, E', hE, hE', hN1, hN2⟩ := hN
  let μ := (coreLaw l).prod rootLaw
  let r : Core × ℝ → Rim × Core := fun q => C.at' q.1 (C.base q.1) q.2
  let good : Set (Core × ℝ) := {q | q.1 ∈ C.good ∧ q.1 ∈ C'.good ∧ q.1 ∈ E ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧ (r q).2 ∈ C₀.good ∧ (r q).2 ∈ E'}
  have hgood : ∀ᵐ q ∂μ, q ∈ good := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (C.full.2 l hl), Measure.quasiMeasurePreserving_fst.ae (C'.full.2 l hl),
      Measure.quasiMeasurePreserving_fst.ae (hE.2 l hl), Measure.quasiMeasurePreserving_snd.ae root_ae, inside_ae hC hl C₀.full, inside_ae hC hl hE']
      with q h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- the chart of the inside of the outer loop
  let a : Core × ℝ → ℂ → ℂ := fun q u => C.chart ((q.1, C.pos (q.1, C.base q.1, q.2)), u)
  have hol : ∀ q ∈ good, Hole n q.1 (C.loop q.1) (C.pos (q.1, C.base q.1, q.2)) (r q).1 (r q).2 :=
    fun q hq => CutReader.at_hole hq.1 (C.mbas _ hq.1) hq.2.2.2.1
  have hring : ∀ q ∈ good, RingChart 0 (inside (C.loop q.1)) (flat (C.loop q.1).trace) (C.pos (q.1, C.base q.1, q.2)) (a q) :=
    fun q hq => C.ring _ hq.1 _ (CutReader.pos_mem hq.1 (C.mbas _ hq.1) hq.2.2.2.1)
  have lift : ∀ q ∈ good, ∀ ζ ∈ flat (C₀.loop (r q).2).trace, a q ζ ∈ flat (C'.loop q.1).trace ∧
      (C'.cut (q.1, a q ζ)).2 = (C₀.cut ((r q).2, ζ)).2 ∧
      ∀ t ζ₁, AtLabel (C₀.loop (r q).2) ζ (C₀.cut ((r q).2, ζ)).2 t ζ₁ → AtLabel (C'.loop q.1) (a q ζ) (C'.cut (q.1, a q ζ)).2 t (a q ζ₁) := by
    intro q hq ζ hζ
    obtain ⟨M₁, U₁, h1, h2⟩ := hN1 q.1 hq.2.2.1 _ _ _ _ _ _ _ _ _ (hol q hq) (hring q hq) hq.2.2.2.2.2 (C₀.hole _ hq.2.2.2.2.1 ζ hζ)
    obtain ⟨h3, h4, h5⟩ := CutReader.read hq.2.1 h1
    rw [h5, ← h3]
    exact ⟨h3 ▸ h4, rfl, h2⟩
  let p : (Core × ℝ) × ℝ → ℂ := fun q => C₀.pos ((r q.1).2, C₀.base (r q.1).2, q.2)
  let f : (Core × ℝ) × ℝ → Rim × Rim := fun q => ((r q.1).1, (C₀.at' (r q.1).2 (C₀.base (r q.1).2) q.2).1)
  let g : (Core × ℝ) × ℝ → Rim × Core := fun q => C'.cut (q.1.1, a q.1 (p q))
  have mr : Measurable r := C.measurable_base_at
  have mp : Measurable p := C₀.mpos.comp ((mr.comp measurable_fst).snd.prodMk ((C₀.mbase.comp (mr.comp measurable_fst).snd).prodMk measurable_snd))
  have mf : Measurable f := (mr.comp measurable_fst).fst.prodMk
    (C₀.measurable_base_at.comp ((mr.comp measurable_fst).snd.prodMk measurable_snd)).fst
  have mg : Measurable g := C'.mcut.comp (measurable_fst.fst.prodMk (C.mchart.comp
    ((measurable_fst.fst.prodMk (C.mpos.comp (measurable_fst.fst.prodMk ((C.mbase.comp measurable_fst.fst).prodMk measurable_fst.snd)))).prodMk mp)))
  have hae : ∀ᵐ q ∂μ.prod rootLaw, q ∈ good ×ˢ Ico (0 : ℝ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood, Measure.quasiMeasurePreserving_snd.ae root_ae] with q h1 h2
    exact ⟨h1, h2⟩
  have hp : ∀ q ∈ good ×ˢ Ico (0 : ℝ) 1, p q ∈ flat (C₀.loop (r q.1).2).trace :=
    fun q hq => CutReader.pos_mem hq.1.2.2.2.2.1 (C₀.mbas _ hq.1.2.2.2.2.1) hq.2
  obtain ⟨h, mh, hh⟩ := factor (E := good ×ˢ Ico (0 : ℝ) 1) mf.aemeasurable mg.fst.aemeasurable hae (by
    intro q hq q' hq' heq
    obtain ⟨hO, hU⟩ : (r q.1).1 = (r q'.1).1 ∧ (C₀.at' (r q.1).2 (C₀.base (r q.1).2) q.2).1 = (C₀.at' (r q'.1).2 (C₀.base (r q'.1).2) q'.2).1 :=
      Prod.ext_iff.1 heq
    have H1 := hol q.1 hq.1
    have H2 := hol q'.1 hq'.1
    rw [← hO] at H2
    have K1 := CutReader.at_hole hq.1.2.2.2.2.1 (C₀.mbas _ hq.1.2.2.2.2.1) hq.2
    have K2 := CutReader.at_hole hq'.1.2.2.2.2.1 (C₀.mbas _ hq'.1.2.2.2.2.1) hq'.2
    rw [← hU] at K2
    exact hN2 _ hq.1.2.2.1 _ hq'.1.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 (hring _ hq.1) (hring _ hq'.1)
      hq.1.2.2.2.2.2 hq'.1.2.2.2.2.2 K1 K2 (C'.hole _ hq.1.2.1 _ (lift _ hq.1 _ (hp q hq)).1) (C'.hole _ hq'.1.2.1 _ (lift _ hq'.1 _ (hp q' hq')).1))
  refine ⟨h, mh, fun F G hF hG => ?_⟩
  have mFG : Measurable fun q : Rim × Core => F q.1 * G q.2 := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have key : ∀ᵐ q ∂μ, twice C₀ h F G (r q) = ∫⁻ t in Ico (0 : ℝ) 1, F (C'.at' q.1 (C'.base q.1) t).1 * G (C'.at' q.1 (C'.base q.1) t).2 := by
    filter_upwards [hgood, Measure.ae_ae_of_ae_prod hh] with q hq hqt
    have l0 := lift q hq _ (C₀.mbas _ hq.2.2.2.2.1)
    refine Eq.trans ?_ (CutReader.root_int hq.2.1 l0.1 (C'.mbas _ hq.2.1) mFG)
    refine lintegral_congr_ae ?_
    filter_upwards [hqt, root_ae] with t h1 h2
    have hq' : (q, t) ∈ good ×ˢ Ico (0 : ℝ) 1 := ⟨hq, h2⟩
    have hpos := CutReader.label_pos hq.2.1 l0.1 h2 (l0.2.2 t _ (CutReader.pos_label hq.2.2.2.2.1 (C₀.mbas _ hq.2.2.2.2.1) h2))
    have hg : g (q, t) = C'.at' q.1 (a q (C₀.base (r q).2)) t := by
      show C'.cut (q.1, a q (p (q, t))) = C'.cut (q.1, C'.pos (q.1, a q (C₀.base (r q).2), t)); rw [← hpos]
    have h3 : (g (q, t)).1 = h (f (q, t)) := h1
    have h4 : (g (q, t)).2 = (C₀.at' (r q).2 (C₀.base (r q).2) t).2 := (lift q hq _ (hp _ hq')).2.1
    show F (h (f (q, t))) * G (C₀.at' (r q).2 (C₀.base (r q).2) t).2 = F _ * G _
    rw [← h3, ← h4, hg]
  have e2 : C.cutInt l (twice C₀ h F G) = ∫⁻ y, (∫⁻ s, twice C₀ h F G (r (y, s)) ∂rootLaw) ∂coreLaw l := rfl
  rw [e2]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod key] with y hy
  rw [lintegral_congr_ae hy, lintegral_const, measure_univ, mul_one]

theorem measurable_twice (C₀ : CutReader 0) {h : Rim × Rim → Rim} (mh : Measurable h) {F : Rim → ℝ≥0∞} {G : Core → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) : Measurable (twice C₀ h F G) := by
  have m : Measurable fun q : (Rim × Core) × ℝ => C₀.at' q.1.2 (C₀.base q.1.2) q.2 := C₀.measurable_base_at.comp (measurable_fst.snd.prodMk measurable_snd)
  exact ((hF.comp (mh.comp (measurable_fst.fst.prodMk m.fst))).mul (hG.comp m.snd)).lintegral_prod_right'

theorem free_succ (hA : AreaSplit) (hN : NestStep n) {C : CutReader n} (hC : FreeAt C) {C₀ : CutReader 0} (h0 : FreeAt C₀) (C' : CutReader (n + 1)) :
    FreeAt C' := by
  intro l hl F G hF hG
  obtain ⟨h, mh, hh⟩ := deep_form hN hC C₀ C' hl
  obtain ⟨R, mR, hR⟩ := P616.refresh_meas hG
  have e : C'.cutInt l (fun q => F q.1 * refresh G q.2) = C'.cutInt l (fun q => F q.1 * R q.2) :=
    cutInt_congr hl fun y L z O I H => by show F O * refresh G I = F O * R I; rw [hR I H.per_pos]
  rw [e, hh F G hF hG, hh F R hF mR, joint hA hC hl (measurable_twice C₀ mh hF hG), joint hA hC hl (measurable_twice C₀ mh hF mR)]
  refine cutInt_congr hl fun y L z O I H => ?_
  have hp := H.per_pos
  have hr : (rimPer O).toReal = per I := by rw [H.rimPer]; rfl
  have hp0 : ENNReal.ofReal (per I ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have k : ∀ G' : Core → ℝ≥0∞, ∫⁻ I', twice C₀ h F G' (O, I') ∂coreLaw (per I) = C₀.cutInt (per I) fun q => F (h (O, q.1)) * G' q.2 := fun _ => rfl
  have mFh : Measurable fun U => F (h (O, U)) := hF.comp (mh.comp measurable_prodMk_left)
  have e1 : fresh (twice C₀ h F G) O = fresh (twice C₀ h F R) O := by
    refine (ENNReal.mul_right_inj hp0 ENNReal.ofReal_ne_top).1 ?_
    rw [fresh_eq (measurable_twice C₀ mh hF hG) hp hr, fresh_eq (measurable_twice C₀ mh hF mR) hp hr, k, k, h0 _ hp _ G mFh hG]
    exact cutInt_congr hp fun y L z U V H' => by show _ * refresh G V = _ * R V; rw [hR V H'.per_pos]
  show _ * _ * fresh _ O = _ * _ * fresh _ O
  rw [e1]

end CriticalFK.P615
