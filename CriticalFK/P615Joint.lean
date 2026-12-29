import CriticalFK.P615FreeAll

/-! P615: the free inside for tests which read the outside and the inside together. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {n : ℕ}

/-- `(nmean gauge)⁻¹` at the length of the loop, read from outside. -/
def wgt (O : Rim) : ℝ≥0∞ := (nmean (fun I => gauge I.1) (rimPer O).toReal)⁻¹
theorem measurable_wgt : Measurable wgt := ((measurable_nmean measurable_gauge).comp measurable_rimPer.ennreal_toReal).inv

/-- Mean over a fresh inside, `∫ Ψ(O,·) d(coreLaw p) / p²`, `p` the length of the loop. -/
def fresh (Ψ : Rim × Core → ℝ≥0∞) (O : Rim) : ℝ≥0∞ := ∫⁻ I, Ψ (O, shiftCore (Real.log (rimPer O).toReal) I) ∂coreLaw 1

theorem measurable_fresh_arg : Measurable fun q : Rim × Core => (q.1, shiftCore (Real.log (rimPer q.1).toReal) q.2) :=
  measurable_fst.prodMk ((measurable_shiftCore_pair).comp
    (((Real.measurable_log.comp measurable_rimPer.ennreal_toReal).comp measurable_fst).prodMk measurable_snd))

theorem fresh_eq {Ψ : Rim × Core → ℝ≥0∞} (hΨ : Measurable Ψ) {O : Rim} {p : ℝ} (hp : 0 < p) (h : (rimPer O).toReal = p) :
    ENNReal.ofReal (p ^ 2) * fresh Ψ O = ∫⁻ I, Ψ (O, I) ∂coreLaw p := by
  have e := coreLaw_scale one_pos hp
  rw [mul_one] at e
  have m : Measurable fun I => Ψ (O, I) := hΨ.comp measurable_prodMk_left
  rw [e, lintegral_smul_measure, smul_eq_mul, lintegral_map m (measurable_shiftCore _), fresh, h]

/-- The refreshed test. -/
def renew (Ψ : Rim × Core → ℝ≥0∞) (q : Rim × Core) : ℝ≥0∞ := gauge q.2.1 * wgt q.1 * fresh Ψ q.1

theorem refresh_renew {G : Core → ℝ≥0∞} (hG : Measurable G) (F : Rim → ℝ≥0∞) {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) :
    F O * refresh G I = renew (fun q => F q.1 * G q.2) (O, I) := by
  have hp := H.per_pos
  have h0 : ENNReal.ofReal (per I ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hr : (rimPer O).toReal = per I := by rw [H.rimPer]; rfl
  have e1 : fresh (fun q => F q.1 * G q.2) O = F O * nmean G (per I) := by
    have mG : Measurable fun I' => G (shiftCore (Real.log (per I)) I') := hG.comp (measurable_shiftCore _)
    have h := nmean_shift hG hp 1
    rw [mul_one, nmean, ite_eq_left one_pos, one_pow, ENNReal.ofReal_one, div_one] at h
    show ∫⁻ I', F O * G (shiftCore (Real.log (rimPer O).toReal) I') ∂coreLaw 1 = _
    rw [hr, lintegral_const_mul _ mG, h]
  show _ = gauge I.1 * wgt O * fresh _ O
  rw [e1, refresh_eq G hp, wgt, hr]
  ring

variable (C : CutReader n)

/-- The law of (outside, inside). -/
def pairLaw (l : ℝ) : Measure (Rim × Core) := ((coreLaw l).prod (volume.restrict (Ico (0 : ℝ) 1))).map fun q => C.at' q.1 (C.base q.1) q.2

variable {C}

theorem pairLaw_int (l : ℝ) {Φ : Rim × Core → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ q, Φ q ∂pairLaw C l = C.cutInt l Φ := by
  have m : Measurable fun q : Core × ℝ => Φ (C.at' q.1 (C.base q.1) q.2) := hΦ.comp C.measurable_base_at
  rw [pairLaw, lintegral_map hΦ C.measurable_base_at, lintegral_prod _ m.aemeasurable]; rfl

instance (l : ℝ) : SFinite (pairLaw C l) := by unfold pairLaw; infer_instance

/-- The law with a fresh inside. -/
def freshLaw (C : CutReader n) (l : ℝ) : Measure (Rim × Core) :=
  (((pairLaw C l).prod (coreLaw 1)).withDensity fun q => gauge q.1.2.1 * wgt q.1.1).map
    fun q => (q.1.1, shiftCore (Real.log (rimPer q.1.1).toReal) q.2)

theorem freshLaw_int (l : ℝ) {Ψ : Rim × Core → ℝ≥0∞} (hΨ : Measurable Ψ) : ∫⁻ q, Ψ q ∂freshLaw C l = ∫⁻ q, renew Ψ q ∂pairLaw C l := by
  have m1 : Measurable fun q : (Rim × Core) × Core => (q.1.1, shiftCore (Real.log (rimPer q.1.1).toReal) q.2) :=
    measurable_fresh_arg.comp (measurable_fst.fst.prodMk measurable_snd)
  have m2 : Measurable fun q : (Rim × Core) × Core => gauge q.1.2.1 * wgt q.1.1 :=
    (measurable_gauge.comp measurable_fst.snd).mul (measurable_wgt.comp measurable_fst.fst)
  have m3 : Measurable fun q : (Rim × Core) × Core => Ψ (q.1.1, shiftCore (Real.log (rimPer q.1.1).toReal) q.2) := hΨ.comp m1
  rw [freshLaw, lintegral_map hΨ m1, lintegral_withDensity_eq_lintegral_mul _ m2 m3, lintegral_prod _ (m2.mul m3).aemeasurable]
  refine lintegral_congr fun q => ?_
  show ∫⁻ I, gauge q.2.1 * wgt q.1 * Ψ (q.1, shiftCore (Real.log (rimPer q.1).toReal) I) ∂coreLaw 1 = _
  have m4 : Measurable fun I => Ψ (q.1, shiftCore (Real.log (rimPer q.1).toReal) I) := hΨ.comp (measurable_fresh_arg.comp measurable_prodMk_left)
  rw [lintegral_const_mul _ m4]
  rfl

theorem measurable_renew {Ψ : Rim × Core → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (renew Ψ) :=
  ((measurable_gauge.comp measurable_snd).mul (measurable_wgt.comp measurable_fst)).mul
    ((hΨ.comp measurable_fresh_arg).lintegral_prod_right'.comp measurable_fst)

theorem cutInt_congr {l : ℝ} (hl : 0 < l) {Φ Φ' : Rim × Core → ℝ≥0∞} (h : ∀ y L z O I, Hole n y L z O I → Φ (O, I) = Φ' (O, I)) :
    C.cutInt l Φ = C.cutInt l Φ' :=
  lintegral_congr_ae ((C.full.2 l hl).mono fun y hy => setLIntegral_congr_fun measurableSet_Ico fun _ ht =>
    h _ _ _ _ _ (CutReader.at_hole hy (C.mbas y hy) ht))

/-- Countably many rectangles of finite mass. -/
def box : ℕ → Set (Rim × Core)
  | 0 => {O | rimArea O = ⊤} ×ˢ univ
  | 1 => univ ×ˢ {I | S49.mass 2 I.1 = 0}
  | 2 => univ ×ˢ {I | S49.mass 2 I.1 = ⊤}
  | k + 3 => {O | rimArea O ≤ (k : ℝ≥0∞)} ×ˢ {I | inWin k I}

theorem box_cover : ⋃ i, box i = univ := by
  refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
  by_cases h1 : rimArea q.1 = ⊤
  · exact ⟨0, h1, trivial⟩
  by_cases h2 : S49.mass 2 q.2.1 = 0
  · exact ⟨1, trivial, h2⟩
  by_cases h3 : S49.mass 2 q.2.1 = ⊤
  · exact ⟨2, trivial, h3⟩
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h1
  obtain ⟨m', hm'⟩ := ENNReal.exists_nat_gt h3
  obtain ⟨m'', hm''⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos h2 h3)
  refine ⟨max m (max m' m'') + 3, hm.le.trans (by exact_mod_cast le_max_left _ _), ?_, ?_⟩
  · have : (m'' : ℝ) ≤ (max m (max m' m'') : ℕ) := by exact_mod_cast (le_max_right m' m'').trans (le_max_right _ _)
    refine (ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hm''.le)).trans ?_
    rw [ENNReal.ofReal_toReal h3]
  · exact hm'.le.trans (by exact_mod_cast ((le_max_left m' m'').trans (le_max_right _ _)).trans (Nat.le_succ _))

theorem measurableSet_inWin (k : ℕ) : MeasurableSet {I | inWin k I} :=
  (measurableSet_le measurable_const measurable_massI).inter (measurableSet_le measurable_massI measurable_const)

theorem rect_mem {s : Set Rim} {t : Set Core} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s ×ˢ t ∈ image2 (· ×ˢ ·) {s : Set Rim | MeasurableSet s} {t : Set Core | MeasurableSet t} := ⟨s, hs, t, ht, rfl⟩

theorem box_rect (i : ℕ) : box i ∈ image2 (· ×ˢ ·) {s : Set Rim | MeasurableSet s} {t : Set Core | MeasurableSet t} := by
  match i with
  | 0 => exact rect_mem (measurableSet_eq_fun measurable_rimArea measurable_const) MeasurableSet.univ
  | 1 => exact rect_mem MeasurableSet.univ (measurableSet_eq_fun measurable_massI measurable_const)
  | 2 => exact rect_mem MeasurableSet.univ (measurableSet_eq_fun measurable_massI measurable_const)
  | k + 3 => exact rect_mem (measurableSet_le measurable_rimArea measurable_const) (measurableSet_inWin k)

theorem box_finite (hA : AreaSplit) {l : ℝ} (hl : 0 < l) (i : ℕ) : pairLaw C l (box i) ≠ ⊤ := by
  obtain ⟨E, hE, hs⟩ := hA n
  have mB : MeasurableSet (box i) := by
    obtain ⟨s, hs, t, ht, e⟩ := box_rect i
    have hs' : MeasurableSet s := hs
    have ht' : MeasurableSet t := ht
    rw [← e]; exact hs'.prod ht'
  have e0 : pairLaw C l (box i) = C.cutInt l ((box i).indicator 1) := by
    rw [← pairLaw_int l (measurable_one.indicator mB), lintegral_indicator_one mB]
  rw [e0]
  let S : Set Core := {y | ENNReal.ofReal (1 / (i + 1 : ℝ)) ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal (2 * i + 1)}
  have mS : MeasurableSet S := (measurableSet_le measurable_const measurable_massI).inter (measurableSet_le measurable_massI measurable_const)
  have key : ∀ y ∈ C.good, y ∈ E → ∀ t ∈ Ico (0 : ℝ) 1, (box i).indicator (1 : Rim × Core → ℝ≥0∞) (C.at' y (C.base y) t) ≤ S.indicator 1 y := by
    intro y hy hyE t ht
    have H := CutReader.at_hole hy (C.mbas y hy) ht
    obtain ⟨a1, a2, a3, a4⟩ := hs y hyE _ _ _ _ H
    by_cases hb : C.at' y (C.base y) t ∈ box i
    · rw [indicator_of_mem hb]
      match hi : i, hb with
      | 0, hb => exact absurd hb.1 a1.ne
      | 1, hb => exact absurd hb.2 a2.ne'
      | 2, hb => exact absurd hb.2 H.2.2.finite.1.2.2.ne
      | k + 3, hb =>
        have hi' : (i : ℝ) = k + 3 := by rw [hi]; push_cast; ring
        have hyS : y ∈ S := by
          refine ⟨?_, a4.trans ((add_le_add hb.1 hb.2.2).trans ?_)⟩
          · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hb.2.1.trans a3)
            rw [hi']
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hi']; push_cast; linarith
        rw [indicator_of_mem hyS]; exact le_rfl
    · rw [indicator_of_notMem hb]; exact zero_le
  have hle : C.cutInt l ((box i).indicator 1) ≤ coreLaw l S := by
    calc _ ≤ ∫⁻ y, S.indicator (1 : Core → ℝ≥0∞) y ∂coreLaw l := by
          refine lintegral_mono_ae ?_
          filter_upwards [C.full.2 l hl, hE.2 l hl] with y hy hyE
          calc _ ≤ ∫⁻ _ in Ico (0 : ℝ) 1, S.indicator (1 : Core → ℝ≥0∞) y := setLIntegral_mono' measurableSet_Ico fun t ht => key y hy hyE t ht
            _ = _ := by rw [lintegral_const, CutReader.unit_mass, mul_one]
      _ = _ := lintegral_indicator_one mS
  refine (hle.trans_lt ((window_mass hl (by positivity) ?_).trans_lt ENNReal.ofReal_lt_top)).ne
  have h1 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ((div_le_one (by positivity)).2 (by linarith)).trans (by linarith)

/-- **The inside is free, jointly with the outside.** -/
theorem joint (hA : AreaSplit) (h : FreeAt C) {l : ℝ} (hl : 0 < l) {Ψ : Rim × Core → ℝ≥0∞} (hΨ : Measurable Ψ) :
    C.cutInt l Ψ = C.cutInt l (renew Ψ) := by
  have e : pairLaw C l = freshLaw C l := by
    refine Measure.ext_of_generateFrom_of_iUnion _ box generateFrom_prod.symm isPiSystem_prod box_cover box_rect (box_finite hA hl) ?_
    rintro _ ⟨s, ms, t, mt, rfl⟩
    have ms' : MeasurableSet s := ms
    have mt' : MeasurableSet t := mt
    have mi : Measurable fun q : Rim × Core => s.indicator (1 : Rim → ℝ≥0∞) q.1 * t.indicator (1 : Core → ℝ≥0∞) q.2 :=
      ((measurable_one.indicator ms').comp measurable_fst).mul ((measurable_one.indicator mt').comp measurable_snd)
    have ei : (s ×ˢ t).indicator (1 : Rim × Core → ℝ≥0∞) = fun q : Rim × Core => s.indicator (1 : Rim → ℝ≥0∞) q.1 * t.indicator (1 : Core → ℝ≥0∞) q.2 := by
      funext q
      by_cases h1 : q.1 ∈ s <;> by_cases h2 : q.2 ∈ t <;> simp [indicator, h1, h2]
    rw [← lintegral_indicator_one (ms'.prod mt'), ← lintegral_indicator_one (ms'.prod mt'), ei, pairLaw_int l mi, freshLaw_int l mi,
      pairLaw_int l (measurable_renew mi), h l hl _ _ (measurable_one.indicator ms') (measurable_one.indicator mt')]
    exact cutInt_congr hl fun y L z O I H => refresh_renew (measurable_one.indicator mt') _ H
  rw [← pairLaw_int l hΨ, ← pairLaw_int l (measurable_renew hΨ), ← freshLaw_int l hΨ, ← e]

end CriticalFK.P615
