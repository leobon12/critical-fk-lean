import CriticalFK.P615Free
import CriticalFK.P615Bound

/-! P615: if the two sides agree for all bounded tests, the inside is free given the outside; the law of the cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {n : ℕ}

/-- **The inside is free**, as an identity of integrals of the reader. -/
def FreeAt (C : CutReader n) : Prop := ∀ l : ℝ, 0 < l → ∀ (F : Rim → ℝ≥0∞) (G : Core → ℝ≥0∞), Measurable F → Measurable G →
  C.cutInt l (fun q => F q.1 * G q.2) = C.cutInt l (fun q => F q.1 * refresh G q.2)

theorem measurable_gauge : Measurable fun I : Core => gauge I.1 := (measurable_massI.const_add 1).inv

theorem nmean_gauge {m : ℝ} (hm : 0 < m) : nmean (fun I => gauge I.1) m * ENNReal.ofReal (m ^ 2) = gaugeMass m := by
  haveI := (P601.E1_marks_of m hm).1
  have h0 : ENNReal.ofReal (m ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [nmean, ite_eq_left hm, ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top, coreLaw, lintegral_prod _ measurable_gauge.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rfl

theorem nmean_gauge_ne {m : ℝ} (hm : 0 < m) : nmean (fun I => gauge I.1) m ≠ 0 ∧ nmean (fun I => gauge I.1) m ≠ ⊤ := by
  obtain ⟨h1, h2, -⟩ := P601.E1_gauge_of m hm
  have h0 : ENNReal.ofReal (m ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← nmean_gauge hm] at h1 h2
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, ENNReal.top_mul h0] at h2; exact lt_irrefl _ h2⟩

theorem refresh_eq (G : Core → ℝ≥0∞) {I : Core} (h : 0 < per I) :
    refresh G I = (nmean (fun I => gauge I.1) (per I))⁻¹ * (gauge I.1 * nmean G (per I)) := by
  have h0 : ENNReal.ofReal (per I ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e : nmean G (per I) * ENNReal.ofReal (per I ^ 2) = ∫⁻ y, G y ∂coreLaw (per I) := by
    rw [nmean, ite_eq_left h, ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top]
  show gauge I.1 / gaugeMass (per I) * ∫⁻ y, G y ∂coreLaw (per I) = _
  rw [← e, ← nmean_gauge h, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr h0)]
  calc _ = (nmean (fun I => gauge I.1) (per I))⁻¹ * (gauge I.1 * nmean G (per I)) *
        ((ENNReal.ofReal (per I ^ 2))⁻¹ * ENNReal.ofReal (per I ^ 2)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, mul_one]

/-- One step of the exhaustion: tests cut off at `k`. -/
theorem cut_test {C : CutReader n} (h : ∀ {M ε : ℝ} {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞}, 1 ≤ M → Test M ε F G₁ G₂ → ∀ l : ℝ, 0 < l →
      A C l F G₁ G₂ = A C l F G₂ G₁) {l : ℝ} (hl : 0 < l) {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞} (hF : Measurable F) (h1 : Measurable G₁)
    (h2 : Measurable G₂) (k : ℕ) : A C l (cutF F k) (cutG G₁ k) (cutG G₂ k) = A C l (cutF F k) (cutG G₂ k) (cutG G₁ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : ∀ {G G'}, A C l (cutF F 0) (cutG G 0) (cutG G' 0) = 0 := by
      intro G G'
      have : ∀ q, side (cutF F 0) (cutG G 0) (cutG G' 0) q = 0 := fun q => by simp [side, cutF]
      simp [A, CutReader.cutInt, this]
    rw [e, e]
  have mF : Measurable (cutF F k) := Measurable.ite (measurableSet_le measurable_rimArea measurable_const) (hF.min measurable_const) measurable_const
  have k0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have kt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hp : (0 : ℝ) < k + 1 := by positivity
  have eM : ((k + 1 : ℝ) ^ 2) * (1 / (k + 1)) = k + 1 := by field_simp
  have e1 : ENNReal.ofReal (k + 1 : ℝ) = (k + 1 : ℕ) := by rw [← ENNReal.ofReal_natCast]; norm_num
  have le1 : ∀ (G : Core → ℝ≥0∞) I, (k : ℝ≥0∞)⁻¹ * cutG G k I ≤ win01 ((k + 1 : ℝ) ^ 2) (1 / (k + 1)) I := by
    intro G I
    unfold win01 cutG inWin
    rw [eM, e1]
    split_ifs
    · calc _ ≤ (k : ℝ≥0∞)⁻¹ * k := mul_le_mul_right (min_le_right _ _) _
        _ = 1 := ENNReal.inv_mul_cancel k0 kt
    · simp
  have T : Test ((k + 1 : ℝ) ^ 2) (1 / (k + 1)) (fun O => (k : ℝ≥0∞)⁻¹ * cutF F k O) (fun I => (k : ℝ≥0∞)⁻¹ * cutG G₁ k I)
      (fun I => (k : ℝ≥0∞)⁻¹ * cutG G₂ k I) := by
    refine ⟨by positivity, mF.const_mul _, (cutG_meas h1 k).const_mul _, (cutG_meas h2 k).const_mul _, fun O => ?_, fun O hO => ?_, le1 _, le1 _⟩
    · unfold cutF
      split_ifs
      · calc _ ≤ (k : ℝ≥0∞)⁻¹ * k := mul_le_mul_right (min_le_right _ _) _
          _ = 1 := ENNReal.inv_mul_cancel k0 kt
      · simp
    · rw [eM, e1] at hO
      have : ¬ rimArea O ≤ k := not_le.2 (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ k) hO)
      simp [cutF, this]
  have hh := h (by nlinarith : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2) T l hl
  have c0 : (k : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 kt
  have ct : (k : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 k0
  have c3 : (k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top ct (ENNReal.mul_ne_top ct ct)
  have e2 : ∀ {G G' : Core → ℝ≥0∞}, Measurable G → Measurable G' → A C l (fun O => (k : ℝ≥0∞)⁻¹ * cutF F k O) (fun I => (k : ℝ≥0∞)⁻¹ * cutG G k I)
      (fun I => (k : ℝ≥0∞)⁻¹ * cutG G' k I) = ((k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹)) * A C l (cutF F k) (cutG G k) (cutG G' k) := by
    intro G G' mG mG'
    unfold A CutReader.cutInt
    rw [← lintegral_const_mul' _ _ c3]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ c3]
    refine lintegral_congr fun t => ?_
    simp only [side, nmean_smul (cutG_meas mG' k)]
    ring
  rw [e2 h1 h2, e2 h2 h1] at hh
  exact (ENNReal.mul_right_inj (mul_ne_zero c0 (mul_ne_zero c0 c0)) c3).1 hh

theorem A_sup (hA : AreaSplit) (C : CutReader n) {l : ℝ} (hl : 0 < l) {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞} (hF : Measurable F) (h1 : Measurable G₁)
    (h2 : Measurable G₂) : A C l F G₁ G₂ = ⨆ k, A C l (cutF F k) (cutG G₁ k) (cutG G₂ k) := by
  obtain ⟨E, hE, hs⟩ := hA n
  have mF : ∀ k, Measurable (cutF F k) := fun k =>
    Measurable.ite (measurableSet_le measurable_rimArea measurable_const) (hF.min measurable_const) measurable_const
  have ms : ∀ k, Measurable (side (cutF F k) (cutG G₁ k) (cutG G₂ k)) := fun k => measurable_side (mF k) (cutG_meas h1 k) (cutG_meas h2 k)
  have mono : ∀ q, Monotone fun k => side (cutF F k) (cutG G₁ k) (cutG G₂ k) q := fun q i j h =>
    mul_le_mul' (cutF_mono F _ h) (mul_le_mul' (cutG_mono G₁ _ h) (nmean_mono _ h))
  have m1 : ∀ k, Measurable fun y => ∫⁻ t in Ico (0 : ℝ) 1, side (cutF F k) (cutG G₁ k) (cutG G₂ k) (C.at' y (C.base y) t) := fun k =>
    ((ms k).comp C.measurable_base_at).lintegral_prod_right'
  have m2 : ∀ y k, Measurable fun t => side (cutF F k) (cutG G₁ k) (cutG G₂ k) (C.at' y (C.base y) t) := fun y k =>
    (ms k).comp (C.measurable_base_at.comp (measurable_const.prodMk measurable_id))
  unfold A CutReader.cutInt
  rw [← lintegral_iSup m1 fun i j h y => lintegral_mono fun t => mono _ h]
  refine lintegral_congr_ae ?_
  filter_upwards [C.full.2 l hl, hE.2 l hl] with y hy hyE
  rw [← lintegral_iSup (m2 y) fun i j h t => mono _ h]
  refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  have H := CutReader.at_hole hy (C.mbas y hy) ht
  obtain ⟨a1, a2, a3, a4⟩ := hs y hyE _ _ _ _ H
  show F _ * (G₁ _ * nmean G₂ _) = ⨆ k, cutF F k _ * (cutG G₁ k _ * nmean (cutG G₂ k) _)
  rw [sup_mul3 (cutF_mono F _) (cutG_mono G₁ _) (nmean_mono _), cutF_sup F a1, cutG_sup G₁ a2 H.2.2.finite.1.2.2, nmean_sup h2]

theorem free_of_tests (hA : AreaSplit) {C : CutReader n} (h : ∀ {M ε : ℝ} {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞}, 1 ≤ M → Test M ε F G₁ G₂ →
    ∀ l : ℝ, 0 < l → A C l F G₁ G₂ = A C l F G₂ G₁) : FreeAt C := by
  intro l hl F G hF hG
  let u : Rim → ℝ≥0∞ := fun O => (nmean (fun I => gauge I.1) (rimPer O).toReal)⁻¹
  have mu : Measurable u := ((measurable_nmean measurable_gauge).comp measurable_rimPer.ennreal_toReal).inv
  have key : A C l (fun O => F O * u O) G (fun I => gauge I.1) = A C l (fun O => F O * u O) (fun I => gauge I.1) G := by
    have mFu : Measurable fun O => F O * u O := hF.mul mu
    rw [A_sup hA C hl mFu hG measurable_gauge, A_sup hA C hl mFu measurable_gauge hG]
    exact iSup_congr fun k => cut_test h hl mFu hG measurable_gauge k
  have e : ∀ y ∈ C.good, ∀ t ∈ Ico (0 : ℝ) 1, u (C.at' y (C.base y) t).1 = (nmean (fun I => gauge I.1) (per (C.at' y (C.base y) t).2))⁻¹ ∧
      0 < per (C.at' y (C.base y) t).2 := by
    intro y hy t ht
    have H := CutReader.at_hole hy (C.mbas y hy) ht
    exact ⟨by show (nmean _ (rimPer _).toReal)⁻¹ = _; rw [H.rimPer]; rfl, H.per_pos⟩
  have e1 : C.cutInt l (fun q => F q.1 * G q.2) = A C l (fun O => F O * u O) G (fun I => gauge I.1) := by
    refine lintegral_congr_ae ((C.full.2 l hl).mono fun y hy => setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_)
    obtain ⟨h1, h2⟩ := e y hy t ht
    obtain ⟨h3, h4⟩ := nmean_gauge_ne h2
    show F _ * G _ = F _ * u _ * (G _ * nmean _ (per _))
    rw [h1]
    calc _ = F (C.at' y (C.base y) t).1 * G (C.at' y (C.base y) t).2 * 1 := (mul_one _).symm
      _ = _ := by rw [← ENNReal.inv_mul_cancel h3 h4]; ring
  have e2 : C.cutInt l (fun q => F q.1 * refresh G q.2) = A C l (fun O => F O * u O) (fun I => gauge I.1) G := by
    refine lintegral_congr_ae ((C.full.2 l hl).mono fun y hy => setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_)
    obtain ⟨h1, h2⟩ := e y hy t ht
    show F _ * refresh G _ = F _ * u _ * (S49.gauge _ * nmean G (per _))
    rw [h1, refresh_eq G h2, mul_assoc]
  rw [e1, e2, key]

end CriticalFK.P615
