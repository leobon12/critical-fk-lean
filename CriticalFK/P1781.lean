import CriticalFK.P1781Count
import CriticalFK.P1781Volume
import CriticalFK.P1335Plan

/-! P1781: the mean number of cuts with a given code in front, and perimeter and volume behind, is a product (`P1335.Gap5`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1781
open I01 S03 ST1

/-- What remains behind: the ring word and a disk of volume `v`. -/
abbrev Blue (k l v : ℕ) := RingWord k l × {E : Disk l // diskVolume E = v}
abbrev Red (k l v : ℕ) := RingWord l k × {E : Disk l // diskVolume E = v}

def blueCode {k l v : ℕ} (D : Disk k) (a : Blue k l v) : P191.CutCode := ⟨(k, l), a.1, D, a.2.1⟩
def redCode {k l v : ℕ} (D : Disk k) (a : Red k l v) : P191.CutCode := ⟨(l, k), a.1, a.2.1, D⟩

theorem blueCode_injective {k l v : ℕ} (D : Disk k) : Function.Injective (blueCode (l := l) (v := v) D) := by
  rintro ⟨w, E, hE⟩ ⟨w', E', hE'⟩ h
  have h1 := sigma_mk_injective h
  simp only [Prod.mk.injEq, true_and] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

theorem redCode_injective {k l v : ℕ} (D : Disk k) : Function.Injective (redCode (l := l) (v := v) D) := by
  rintro ⟨w, E, hE⟩ ⟨w', E', hE'⟩ h
  have h1 := sigma_mk_injective h
  simp only [Prod.mk.injEq, and_true] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

theorem blueCode_range {k l v : ℕ} (D : Disk k) :
    range (blueCode (l := l) (v := v) D) = codes ({D} ×ˢ {E : Disk l | diskVolume E = v}) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨(a.1, D, a.2.1), ⟨rfl, a.2.2⟩, rfl⟩
  · rintro ⟨⟨w, D', E⟩, ⟨h1, h2⟩, rfl⟩
    obtain rfl : D' = D := h1
    exact ⟨(w, ⟨E, h2⟩), rfl⟩

theorem redCode_range {k l v : ℕ} (D : Disk k) :
    range (redCode (l := l) (v := v) D) = codes ({E : Disk l | diskVolume E = v} ×ˢ {D}) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨(a.1, a.2.1, D), ⟨a.2.2, rfl⟩, rfl⟩
  · rintro ⟨⟨w, E, D'⟩, ⟨h2, h1⟩, rfl⟩
    obtain rfl : D' = D := h1
    exact ⟨(w, ⟨E, h2⟩), rfl⟩

/-- The codes of all cuts which `P1335.Cut` allows. -/
def allCodes (c : P1335.Code) (l v : ℕ) : Set P191.CutCode :=
  if c.1 = true then range (blueCode (l := l) (v := v) c.2.2.1) else range (redCode (l := l) (v := v) c.2.2.1)

theorem count_marks (c : P1335.Code) (l v j : ℕ) (y : FiniteSample j)
    (L : Interface (representative y.1.1).1.val (representative y.1.1).2) (s : Flag (ST4.size j)) :
    (∑ t : Flag (ST4.size j), if L ≠ P1335.center ⟨j, y, t⟩ ∧ P1335.Cut ⟨j, y, t⟩ L s c l v then (1 : ℝ≥0∞) else 0) =
      if diskCrossed c.2.2.1 c.2.2.2 then P191.cutDirac y.1.1 L s (allCodes c l v) else 0 := by
  obtain ⟨b, k, D, d⟩ := c
  cases b
  · have e : allCodes ⟨false, k, D, d⟩ l v = range (redCode (l := l) (v := v) D) := ite_eq_right (by simp)
    rw [e]
    refine Eq.trans ?_ (count_hits (redCode (l := l) (v := v) D) (redCode_injective D) (fun _ => .inr d) (diskCrossed D d)
      (fun _ => Iff.rfl) y.1.1 L s)
    refine Finset.sum_congr rfl fun t _ => if_congr (and_congr Iff.rfl ?_) rfl rfl
    constructor
    · rintro ⟨h, hs, E, hE, ⟨h1, -⟩ | ⟨-, w, e, h2, h3⟩⟩
      · cases h1
      · obtain rfl : lp y.1.1 s = L := h
        exact ⟨rfl, hs, (w, ⟨E, hE⟩), e, h2, h3⟩
    · rintro ⟨rfl, hs, ⟨w, E, hE⟩, e, h2, h3⟩
      exact ⟨rfl, hs, E, hE, .inr ⟨rfl, w, e, h2, h3⟩⟩
  · have e : allCodes ⟨true, k, D, d⟩ l v = range (blueCode (l := l) (v := v) D) := ite_eq_left rfl
    rw [e]
    refine Eq.trans ?_ (count_hits (blueCode (l := l) (v := v) D) (blueCode_injective D) (fun _ => .inl d) (diskCrossed D d)
      (fun _ => Iff.rfl) y.1.1 L s)
    refine Finset.sum_congr rfl fun t _ => if_congr (and_congr Iff.rfl ?_) rfl rfl
    constructor
    · rintro ⟨h, hs, E, hE, ⟨-, w, e, h2, h3⟩ | ⟨h1, -⟩⟩
      · obtain rfl : lp y.1.1 s = L := h
        exact ⟨rfl, hs, (w, ⟨E, hE⟩), e, h2, h3⟩
      · cases h1
    · rintro ⟨rfl, hs, ⟨w, E, hE⟩, e, h2, h3⟩
      exact ⟨rfl, hs, E, hE, .inl ⟨rfl, w, e, h2, h3⟩⟩

/-- Summing over the marked flag gives the cut law of `P191`. -/
theorem sum_marks (c : P1335.Code) (l v j : ℕ) (y : FiniteSample j) :
    ∑ t : Flag (ST4.size j), P1335.cutCount c l v ⟨j, y, t⟩ =
      if diskCrossed c.2.2.1 c.2.2.2 then
        ∑ L : Interface (representative y.1.1).1.val (representative y.1.1).2, P191.cutLaw y.1.1 L (allCodes c l v) else 0 := by
  let p : Interface (representative y.1.1).1.val (representative y.1.1).2 → ℕ := fun L =>
    bluePerimeter (representative y.1.1) L + redPerimeter (representative y.1.1) L
  have e1 : ∀ t : Flag (ST4.size j), P1335.cutCount c l v ⟨j, y, t⟩ =
      ∑ L : Interface (representative y.1.1).1.val (representative y.1.1).2, ∑ s : Flag (ST4.size j),
        (p L : ℝ≥0∞)⁻¹ * if L ≠ P1335.center ⟨j, y, t⟩ ∧ P1335.Cut ⟨j, y, t⟩ L s c l v then 1 else 0 := by
    intro t
    unfold P1335.cutCount
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← Finset.mul_sum]
    split_ifs with h
    · rw [div_eq_mul_inv, mul_comm, Finset.natCast_card_filter]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl)
      exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
    · rw [Finset.sum_eq_zero fun s _ => ite_eq_right fun h1 => h h1.1, mul_zero]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ L : Interface (representative y.1.1).1.val (representative y.1.1).2,
      (∑ t : Flag (ST4.size j), ∑ s : Flag (ST4.size j),
        (p L : ℝ≥0∞)⁻¹ * if L ≠ P1335.center ⟨j, y, t⟩ ∧ P1335.Cut ⟨j, y, t⟩ L s c l v then 1 else 0) =
      if diskCrossed c.2.2.1 c.2.2.2 then P191.cutLaw y.1.1 L (allCodes c l v) else 0 := by
    intro L
    have hp : 0 < p L := P70.interface_perimeter_positive (representative y.1.1) L
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun s _ => count_marks c l v j y L s]
    split_ifs
    · rw [P191.cutLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      congr 1
      change _ = ENNReal.ofReal (1 / (p L : ℝ))
      rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hp), ENNReal.ofReal_natCast]
    · simp
  rw [Finset.sum_congr rfl fun L _ => e2 L]
  split_ifs <;> simp

theorem weight_measurable : Measurable fun x : PalmSample => edgeWeight x.1 :=
  P191.measurable_sigma_out _ fun k => (measurable_const : Measurable fun _ : FiniteSample k × Flag (ST4.size k) => edgeWeight k)

theorem sample_mean (j : ℕ) (T : Set P191.CutCode) :
    ∫⁻ y : ST1.Sample (ST4.size j), ∑ L : Interface (representative y.1).1.val (representative y.1).2, P191.cutLaw y.1 L T
      ∂sampleMeasure (ST4.size j) = P191.fillingIntensity (j + 1) T := by
  have hi := congrArg (fun μ : Measure P191.CutCode => μ T) (P191.cut_intensity (n := ST4.size j) P660.ring_law)
  rw [Measure.bind_apply .of_discrete (P191.measurable_class (fun M => ∑ L, P191.cutLaw M L)).aemeasurable] at hi
  simp only [Measure.finsetSum_apply] at hi
  exact hi

theorem forget_seeds (j : ℕ) {G : ST1.Sample (ST4.size j) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y.1 ∂finiteLaw j = ∫⁻ y, G y ∂sampleMeasure (ST4.size j) := by
  have hs : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  unfold finiteLaw
  have h : Measurable fun y : ST1.Sample (ST4.size j) × Seeds => G y.1 := hG.comp measurable_fst
  rw [lintegral_prod _ h.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

theorem read_marks (j : ℕ) {F : PalmSample → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂((finiteLaw j).prod Measure.count).map (Sigma.mk j : _ → PalmSample) =
      ∫⁻ y, ∑ t : Flag (ST4.size j), F ⟨j, y, t⟩ ∂finiteLaw j := by
  have hF' : Measurable fun z : FiniteSample j × Flag (ST4.size j) => F ⟨j, z⟩ := hF.comp (P191.measurable_sigma_in j)
  rw [lintegral_map hF (P191.measurable_sigma_in j), lintegral_prod _ hF'.aemeasurable]
  simp_rw [lintegral_count, tsum_fintype]

theorem finite_mean (c : P1335.Code) (l v j : ℕ) :
    ∫⁻ x, edgeWeight x.1 * P1335.cutCount c l v x ∂((finiteLaw j).prod Measure.count).map (Sigma.mk j : _ → PalmSample) =
      if diskCrossed c.2.2.1 c.2.2.2 then edgeWeight j * P191.fillingIntensity (j + 1) (allCodes c l v) else 0 := by
  have hm : Measurable fun x : PalmSample => edgeWeight x.1 * P1335.cutCount c l v x :=
    weight_measurable.mul (P1335.cutCount_measurable c l v)
  rw [read_marks j hm]
  have hG : Measurable fun y : ST1.Sample (ST4.size j) =>
      ∑ L : Interface (representative y.1).1.val (representative y.1).2, P191.cutLaw y.1 L (allCodes c l v) :=
    P191.measurable_class
      (fun M => ∑ L : Interface (representative M).1.val (representative M).2, P191.cutLaw M L (allCodes c l v))
  have e : ∀ y : FiniteSample j, ∑ t : Flag (ST4.size j), edgeWeight j * P1335.cutCount c l v ⟨j, y, t⟩ =
      edgeWeight j * if diskCrossed c.2.2.1 c.2.2.2 then
        ∑ L : Interface (representative y.1.1).1.val (representative y.1.1).2, P191.cutLaw y.1.1 L (allCodes c l v) else 0 :=
    fun y => by rw [← Finset.mul_sum, sum_marks]
  refine (lintegral_congr e).trans ?_
  split_ifs
  · have h : Measurable fun y : FiniteSample j =>
        ∑ L : Interface (representative y.1.1).1.val (representative y.1.1).2, P191.cutLaw y.1.1 L (allCodes c l v) :=
      hG.comp measurable_fst
    rw [lintegral_const_mul _ h, forget_seeds j hG, sample_mean]
  · simp

/-- **The mean number of cuts is a product.** -/
theorem Gap5_of : CriticalFK.P1335.Gap5 := by
  refine ⟨fun c => if diskCrossed c.2.2.1 c.2.2.2 then ENNReal.ofReal (f c.2.1) * criticalDisk c.2.1 {c.2.2.1} else 0, fun c l v => ?_⟩
  change ∫⁻ x, edgeWeight x.1 * P1335.cutCount c l v x ∂palmSource = _
  rw [palmSource, lintegral_sum_measure]
  simp_rw [finite_mean]
  by_cases h : diskCrossed c.2.2.1 c.2.2.2
  · simp only [h, ite_true]
    obtain ⟨b, k, D, d⟩ := c
    cases b
    · have e : allCodes ⟨false, k, D, d⟩ l v = range (redCode (l := l) (v := v) D) := ite_eq_right (by simp)
      simp_rw [e, redCode_range]
      exact red_mass D l v
    · have e : allCodes ⟨true, k, D, d⟩ l v = range (blueCode (l := l) (v := v) D) := ite_eq_left rfl
      simp_rw [e, blueCode_range]
      exact blue_mass D l v
  · simp [h]

end CriticalFK.P1781
#print axioms CriticalFK.P1781.Gap5_of
