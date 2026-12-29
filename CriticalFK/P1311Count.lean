import CriticalFK.P1311Words
import CriticalFK.P1311Central
import CriticalFK.P84Area
import CriticalFK.P659Weights
import CriticalFK.P660Length

/-! P1311: the finite map rarely has a loop whose ring word has an unbalanced prefix. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1311
open S03 ST1

/-- Codes of cuts with a bad word. -/
def badCodes (d : ℝ) : Set P191.CutCode := {c | PreBad d c.2.1.val}

/-- The error of one map with `n` edges. -/
def err (d : ℝ) (n : ℕ) : ℝ := Real.exp (-(d ^ 2 / (4 * n)))

theorem prefactor_le {C : ℝ} (hC : ∀ p, f p ≤ C) {n : ℕ} (hn : 0 < n) {k l : ℕ} (hN : 0 < k + l) :
    ringPrefactor n k l ≤ 4 * n * C ^ 2 / normalizedZ n * ringKernel k l := by
  have hZ := P659.normalizedZ_pos hn
  have h1 : 0 ≤ ringKernel k l := by unfold ringKernel; positivity
  have h2 := P74.f_nonneg k
  have h3 := P74.f_nonneg l
  have h4 : (1 : ℝ) ≤ ((k + l : ℕ) : ℝ) := by exact_mod_cast hN
  have h5 : f k * f l ≤ C ^ 2 := by
    rw [sq]; exact mul_le_mul (hC k) (hC l) h3 (h2.trans (hC k))
  unfold ringPrefactor
  rw [div_mul_eq_mul_div _ (normalizedZ n), div_le_div_iff_of_pos_right hZ]
  have h6 : 4 * (n : ℝ) / ((k + l : ℕ) : ℝ) ≤ 4 * n := div_le_self (by positivity) h4
  calc _ = (4 * (n : ℝ) / ((k + l : ℕ) : ℝ)) * ringKernel k l * (f k * f l) := by ring
    _ ≤ (4 * n) * ringKernel k l * C ^ 2 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h6 h1) h5 (mul_nonneg h2 h3) (by positivity)
    _ = _ := by ring

theorem intensity_bad {C : ℝ} (hC : ∀ p, f p ≤ C) {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    P191.fillingIntensity n (badCodes d) ≤
      ENNReal.ofReal (((2 * n + 1) ^ 2 : ℝ) * (4 * n * C ^ 2 / normalizedZ n * (2 * (2 * n + 1) * err d n))) := by
  have hZ := P659.normalizedZ_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set T : ℝ≥0∞ := ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n * (2 * (2 * n + 1) * err d n)) with hT
  rw [P191.fillingIntensity, Measure.sum_apply _ .of_discrete]
  have term : ∀ p : ℕ × ℕ, (if 0 < p.1 + p.2 then
    ENNReal.ofReal (ringPrefactor n p.1 p.2) •
      ((ringFillings p.1 p.2).restrict {q | q.2 ∈ volumeConstraint n p.1 p.2}).map
        (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) else 0) (badCodes d) ≤
      if p ∈ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) then T else 0 := by
    rintro ⟨k, l⟩
    dsimp only
    split_ifs with h1 h2 h2
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete, smul_eq_mul]
      by_cases hkl : k + l ≤ 2 * n
      · have e1 : ((ringFillings k l).restrict {q | q.2 ∈ volumeConstraint n k l})
            (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l) ⁻¹' badCodes d) ≤
            ringWordLaw k l {w | PreBad d w.val} := by
          refine (Measure.restrict_le_self _).trans ?_
          have e2 : @Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l) ⁻¹' badCodes d =
            {w : RingWord k l | PreBad d w.val} ×ˢ univ := by ext ⟨w, D⟩; simp [badCodes]
          rw [e2, ringFillings, Measure.prod_prod]
          exact mul_le_of_le_one_right zero_le (P85.independentDisks_univ_le k l)
        have h0 : 0 ≤ 4 * n * C ^ 2 / normalizedZ n := by positivity
        calc _ ≤ ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n * ringKernel k l) * ringWordLaw k l {w | PreBad d w.val} :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (prefactor_le hC hn h1)) e1
          _ = ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n) * (ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | PreBad d w.val}) := by
              rw [ENNReal.ofReal_mul h0, mul_assoc]
          _ ≤ ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n) * ENNReal.ofReal (2 * (2 * n + 1) * err d n) := by
              refine mul_le_mul' le_rfl ((kernel_bad h1 hd).trans (ENNReal.ofReal_le_ofReal ?_))
              have h3 : ((k + l : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hkl
              have h4 : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by exact_mod_cast h1
              refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = T := by rw [← ENNReal.ofReal_mul h0]
      · have hv : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} = ∅ := by
          ext q
          simp only [volumeConstraint, remainingVolume, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          omega
        rw [hv, Measure.restrict_empty]; simp
    · have hv : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} = ∅ := by
        ext q
        simp only [volumeConstraint, remainingVolume, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h2
        omega
      rw [hv, Measure.restrict_empty]; simp
    · simp
    · simp
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [tsum_eq_sum (s := Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)) fun p hp => ite_eq_right hp,
    Finset.sum_congr rfl fun p hp => ite_eq_left hp, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), hT]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring

/-- A map with a bad word is seen by the cut law. -/
theorem map_seen {n : ℕ+} {d : ℝ} {M : ST1.F n} (h : MapBad d M) :
    1 ≤ ENNReal.ofReal (4 * (n : ℕ)) * ∑ L : Interface (representative M).1.val (representative M).2, P191.cutLaw M L (badCodes d) := by
  obtain ⟨t, ht, q, hq, hb⟩ := h
  set L := (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t with hL
  set N := bluePerimeter (representative M) L + redPerimeter (representative M) L with hN
  have hN0 : 0 < N := by
    obtain ⟨e, he⟩ := P505.ringInOriginal_of_cut (P85.selected_spec hq)
    obtain ⟨_, _, h0, _⟩ := ring_strand he
    exact h0
  have hN1 : N ≤ 4 * (n : ℕ) := by
    have h1 : ∀ s : Finset (Flag n), s.card / 2 ≤ 2 * (n : ℕ) := fun s => by
      have := s.card_le_univ
      rw [P84.flag_card] at this; omega
    have h2 := h1 (Finset.univ.filter fun t : Flag n =>
      (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧ t.1.1 ∈ (representative M).2)
    have h3 := h1 (Finset.univ.filter fun t : Flag n =>
      (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧ t.1.1 ∉ (representative M).2)
    rw [hN]; unfold bluePerimeter redPerimeter; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : ENNReal.ofReal (1 / N) ≤ P191.cutLaw M L (badCodes d) := by
    rw [P191.cutLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    have h2 : (1 : ℝ≥0∞) ≤ ∑ t, P191.cutDirac M L t (badCodes d) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun t => P191.cutDirac M L t (badCodes d)) (fun _ _ => zero_le) (Finset.mem_univ t))
      rw [P191.cutDirac, dite_eq_left ⟨hL.symm, ht⟩, hq, P191.cutPoint, Measure.dirac_apply' _ .of_discrete, indicator_of_mem]
      · rfl
      · exact hb
    exact (mul_one _).symm.trans_le (mul_le_mul' le_rfl h2)
  refine le_trans ?_ (mul_le_mul' le_rfl (h1.trans (Finset.single_le_sum (f := fun L => P191.cutLaw M L (badCodes d)) (fun _ _ => zero_le) (Finset.mem_univ L))))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div, le_div_iff₀ hNr, one_mul]
  exact_mod_cast hN1

theorem map_bad {C : ℝ} (hC : ∀ p, f p ≤ C) (n : ℕ+) {d : ℝ} (hd : 0 ≤ d) :
    sampleMeasure n {y | MapBad d y.1} ≤
      ENNReal.ofReal (864 * C ^ 2 * (n : ℕ) ^ 5 * err d n / normalizedZ n) := by
  have hZ := P659.normalizedZ_pos n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hm : MeasurableSet {y : ST1.Sample n | MapBad d y.1} := P191.measurable_class (fun M => MapBad d M) (t := {p | p}) trivial
  have h1 : sampleMeasure n {y | MapBad d y.1} ≤ ENNReal.ofReal (4 * (n : ℕ)) * P191.fillingIntensity n (badCodes d) := by
    rw [← P191.cut_intensity P660.ring_law, Measure.bind_apply .of_discrete
      (P191.measurable_class (fun M => ∑ L, P191.cutLaw M L)).aemeasurable, ← lintegral_const_mul _ (by
        exact P191.measurable_class (fun M => (∑ L : Interface (representative M).1.val (representative M).2, P191.cutLaw M L) (badCodes d))),
      ← lintegral_indicator_one hm]
    refine lintegral_mono fun y => ?_
    by_cases hy : MapBad d y.1
    · rw [indicator_of_mem (show y ∈ {y : ST1.Sample n | MapBad d y.1} from hy)]
      simpa [Measure.finsetSum_apply] using map_seen hy
    · rw [indicator_of_notMem (show y ∉ {y : ST1.Sample n | MapBad d y.1} from hy)]; exact zero_le
  refine h1.trans ((mul_le_mul' le_rfl (intensity_bad hC n.pos hd)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : 0 < err d n := Real.exp_pos _
  have h3 : (2 * ((n : ℕ) : ℝ) + 1) ^ 3 ≤ 27 * ((n : ℕ) : ℝ) ^ 3 := by
    calc _ ≤ (3 * ((n : ℕ) : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h4 : 0 ≤ 32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err d n / normalizedZ n := by positivity
  calc _ = (32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err d n / normalizedZ n) * (2 * ((n : ℕ) : ℝ) + 1) ^ 3 := by ring
    _ ≤ (32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err d n / normalizedZ n) * (27 * ((n : ℕ) : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

end CriticalFK.P1311
