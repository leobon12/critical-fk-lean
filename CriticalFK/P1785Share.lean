import CriticalFK.P1291
import CriticalFK.P1294Defs
import CriticalFK.P1785Shape

/-! P1785: `P1291.window` with the place of the window: every small window around the target shares the steps of the
continuation up to a given time before its end. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1785
open I01 P559 P1291
open P1294 (NearWindow windowTree)

theorem share_ae {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) (hf : FiniteAgreement c b i p F)
    (hpos : Positivity c b i p L) : ∀ᵐ z ∂allChartMeasure p c, ((L.cut c z).2.1 (some b) i).1 = false →
      ∀ (P r : ℝ), 0 < r → r < 1 → rootPath ((L.cut c z).2.2 (some b) i) 0 = P • vec r →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < rootDuration ((L.cut c z).2.2 (some b) i) →
        NearWindow (L.actual c b z).2 i r fun Q => ∀ s ≤ t, rootPath Q s - rootPath Q 0 =
          rootPath ((L.cut c z).2.2 (some b) i) s - rootPath ((L.cut c z).2.2 (some b) i) 0 := by
  have hall : ∀ᵐ z ∂allChartMeasure p c, ∀ l r s s' d : ℚ, 0 ≤ l → l < r → r ≤ 1 →
      Real.toNNReal s' < Real.toNNReal s → 0 < d →
      limitJointAt p L c z ∈ Inside c b i l r (Real.toNNReal s) d →
        Shared c b i l r (Real.toNNReal s') (limitJointAt p L c z) := by
    simp only [ae_all_iff]
    intro l r s s' d hl hlr hr hs hd
    exact limit_shared c b i hp hm hf hl hlr hr hs (by exact_mod_cast hd)
  filter_upwards [hall, hpos] with z hz hzp hmode P y hx0 hx1 hstart t ht
  set T := (L.cut c z).2.2 (some b) i with hT
  obtain ⟨s0, h0, hs0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have h0 : t < s0 := ENNReal.coe_lt_coe.1 h0
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < s0 from h0)
  obtain ⟨s', h3, h4⟩ := exists_rat_btwn h1
  have hs'0 : (0 : ℝ) ≤ s' := (NNReal.coe_nonneg _).trans h3.le
  have hs00 : (0 : ℝ) ≤ s := hs'0.trans h4.le
  have k1 : t < Real.toNNReal (s' : ℝ) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs'0]; exact h3
  have k2 : Real.toNNReal (s' : ℝ) < Real.toNNReal (s : ℝ) :=
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg hs'0).2 h4
  have k3 : Real.toNNReal (s : ℝ) < s0 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs00]; exact h2
  obtain ⟨δ0, hδ0, hh⟩ := hzp hmode s0 hs0
  obtain ⟨d, hd, hd0⟩ := exists_rat_btwn hδ0
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  set w := rootPath T with hw
  have w0 : w 0 0 = P * y := by rw [hstart]; rfl
  have w1 : w 0 1 = P * (1 - y) := by rw [hstart]; rfl
  have hL : δ0 ≤ w 0 0 := hh 0 zero_le 0
  have hP : 0 < P := by
    rw [w0] at hL
    exact (pos_iff_pos_of_mul_pos (hδ0.trans_le hL)).2 hx0
  have hsum : w 0 0 + w 0 1 = P := by rw [w0, w1]; ring
  set e := min ((d : ℝ) / 2 / P) (min y (1 - y)) with he
  have he0 : 0 < e := lt_min (by positivity) (lt_min hx0 (by linarith))
  have e1 : e ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : e ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
  have e3 : e * P ≤ d / 2 := (le_div_iff₀ hP).1 (min_le_left _ _)
  have hbes (a : ℚ) (ha : y - e < a) (ha' : (a : ℝ) < y + e) : Beside a (d / 2) w := by
    unfold Beside
    rw [hsum, w0, show (a : ℝ) * P - P * y = (a - y) * P by ring, abs_mul, abs_of_pos hP]
    refine (mul_lt_mul_of_pos_right ?_ hP).trans_le e3
    rw [abs_lt]; constructor <;> linarith
  refine ⟨e, he0, fun l r hl hly hyr hr => ?_⟩
  have hlr' : (l : ℝ) < r := hly.trans hyr
  have hin : limitJointAt p L c z ∈ Inside c b i l r (Real.toNNReal s) d :=
    ⟨⟨hmode, (ENNReal.coe_lt_coe.2 k3).trans hs0⟩, held_interior k3 hd0 hh,
      hbes l hl (by linarith), hbes r (by linarith) hr⟩
  obtain ⟨-, a2⟩ := hz l r s s' d (by exact_mod_cast (show (0 : ℝ) ≤ l by linarith)) (by exact_mod_cast hlr')
    (by exact_mod_cast (show (r : ℝ) ≤ 1 by linarith)) k2 hd' hin
  exact fun q hq => a2 q (hq.trans_lt k1)

end CriticalFK.P1785
