import CriticalFK.P658Contracts
import CriticalFK.P488Late

/-! P907: one sample: near the end of the limit path the finite path has small side sums, and the lifetimes converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open F14 hiding Word
open S08 P488

/-- There is a large side sum after the time `tm (a+1) b`. -/
def Sums (l a b k : ℕ) (q : Word) : Prop :=
  ∃ i c, (tm (a + 1) b : ℝ) < stepTime k i ∧ runLengths q.1 (q.2.take i) = some c ∧ ep l * k ≤ c.perimeter

/-- The limit path is over at the time `tm a b`, the word is not. -/
def Lifes (l a b k : ℕ) (q : Word) : Prop := ((tm a b : ℝ) + ep l) * F05.peelingTime k ≤ q.2.length

variable {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath}

lemma time_count {P : ℝ} (hP : 1 < P) (t : ℝ≥0) :
    (⌊t / P163.clockMesh P⌋₊ : ℝ) ≤ t * F05.peelingTime P ∧ t * F05.peelingTime P < ⌊t / P163.clockMesh P⌋₊ + 1 := by
  have ha := P163.clock_pos hP
  have hτ' : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have e : ((t / P163.clockMesh P : ℝ≥0) : ℝ) = t * F05.peelingTime P := by
    rw [NNReal.coe_div, hτ', div_div_eq_mul_div, div_one]
  constructor
  · rw [← e]; exact_mod_cast NNReal.coe_le_coe.2 (Nat.floor_le (a := t / P163.clockMesh P) zero_le)
  · rw [← e]; exact_mod_cast NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one (t / P163.clockMesh P))

/-- A step before the end of the limit path with a small side sum. -/
theorem low_eventually (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hv : Ends v)
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v) {H η δ : ℝ} (hH : v.1.toReal ≤ H) (hη : 0 < η)
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∃ i : ℕ, (i : ℝ) ≤ (H + η) * F05.peelingTime (k n) ∧ ∃ c, runLengths (q n).1 ((q n).2.take i) = some c ∧
      (c.perimeter : ℝ) ≤ δ * k n := by
  obtain ⟨h, -, h1, h2, -⟩ := exists_late hv (h := 0) (by simpa using hv.1) (δ := δ / 4) (by positivity)
  have h3 : (h : ℝ) < v.1.toReal := by
    rw [← ENNReal.coe_toReal]; exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.2.1.ne).2 h1
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h2k : ∀ᶠ n in atTop, 2 / (k n : ℝ) < δ / 4 := (hkR.const_div_atTop 2).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hJ h h1 (min η (δ / 8)) (by positivity), h2k, hkR.eventually_gt_atTop 1] with n ⟨l, hl, hd⟩ h4 hP
  have ha := P163.clock_pos hP
  obtain ⟨c, hc⟩ := take_some (hq n) ⌊l h / P163.clockMesh (k n)⌋₊
  refine ⟨_, (time_count hP (l h)).1.trans ?_, c, hc, ?_⟩
  · have := (abs_lt.1 (hl h le_rfl)).2.trans_le (min_le_left _ _)
    gcongr; linarith
  · have h5 := (abs_le.1 (sum_word hP hc (hd h le_rfl))).2
    have h6 := min_le_right η (δ / 8)
    rw [← div_le_iff₀ (by linarith)]
    linarith

theorem late_near (hk : Tendsto k atTop atTop) (hv : Ends v) (hpos : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → 0 < S07.perimeter v t)
    (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome)
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v)
    (h1 : ∀ l a b : ℕ, Quiet l a b v → ∀ᶠ n in atTop, ¬ Sums l a b (k n) (q n))
    (h2 : ∀ l a b : ℕ, v.1.toReal < tm a b → ∀ᶠ n in atTop, ¬ Lifes l a b (k n) (q n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, S48.PathNearLate ε (k n) (q n).1 (q n).2 v := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  set L := v.1.toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  -- the path
  have A : ∀ᶠ n in atTop, ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ S07.perimeter v h < ε ∧
      ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧
        dist (vectorEval (sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) (l t)) (v.2.val t) < ε) ∧
        ∀ (i : ℕ) c, (l h : ℝ) * F05.peelingTime (k n) ≤ i → runLengths (q n).1 ((q n).2.take i) = some c → (c.perimeter : ℝ) < ε * k n := by
    obtain ⟨l₀, hl₀⟩ := exists_nat_one_div_lt hε
    change ep l₀ < ε at hl₀
    obtain ⟨a, b, hab⟩ := exists_quiet hv l₀
    obtain ⟨h, g1, g2, g3, g4⟩ := exists_late hv hab.1 hε
    have g5 : (0 : ℝ) < h - tm (a + 1) b := sub_pos.2 (by exact_mod_cast g1)
    filter_upwards [hJ h g2 (min ε (h - tm (a + 1) b)) (by positivity), h1 l₀ a b hab, hkR.eventually_gt_atTop 1] with n ⟨l, hl, hd⟩ g6 hP
    refine ⟨h, g2, g4, g3, l, fun t ht => ⟨(hl t ht).trans_le (min_le_left _ _), (hd t ht).trans_le (min_le_left _ _)⟩, fun i c hi hc => ?_⟩
    have ha := P163.clock_pos hP
    have g7 := (abs_lt.1 ((hl h le_rfl).trans_le (min_le_right _ _))).1
    by_contra hcon
    refine g6 ⟨i, c, ?_, hc, le_trans ?_ (not_lt.1 hcon)⟩
    · unfold stepTime
      rw [lt_div_iff₀ ha]
      have : ((tm (a + 1) b : ℝ≥0) : ℝ) * F05.peelingTime (k n) < l h * F05.peelingTime (k n) := by gcongr; linarith
      linarith
    · gcongr
  -- the word is not longer
  have B : ∀ᶠ n in atTop, ((q n).2.length : ℝ) / F05.peelingTime (k n) < L + ε := by
    obtain ⟨l₀, hl₀⟩ := exists_nat_one_div_lt (half_pos hε)
    change ep l₀ < ε / 2 at hl₀
    have hb : (0 : ℝ) < (l₀ : ℝ) + 1 := by positivity
    have g1 : L < tm (⌊L * (l₀ + 1)⌋₊ + 1) l₀ := by
      have : ((tm (⌊L * (l₀ + 1)⌋₊ + 1) l₀ : ℝ≥0) : ℝ) = (⌊L * (l₀ + 1)⌋₊ + 1) / ((l₀ : ℝ) + 1) := by simp [tm]
      rw [this, lt_div_iff₀ hb]
      exact Nat.lt_floor_add_one _
    have g2 : ((tm (⌊L * (l₀ + 1)⌋₊ + 1) l₀ : ℝ≥0) : ℝ) ≤ L + ep l₀ := by
      have : ((tm (⌊L * (l₀ + 1)⌋₊ + 1) l₀ : ℝ≥0) : ℝ) = (⌊L * (l₀ + 1)⌋₊ + 1) / ((l₀ : ℝ) + 1) := by simp [tm]
      rw [this, ep, div_le_iff₀ hb, add_mul, one_div, inv_mul_cancel₀ hb.ne']
      gcongr
      exact Nat.floor_le (by positivity)
    filter_upwards [h2 l₀ _ _ g1, hkR.eventually_gt_atTop 1] with n g3 hP
    have ha := P163.clock_pos hP
    rw [div_lt_iff₀ ha]
    exact (not_le.1 g3).trans_le (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  -- the word is not shorter
  have D : ∀ᶠ n in atTop, L - ε < ((q n).2.length : ℝ) / F05.peelingTime (k n) := by
    obtain ⟨t, -, g1, -, g2⟩ := exists_late hv (h := 0) (by simpa using hv.1) (half_pos hε)
    have hp := hpos t g1
    set p := S07.perimeter v t
    obtain ⟨h, g3, g4, g5, -⟩ := exists_late hv g1 (δ := p / 4) (by positivity)
    have h2k : ∀ᶠ n in atTop, 2 / (k n : ℝ) < p / 16 := (hkR.const_div_atTop 2).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hJ h g4 (min (ε / 2) (p / 16)) (by positivity), h2k, hkR.eventually_gt_atTop 1] with n ⟨l, hl, hd⟩ g6 hP
    have ha := P163.clock_pos hP
    have hτ := P163.clockMesh_pos hP
    obtain ⟨c₁, hc₁⟩ := take_some (hq n) ⌊l t / P163.clockMesh (k n)⌋₊
    obtain ⟨c₂, hc₂⟩ := take_some (hq n) ⌊l h / P163.clockMesh (k n)⌋₊
    have e1 := (abs_le.1 (sum_word hP hc₁ (hd t g3.le))).1
    have e2 := (abs_le.1 (sum_word hP hc₂ (hd h le_rfl))).2
    have e3 := min_le_right (ε / 2) (p / 16)
    have hlt : ⌊l t / P163.clockMesh (k n)⌋₊ < (q n).2.length := by
      by_contra hc
      have hle : ⌊l t / P163.clockMesh (k n)⌋₊ ≤ ⌊l h / P163.clockMesh (k n)⌋₊ := by
        refine Nat.floor_mono ?_
        gcongr
      rw [List.take_of_length_le (not_lt.1 hc)] at hc₁
      rw [List.take_of_length_le ((not_lt.1 hc).trans hle), hc₁] at hc₂
      obtain rfl := Option.some.inj hc₂
      linarith
    have e4 : (⌊l t / P163.clockMesh (k n)⌋₊ : ℝ) + 1 ≤ (q n).2.length := by exact_mod_cast hlt
    have e5 := (time_count hP (l t)).2
    have e6 := (abs_lt.1 ((hl t g3.le).trans_le (min_le_left _ _))).1
    rw [lt_div_iff₀ ha]
    have e7 : (L - ε) * F05.peelingTime (k n) ≤ l t * F05.peelingTime (k n) := by gcongr; linarith
    linarith
  filter_upwards [A, B, D] with n g1 g2 g3
  exact ⟨g1, abs_lt.2 ⟨by linarith, by linarith⟩⟩

end CriticalFK.P907
#print axioms CriticalFK.P907.late_near
