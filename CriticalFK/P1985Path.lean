import CriticalFK.P1985Low
import CriticalFK.P1956Paths
import CriticalFK.P1893Model

/-! P1985: the least value of a side up to the duration (`P1893.runMin`): it is read off the word of a key, and it is continuous at scales whose
path does not jump at the duration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1985
open I01 P1893

theorem low_exists (w : List S08.RawMove) (a : Fin 2) : ∃ m, IsLow w a m := by
  obtain ⟨j, hj, h⟩ := (Finset.range (w.length + 1)).exists_min_image (listPos w a) ⟨0, by simp⟩
  exact ⟨_, ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩, fun i hi => h i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))⟩

/-- Least value of side a of a word. -/
def low (w : List S08.RawMove) (a : Fin 2) : ℝ := (low_exists w a).choose

theorem low_spec (w : List S08.RawMove) (a : Fin 2) : IsLow w a (low w a) := (low_exists w a).choose_spec

theorem path_value {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) (r : ℝ≥0) :
    stepWordPath P w r a = listPos w a ⌊r / P163.clockMesh P⌋₊ / P := by
  rw [P966.stepWordPath_apply hP]
  unfold listPos cor
  fin_cases a <;> simp

theorem runMin_key (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (k : RawChartKey c) {i : ℕ} (hi : i < c.key.schema.sweeps) (a : Fin 2) :
    runMin (keyScales c P k) i a = low (keyWord c k i) a / P := by
  have hP0 : 0 < P := by linarith
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  set w := keyWord c k i
  obtain ⟨⟨j, hj, h1⟩, h2⟩ := low_spec w a
  have e1 : (keyScales c P k).2.1 i = (w.length : ℝ) / F05.peelingTime P := ite_eq_left hi
  refine IsLeast.csInf_eq ⟨⟨j * P163.clockMesh P, ?_, ?_⟩, ?_⟩
  · change (((j : ℝ≥0) * P163.clockMesh P : ℝ≥0) : ℝ) ≤ _
    rw [e1]; push_cast
    rw [hmT, mul_one_div]
    gcongr
  · change stepWordPath P w _ a = _
    rw [path_value hP, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast, h1]
  · rintro _ ⟨t, ht, rfl⟩
    change _ ≤ stepWordPath P w t a
    rw [path_value hP]
    have ht : (t : ℝ) ≤ (w.length : ℝ) / F05.peelingTime P := e1 ▸ ht
    refine div_le_div_of_nonneg_right (h2 _ ?_) hP0.le
    refine Nat.floor_le_of_le ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_div, hmT, div_div_eq_mul_div, div_one, NNReal.coe_natCast]
    exact (le_div_iff₀ hT).1 ht

/-- A path is continuous at a time without a jump. -/
theorem quiet_time (x : S12.SidePath) (a : Fin 2) {t : ℝ≥0} (h : P1923.leap x a t = 0) : ContinuousAt (fun r => x r a) t := by
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  have h1 : Tendsto (fun r => x r a) (𝓝[<] t) (𝓝 (x t a)) := by
    have h2 : Tendsto (fun r => x r a) (𝓝[<] t) (𝓝 (Function.leftLim (fun r => x r) t a)) := (hc.tendsto _).comp (P1790.left_tendsto x t)
    have h3 : x t a = Function.leftLim (fun r => x r) t a := by
      rw [← P1956.coord_left]; unfold P1923.leap at h; linarith
    rwa [← h3] at h2
  have h4 : Tendsto (fun r => x r a) (𝓝[>] t) (𝓝 (x t a)) := (hc.tendsto _).comp (x.cadlag.1 t)
  rw [continuousAt_iff_continuous_left'_right']
  exact ⟨h1, h4⟩

theorem runMin_continuous (c : FiniteChartCode) (s : ChartScales) (i : ℕ) (a : Fin 2) (hd : 0 < s.2.1 i)
    (h : ∀ t : ℝ≥0, (t : ℝ) = s.2.1 i → P1923.leap (s.2.2 i) a t = 0) : ContinuousAt (fun s' : ChartScales => runMin s' i a) s := by
  set x := s.2.2 i with hx
  set d := s.2.1 i with hdd
  let dn : ℝ≥0 := ⟨d, hd.le⟩
  have hq := quiet_time x a (t := dn) (h dn rfl)
  rw [Metric.continuousAt_iff']
  intro ε₀ hε₀
  let ε := ε₀ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hq⟩ := Metric.continuousAt_iff.1 hq ε hε
  have hq : ∀ τ : ℝ≥0, |(τ : ℝ) - d| < ρ → |x τ a - x dn a| < ε := fun τ hτ => by
    have := hq (x := τ) (by rw [NNReal.dist_eq]; exact hτ)
    rwa [Real.dist_eq] at this
  let K : ℝ≥0 := Real.toNNReal (d + ρ)
  set η := min (min (ρ / 4) (d / 4)) ε with hη
  have hη0 : 0 < η := by positivity
  have m1 : η ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : η ≤ d / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : η ≤ ε := min_le_right _ _
  have c2 : Tendsto (fun s' : ChartScales => s'.2.1 i) (𝓝 s) (𝓝 d) := ((continuous_apply i).comp continuous_snd.fst).tendsto s
  have c3 : Tendsto (fun s' : ChartScales => s'.2.2 i) (𝓝 s) (𝓝 x) := ((continuous_apply i).comp continuous_snd.snd).tendsto s
  have bx : BddBelow ((fun t : ℝ≥0 => x t a) '' {t | (t : ℝ) ≤ d}) := by
    obtain ⟨M, hM⟩ := (isBounded_image_of_isCadlag_of_isCompact x.cadlag (isCompact_Icc (a := (0:ℝ≥0)) (b := dn))).exists_norm_le
    refine ⟨-M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.1 ((PiLp.norm_apply_le (x t) a).trans (hM _ ⟨t, ⟨zero_le, ht⟩, rfl⟩))).1
  filter_upwards [c2 (Metric.ball_mem_nhds _ hη0), c3 (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 (tendsto_id (x := 𝓝 x)) η hη0 K)] with s' g1 g2
  obtain ⟨l, l1, l2⟩ := g2
  set z := s'.2.2 i
  set d' := s'.2.1 i
  have g1 : |d' - d| < η := g1
  have g1 := abs_lt.1 g1
  have near : ∀ τ ≤ K, |z (l τ) a - x τ a| ≤ ε := fun τ hτ => by
    have h1 := l2 τ hτ
    rw [dist_eq_norm] at h1
    exact ((PiLp.norm_apply_le (z (l τ) - x τ) a).trans h1).trans m3
  have hK : ∀ τ : ℝ≥0, (τ : ℝ) ≤ d + ρ → τ ≤ K := fun τ hτ => NNReal.coe_le_coe.1 (hτ.trans (Real.le_coe_toNNReal _))
  have lowx : ∀ τ : ℝ≥0, (τ : ℝ) ≤ d → runMin s i a ≤ x τ a := fun τ hτ => csInf_le bx ⟨τ, hτ, rfl⟩
  have b1 : ∀ t : ℝ≥0, (t : ℝ) ≤ d' → runMin s i a - 2 * ε ≤ z t a := by
    intro t ht
    obtain ⟨τ, rfl⟩ := l.surjective t
    have h1 := abs_le.1 (l1 τ)
    have h2 := abs_le.1 (near τ (hK τ (by linarith)))
    rcases le_total (τ : ℝ) d with h3 | h3
    · linarith [lowx τ h3]
    · have h4 := abs_lt.1 (hq τ (by rw [abs_of_nonneg (by linarith)]; linarith))
      linarith [lowx dn le_rfl]
  have bz : BddBelow ((fun t : ℝ≥0 => z t a) '' {t | (t : ℝ) ≤ d'}) := ⟨runMin s i a - 2 * ε, by rintro _ ⟨t, ht, rfl⟩; exact b1 t ht⟩
  have lowz : ∀ t : ℝ≥0, (t : ℝ) ≤ d' → runMin s' i a ≤ z t a := fun t ht => csInf_le bz ⟨t, ht, rfl⟩
  have hd' : 0 ≤ d' := by linarith
  have k1 : runMin s i a - 2 * ε ≤ runMin s' i a := le_csInf ⟨_, 0, by simpa using hd', rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact b1 t ht)
  have k2 : runMin s' i a - 3 * ε ≤ runMin s i a := by
    refine le_csInf ⟨_, 0, by simpa using hd.le, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ : (τ : ℝ) ≤ d := hτ
    change _ ≤ x τ a
    by_cases h3 : (l τ : ℝ) ≤ d'
    · linarith [lowz _ h3, (abs_le.1 (near τ (hK τ (by linarith)))).2]
    · obtain ⟨τ', hτ'⟩ := l.surjective ⟨d', hd'⟩
      have h4 : (l τ' : ℝ) = d' := by rw [hτ']; rfl
      have h5 : τ' < τ := l.lt_iff_lt.1 (NNReal.coe_lt_coe.1 (by rw [h4]; exact not_le.1 h3))
      have h5 : (τ' : ℝ) < τ := NNReal.coe_lt_coe.2 h5
      have h6 := abs_le.1 (l1 τ')
      have h7 := abs_lt.1 (hq τ' (by rw [abs_lt]; constructor <;> linarith))
      have h8 := abs_lt.1 (hq τ (by rw [abs_lt]; constructor <;> linarith))
      linarith [lowz (l τ') h4.le, (abs_le.1 (near τ' (hK τ' (by linarith)))).2]
  rw [Real.dist_eq, abs_lt]
  have : ε₀ = 4 * ε := by simp only [ε]; ring
  constructor <;> linarith

end CriticalFK.P1985
