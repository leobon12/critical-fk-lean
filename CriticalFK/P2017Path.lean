import CriticalFK.P1986
import CriticalFK.P1925Defs

/-! P2017. The least value of a side up to the end of a sweep, as a function of the scales: near a typical scale it is not taken at the end only, and
where this holds it is a continuous function and the limit of the least partial sums of the words. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1923 P1893 P1957 P1986

theorem path_bdd (w : S12.SidePath) (a : Fin 2) (D : ℝ) : BddBelow ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ D}) := by
  obtain ⟨B, -, hB⟩ := w.exists_bound (Real.toNNReal D)
  refine ⟨-B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h := (PiLp.norm_apply_le (w t) a).trans (hB t (NNReal.le_toNNReal_of_coe_le ht))
  exact (abs_le.1 (by rwa [Real.norm_eq_abs] at h)).1

/-- As `P1986.pathMin_tendsto`: it is enough that the path is not lower at the end than before. -/
theorem pathMin_tendsto_of {W : ℕ → S12.SidePath} {w : S12.SidePath} {d : ℕ → ℝ} {D : ℝ} (hW : Tendsto W atTop (𝓝 w))
    (hd : Tendsto d atTop (𝓝 D)) (hD : 0 < D) (a : Fin 2)
    (hl : ∃ t : ℝ≥0, (t : ℝ) < D ∧ w t a ≤ w (Real.toNNReal D) a)
    : Tendsto (fun j => pathMin (W j) (d j) a) atTop (𝓝 (pathMin w D a)) := by
  have hT := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hW
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  set D' : ℝ≥0 := Real.toNNReal D with hD'
  have eD : (D' : ℝ) = D := Real.coe_toNNReal _ hD.le
  have hne : ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ D}).Nonempty := ⟨_, 0, by simpa using hD.le, rfl⟩
  have hbw : BddBelow ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ D}) := path_bdd w a D
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- a time before D whose value is nearly the least one
  obtain ⟨t₁, h1, h1'⟩ : ∃ t₁ : ℝ≥0, (t₁ : ℝ) < D ∧ w t₁ a < pathMin w D a + ε / 4 := by
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne (show sInf _ < pathMin w D a + ε / 4 by unfold pathMin; linarith)
    rcases lt_or_eq_of_le (show (t : ℝ) ≤ D from ht) with h2 | h2
    · exact ⟨t, h2, h⟩
    obtain ⟨t', h3, h4⟩ := hl
    refine ⟨t', h3, h4.trans_lt ?_⟩
    rwa [show D' = t from NNReal.eq (by rw [eD, h2])]
  -- after D the path stays high for a while
  obtain ⟨δ, hδ, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ D + δ → pathMin w D a - ε / 4 ≤ w t a := by
    have h3 : ContinuousWithinAt (fun r => w r a) (Ioi D') D' :=
      hcont.continuousAt.comp_continuousWithinAt (w.cadlag.isRightContinuous D')
    have h4 : pathMin w D a ≤ w D' a := csInf_le hbw ⟨D', eD.le, rfl⟩
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.1 (h3.eventually_const_lt (show pathMin w D a - ε / 4 < w D' a by linarith))
    refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
    rcases le_or_gt (t : ℝ) D with h6 | h6
    · linarith [csInf_le hbw ⟨t, h6, rfl⟩, show pathMin w D a = sInf _ from rfl]
    · refine (h5 ⟨?_, ?_⟩ : pathMin w D a - ε / 4 < w t a).le
      · rw [Metric.mem_ball, NNReal.dist_eq, eD, abs_of_pos (by linarith)]; linarith
      · rw [mem_Ioi, ← NNReal.coe_lt_coe, eD]; exact h6
  set η := min (ε / 4) (min (δ / 3) ((D - t₁) / 3)) with hη
  have e1 : η ≤ ε / 4 := min_le_left _ _
  have e2 : η ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ (D - t₁) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have key : ∀ᶠ j in atTop, dist (pathMin (W j) (d j) a) (pathMin w D a) < ε := by
    filter_upwards [hT η hη0 (Real.toNNReal (D + δ)), Metric.tendsto_nhds.1 hd η hη0] with j ⟨l, l1, l2⟩ hj
    rw [Real.dist_eq] at hj ⊢
    have hj := abs_lt.1 hj
    have hbj : BddBelow ((fun t : ℝ≥0 => W j t a) '' {t | (t : ℝ) ≤ d j}) := path_bdd _ _ _
    have up : pathMin (W j) (d j) a ≤ w t₁ a + η := by
      have h3 := abs_le.1 (eval_close (l2 t₁ (NNReal.le_toNNReal_of_coe_le (by linarith))) a)
      have h4 := abs_le.1 (l1 t₁)
      refine (csInf_le hbj ⟨l t₁, show ((l t₁ : ℝ≥0) : ℝ) ≤ d j by linarith, rfl⟩).trans ?_
      dsimp only; linarith
    have lo : pathMin w D a - ε / 4 - η ≤ pathMin (W j) (d j) a := by
      refine le_csInf ⟨_, l 0, ?_, rfl⟩ ?_
      · change ((l 0 : ℝ≥0) : ℝ) ≤ d j
        rw [show l 0 = 0 from l.map_bot]
        have := t₁.2
        change (0 : ℝ) ≤ d j
        have h0 : (0 : ℝ) ≤ t₁ := t₁.2
        linarith
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨t, rfl⟩ := l.surjective u
        have hu : ((l t : ℝ≥0) : ℝ) ≤ d j := hu
        have h4 := abs_le.1 (l1 t)
        have h5 : (t : ℝ) ≤ D + δ := by linarith
        have h3 := abs_le.1 (eval_close (l2 t (NNReal.le_toNNReal_of_coe_le h5)) a)
        have h6 := h2 t h5
        dsimp only; linarith
    rw [abs_lt]; constructor <;> linarith
  exact eventually_atTop.1 key |>.imp fun n h j hj => h j hj.le


theorem cont_path (i : ℕ) : Continuous fun s : ChartScales => s.2.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
theorem cont_time (i : ℕ) : Continuous fun s : ChartScales => s.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
theorem cont_first (i : ℕ) : Continuous fun s : ChartScales => s.1 i := (continuous_apply i).comp continuous_fst

/-- The value at the end of the time follows the scales, where the limit path is continuous. -/
theorem end_tendsto {W : ℕ → S12.SidePath} {w : S12.SidePath} {d : ℕ → ℝ} {D : ℝ} (hW : Tendsto W atTop (𝓝 w))
    (hd : Tendsto d atTop (𝓝 D)) (hD : 0 < D) (a : Fin 2) (hl : ∀ t : ℝ≥0, (t : ℝ) = D → leap w a t = 0) :
    Tendsto (fun j => W j (Real.toNNReal (d j)) a) atTop (𝓝 (w (Real.toNNReal D) a)) := by
  have hT := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hW
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  set D' : ℝ≥0 := Real.toNNReal D with hD'
  have eD : (D' : ℝ) = D := Real.coe_toNNReal _ hD.le
  have hp : 0 < D' := by rw [← NNReal.coe_pos, eD]; exact hD
  have hc : ContinuousAt (fun r => w r a) D' := by
    have : (𝓝[<] D').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
    have h3 := leftLim_eq_of_tendsto ((hcont.tendsto _).comp (P1790.left_tendsto w D'))
    have h4 := hl D' eD
    unfold leap at h4
    have h5 : Tendsto (fun r => w r a) (𝓝[<] D') (𝓝 (w D' a)) := by
      rw [sub_eq_zero.1 h4]
      exact (show Function.leftLim (fun r => w r a) D' = _ from h3) ▸ (hcont.tendsto _).comp (P1790.left_tendsto w D')
    have h6 : ContinuousWithinAt (fun r => w r a) (Ioi D') D' := hcont.continuousAt.comp_continuousWithinAt (w.cadlag.isRightContinuous D')
    exact continuousAt_iff_continuous_left'_right'.2 ⟨h5, h6⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  set η := min (ε / 4) (min (δ / 3) 1) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have e1 : η ≤ ε / 4 := min_le_left _ _
  have e2 : η ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hT η hη0 (Real.toNNReal (D + 3)), Metric.tendsto_nhds.1 hd η hη0, hd.eventually (lt_mem_nhds hD)] with j ⟨l, l1, l2⟩ hj hj0
  rw [Real.dist_eq] at hj
  have hj := abs_lt.1 hj
  obtain ⟨u, hu⟩ := l.surjective (Real.toNNReal (d j))
  have h2 := abs_le.1 (l1 u)
  have h3 : ((l u : ℝ≥0) : ℝ) = d j := by rw [hu, Real.coe_toNNReal _ hj0.le]
  have h4 := abs_le.1 (eval_close (l2 u (NNReal.le_toNNReal_of_coe_le (by linarith))) a)
  have h5 := h1 (x := u) (by rw [NNReal.dist_eq, eD, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq] at h5 ⊢
  have h5 := abs_lt.1 h5
  rw [← hu, abs_lt]
  constructor <;> linarith

/-- The time is positive and the path is not lower at the end than before. -/
def Calm (s : ChartScales) (i : ℕ) (a : Fin 2) : Prop :=
  0 < s.2.1 i ∧ ∃ t : ℝ≥0, (t : ℝ) < s.2.1 i ∧ s.2.2 i t a ≤ s.2.2 i (Real.toNNReal (s.2.1 i)) a

/-- **`Calm` is an open condition** at a scale where the end is above the least value and is no jump. -/
theorem calm_open {s : ChartScales} {i : ℕ} {a : Fin 2} (h0 : 0 < s.2.1 i) (hl : ∀ t : ℝ≥0, (t : ℝ) = s.2.1 i → leap (s.2.2 i) a t = 0)
    (hlt : runMin s i a < s.2.2 i (Real.toNNReal (s.2.1 i)) a) : ∀ᶠ s' in 𝓝 s, Calm s' i a := by
  rw [eventually_iff_seq_eventually]
  intro z hz
  have hW := ((cont_path i).tendsto s).comp hz
  have hd := ((cont_time i).tendsto s).comp hz
  have he := end_tendsto hW hd h0 a hl
  obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (⟨_, 0, by simpa using h0.le, rfl⟩ :
    ((fun t : ℝ≥0 => s.2.2 i t a) '' {t | (t : ℝ) ≤ s.2.1 i}).Nonempty) hlt
  have ht : (t : ℝ) ≤ s.2.1 i := ht
  have h2 : (t : ℝ) < s.2.1 i := by
    refine lt_of_le_of_ne ht fun h => ?_
    have : Real.toNNReal (s.2.1 i) = t := NNReal.eq (by rw [Real.coe_toNNReal _ h0.le, h])
    rw [this] at h1; exact lt_irrefl _ h1
  dsimp only at h1
  set g := s.2.2 i (Real.toNNReal (s.2.1 i)) a - s.2.2 i t a with hg
  have hg0 : 0 < g := sub_pos.2 h1
  set η := min (g / 3) ((s.2.1 i - t) / 3) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have e1 : η ≤ g / 3 := min_le_left _ _
  have e2 : η ≤ (s.2.1 i - t) / 3 := min_le_right _ _
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hW η hη0 t, Metric.tendsto_nhds.1 hd η hη0, Metric.tendsto_nhds.1 he η hη0,
    hd.eventually (lt_mem_nhds h0)] with j ⟨l, l1, l2⟩ h3 h4 h5
  rw [Real.dist_eq] at h3 h4
  simp only [Function.comp_apply] at h3 h4 h5 l2
  have h3 := abs_lt.1 h3
  have h4 := abs_lt.1 h4
  have h6 := abs_le.1 (l1 t)
  have h7 := abs_le.1 (eval_close (l2 t le_rfl) a)
  exact ⟨h5, l t, by linarith, by linarith⟩

/-- **The least value is continuous** where `Calm` holds. -/
theorem runMin_cont {s : ChartScales} {i : ℕ} {a : Fin 2} (h : Calm s i a) : ContinuousAt (fun s' => runMin s' i a) s :=
  tendsto_of_seq_tendsto fun _ hz => pathMin_tendsto_of (((cont_path i).tendsto s).comp hz) (((cont_time i).tendsto s).comp hz) h.1 a h.2

end CriticalFK.P2017
