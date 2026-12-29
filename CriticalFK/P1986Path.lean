import CriticalFK.P1957
import CriticalFK.P1893Model

/-! P1986. The least partial sum of a word, in the unit of the scale, tends to the least value of the limit path. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1923 P1893 P1957

/-- Least value of one side of a path up to the time d. -/
def pathMin (w : S12.SidePath) (d : ℝ) (a : Fin 2) : ℝ := sInf ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ d})

theorem eval_close {z w : S12.SidePath} {u t : ℝ≥0} {ε : ℝ} (h : dist (z u) (w t) ≤ ε) (a : Fin 2) : |z u a - w t a| ≤ ε := by
  rw [dist_eq_norm] at h
  rw [← PiLp.sub_apply, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (z u - w t) a).trans h

theorem pathMin_tendsto {W : ℕ → S12.SidePath} {w : S12.SidePath} {d : ℕ → ℝ} {D : ℝ} (hW : Tendsto W atTop (𝓝 w))
    (hd : Tendsto d atTop (𝓝 D)) (hD : 0 < D) (a : Fin 2) (hl : ∀ t : ℝ≥0, (t : ℝ) = D → leap w a t = 0)
    (hb : ∀ j, BddBelow (range fun t => W j t a)) : Tendsto (fun j => pathMin (W j) (d j) a) atTop (𝓝 (pathMin w D a)) := by
  have hT := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hW
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  set D' : ℝ≥0 := Real.toNNReal D with hD'
  have eD : (D' : ℝ) = D := Real.coe_toNNReal _ hD.le
  have hne : ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ D}).Nonempty := ⟨_, 0, by simpa using hD.le, rfl⟩
  have hbw : BddBelow ((fun t : ℝ≥0 => w t a) '' {t | (t : ℝ) ≤ D}) := by
    obtain ⟨j, l, -, h2⟩ := (hT 1 one_pos D').exists
    obtain ⟨B, hB⟩ := hb j
    refine ⟨B - 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h3 := abs_le.1 (eval_close (h2 t (by rw [hD']; exact NNReal.le_toNNReal_of_coe_le ht)) a)
    have h4 := hB ⟨l t, rfl⟩
    dsimp only at h4 ⊢
    linarith [h3.2]
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- a time before D whose value is nearly the least one
  obtain ⟨t₁, h1, h1'⟩ : ∃ t₁ : ℝ≥0, (t₁ : ℝ) < D ∧ w t₁ a < pathMin w D a + ε / 4 := by
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne (show sInf _ < pathMin w D a + ε / 4 by unfold pathMin; linarith)
    rcases lt_or_eq_of_le (show (t : ℝ) ≤ D from ht) with h2 | h2
    · exact ⟨t, h2, h⟩
    have hp : 0 < t := by rw [← NNReal.coe_pos, h2]; exact hD
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
    have h3 := leftLim_eq_of_tendsto ((hcont.tendsto _).comp (P1790.left_tendsto w t))
    have h4 := hl t h2
    unfold leap at h4
    have h5 : Tendsto (fun r => w r a) (𝓝[<] t) (𝓝 (w t a)) := by
      rw [sub_eq_zero.1 h4]
      exact (show Function.leftLim (fun r => w r a) t = _ from h3) ▸ (hcont.tendsto _).comp (P1790.left_tendsto w t)
    obtain ⟨r, h6, h7⟩ := ((h5.eventually_lt_const h).and self_mem_nhdsWithin).exists
    exact ⟨r, by rw [← h2]; exact_mod_cast h7, h6⟩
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
    have hbj : BddBelow ((fun t : ℝ≥0 => W j t a) '' {t | (t : ℝ) ≤ d j}) := (hb j).mono (image_subset_range _ _)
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

/-! Words. -/

/-- Partial sums of one side of a word, as integers. -/
def pz (w : List S08.RawMove) (a : Fin 2) (k : ℕ) : ℤ := ((w.take k).map fun z => if ix z.1 = a then z.2 else 0).sum

/-- Least partial sum of one side. -/
def wl (w : List S08.RawMove) (a : Fin 2) : ℤ := (Finset.range (w.length + 1)).inf' ⟨0, by simp⟩ (pz w a)

theorem wl_le (w : List S08.RawMove) (a : Fin 2) {k : ℕ} (h : k ≤ w.length) : wl w a ≤ pz w a k :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem wl_ex (w : List S08.RawMove) (a : Fin 2) : ∃ k ≤ w.length, wl w a = pz w a k := by
  obtain ⟨k, h1, h2⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (w.length + 1)) ⟨0, by simp⟩ (pz w a)
  exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 h1), h2⟩

theorem pz_big (w : List S08.RawMove) (a : Fin 2) {k : ℕ} (h : w.length ≤ k) : pz w a k = pz w a w.length := by
  simp [pz, List.take_of_length_le h]

theorem part_eq (P : ℝ) (w : List S08.RawMove) (a : Fin 2) (k : ℕ) : part P w a k = (pz w a k : ℝ) / P := rfl

theorem word_min {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) :
    pathMin (stepWordPath P w) ((w.length : ℝ) / F05.peelingTime P) a = (wl w a : ℝ) / P := by
  have hP0 : 0 < P := by linarith
  have hT := P163.clock_pos hP
  have hm := P163.clockMesh_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨k, h1, h2⟩ := wl_ex w a
    refine ⟨(k : ℝ≥0) * P163.clockMesh P, ?_, ?_⟩
    · change (((k : ℝ≥0) * P163.clockMesh P : ℝ≥0) : ℝ) ≤ _
      push_cast
      rw [hmT, mul_one_div, div_le_div_iff_of_pos_right hT]; exact_mod_cast h1
    · dsimp only
      rw [word_apply hP, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast, part_eq, h2]
  · rintro _ ⟨t, -, rfl⟩
    dsimp only
    rw [word_apply hP, part_eq, div_le_div_iff_of_pos_right hP0]
    norm_cast
    rcases le_total ⌊t / P163.clockMesh P⌋₊ w.length with h | h
    · exact wl_le w a h
    · rw [pz_big w a h]; exact wl_le w a le_rfl

theorem word_bdd {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) : BddBelow (range fun t => stepWordPath P w t a) := by
  have hP0 : 0 < P := by linarith
  refine ⟨(wl w a : ℝ) / P, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [word_apply hP, part_eq, div_le_div_iff_of_pos_right hP0]
  norm_cast
  rcases le_total ⌊t / P163.clockMesh P⌋₊ w.length with h | h
  · exact wl_le w a h
  · rw [pz_big w a h]; exact wl_le w a le_rfl

end CriticalFK.P1986
