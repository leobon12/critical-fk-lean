import CriticalFK.P2103Cut

/-! P2103, part 3 (one good sample): if the births with Q are those whose steps are in the piece for infinitely many sizes (`Reads`), an end of the piece with a limit time stands at the end of the spot. Nothing is asked of the other end. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2103
open I01 P1587 P2111 P1153 P1374 P2078 P2080
open P598 (BornAt lifeOf)
open P2036 (nd)
open P1847 (Kid)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The births with Q are those whose steps satisfy P for infinitely many sizes. -/
def Reads (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (P : ℕ → ℕ → Prop) (Q : ℝ≥0 → Prop) : Prop :=
  ∀ i k τ K, BornAt (surfaceInput x ω) a i k τ → Kid x.primary ω a (nd (surfaceInput x ω) a) τ K i → (Q τ ↔ ∃ᶠ j in atTop, P j (K j))

/-- A birth with its step in a time interval. -/
theorem step_in (O : Ok x ω) (a : S12.Address) {P : ℕ → ℕ → Prop} {Q : ℝ≥0 → Prop} (R : Reads x ω a P Q) {u w : ℝ≥0} (h : u < w) (hw : (w : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a)) :
    ∃ (τ : ℝ≥0) (K : ℕ → ℕ), u < τ ∧ τ < w ∧ Tendsto (fun j => (K j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (τ : ℝ)) ∧ (Q τ ↔ ∃ᶠ j in atTop, P j (K j)) := by
  obtain ⟨i, k, τ, h1, h2, h3⟩ := birth O a h hw
  obtain ⟨K, hK⟩ := kid_of O.fit h1
  exact ⟨τ, K, h2, h3, at_tendsto O.fit.sam.fine.base (tree_at O a) hK.1, R i k τ K h1 hK⟩

theorem order (O : Ok x ω) {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (s : ℝ)))
    (hh : Tendsto (fun j => (h j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (t : ℝ))) (hst : s < t) : ∀ᶠ j in atTop, f j < h j :=
  lt_ev O.fit.sam.fine.base tendsto_id hf hh (NNReal.coe_lt_coe.2 hst)

/-- The first end of a window. -/
theorem start_time (O : Ok x ω) {a : S12.Address} {f h : ℕ → ℕ} {s t T : ℝ≥0} (R : Reads x ω a (fun j k => f j ≤ k ∧ k < h j) fun τ => s < τ ∧ τ < t) (hst : s < t)
    (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a)) (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (T : ℝ))) : T = s := by
  rcases lt_trichotomy T s with hT | hT | hT
  · obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R hT ((ENNReal.coe_lt_coe.2 hst).trans ht)
    obtain ⟨τ', K', h1', h2', h3', h4'⟩ := step_in O a R hst ht
    have n1 := not_frequently.1 (mt h4.2 fun h => (h.1.trans h2).false)
    obtain ⟨j, ⟨-, q1⟩, q2, q3, q4⟩ := ((h4'.1 ⟨h1', h2'⟩).and_eventually (n1.and ((order O hf h3 h1).and (order O h3 h3' (h2.trans h1'))))).exists
    exact absurd ⟨q3.le, q4.trans q1⟩ q2
  · exact hT
  · obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R (lt_min hT hst) ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt ht)
    obtain ⟨j, ⟨q1, -⟩, q2⟩ := ((h4.1 ⟨h1, h2.trans_le (min_le_right _ _)⟩).and_eventually (order O h3 hf (h2.trans_le (min_le_left _ _)))).exists
    exact absurd q1 (not_le.2 q2)

/-- The second end of a window. -/
theorem stop_time (O : Ok x ω) {a : S12.Address} {f h : ℕ → ℕ} {s t T : ℝ≥0} (R : Reads x ω a (fun j k => f j ≤ k ∧ k < h j) fun τ => s < τ ∧ τ < t) (hst : s < t)
    (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a)) (hh : Tendsto (fun j => (h j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (T : ℝ))) : T = t := by
  rcases lt_trichotomy T t with hT | hT | hT
  · obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R (max_lt hT hst) ht
    obtain ⟨j, ⟨-, q1⟩, q2⟩ := ((h4.1 ⟨(le_max_right _ _).trans_lt h1, h2⟩).and_eventually (order O hh h3 ((le_max_left _ _).trans_lt h1))).exists
    exact absurd q1 q2.not_gt
  · exact hT
  · obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R (lt_min hT (ENNReal.coe_lt_coe.1 hu)) ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hu')
    obtain ⟨τ', K', h1', h2', h3', h4'⟩ := step_in O a R hst ht
    have n1 := not_frequently.1 (mt h4.2 fun h => (h.2.trans h1).false)
    obtain ⟨j, ⟨q1, -⟩, q2, q3, q4⟩ := ((h4'.1 ⟨h1', h2'⟩).and_eventually (n1.and ((order O h3 hh (h2.trans_le (min_le_left _ _))).and (order O h3' h3 (h2'.trans h1))))).exists
    exact absurd ⟨q1.trans q4.le, q3⟩ q2

/-- The time of a terminal. -/
theorem rest_time (O : Ok x ω) {a : S12.Address} {f : ℕ → ℕ} {s T : ℝ≥0} (R : Reads x ω a (fun j k => f j ≤ k) fun τ => s < τ)
    (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a)) (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (T : ℝ))) : T = s := by
  rcases lt_trichotomy T s with hT | hT | hT
  · obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R hT hs
    exact absurd (h4.2 ((order O hf h3 h1).mono fun j h => h.le).frequently) h2.not_gt
  · exact hT
  · obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    obtain ⟨τ, K, h1, h2, h3, h4⟩ := step_in O a R (lt_min hT (ENNReal.coe_lt_coe.1 hu)) ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hu')
    obtain ⟨j, q1, q2⟩ := ((h4.1 h1).and_eventually (order O h3 hf (h2.trans_le (min_le_left _ _)))).exists
    exact absurd q1 (not_le.2 q2)

/-- The step of a mark has the time of the mark as its limit. -/
theorem mark_time (O : Ok x ω) {q : MosaicRequests} {m : MosaicMarks} {n : S12.Address} {lo hi : ℚ} {k : ℕ} (h : (MosaicTime.mark lo hi k).Interior m) :
    ∃ T : ℝ≥0, (T : ℝ) = mosaicTime m (.mark lo hi k) ∧
      Tendsto (fun j => (requestStep (x.primary.finite j ω) (x.primary.scale j) q m n (.mark lo hi k) : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (T : ℝ)) := by
  refine ⟨⟨mosaicTime m (.mark lo hi k), h.1.trans h.2.2.1.le⟩, rfl, ?_⟩
  refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (h.1.trans h.2.2.1.le)).comp (T_atTop O.fit.sam.fine.base.scale)).congr fun j => ?_
  simp only [Function.comp, requestStep]
  rw [mul_comm]

end CriticalFK.P2103
