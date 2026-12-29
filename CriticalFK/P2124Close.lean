import CriticalFK.P2124Child

/-! P2124: **an entry which stands at one jump of a sweep converges**, if the jump is not degenerate. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2124
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales}

theorem Hits.mono {x : PalmSample} {P : ℝ} {m : MosaicMarks} {r} {ε δ : ℝ} {sp : Spot} (h : Hits c x P m r ε sp) (hε : ε ≤ δ) : Hits c x P m r δ sp := by
  obtain ⟨q, d, z, n, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨q, d, z, n, e, h1, h2, h3, h4, h5, h6.trans_le hε, ?_⟩
  split at h7
  · exact h7
  · exact ⟨h7.1, h7.2.1, h7.2.2.1.trans_le hε, h7.2.2.2.trans_le hε⟩

/-- **Convergence of a located entry.** -/
theorem child_converges (h : IsBlockExtraction p F L) (B : BorelReads) {R : EntryRead} {sp : Spot} {g : EntryFrame}
    (hg : PointLimit p c bound s (beforePoint c sp.piece) g) (hL : Located p c bound s R sp)
    (hne : (∃ κ, AlongKeys p c bound s κ) → sp.up = false → sp.land ≠ sp.edge g)
    (hM : (∃ κ, AlongKeys p c bound s κ) → sp.up = false → sp.edge g < sp.land → Margin p c bound s (childFrame (none, 0) g sp)) :
    EntryConverges p c bound s R := by
  by_cases hk : ∃ κ, AlongKeys p c bound s κ
  swap
  · refine ⟨noFrame, fun h => absurd h (by simp [noFrame]), fun ε _ K κ hκ => absurd ⟨κ, hκ⟩ hk⟩
  replace hne := hne hk
  replace hM := hM hk
  obtain ⟨κ, hκ⟩ := hk
  obtain ⟨hg0, ⟨hA, hpool, -⟩, hlim⟩ := hg
  have pos : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 1) := fun N => Nat.one_div_pos_of_nat
  have hP := h.1.1.1
  let T : ℕ → ℕ → Ω × MosaicMarks → Prop := fun N j z =>
    ((∃ v, beforePoint c sp.piece (p.finite j z.1) (p.scale j) z.2 = some v ∧ PointNear (1 / ((N : ℝ) + 1)) (p.scale j) (p.finite j z.1) v g) ∧
      Hits c (p.finite j z.1) (p.scale j) z.2 (R (p.finite j z.1) (p.scale j) z.2) (1 / ((N : ℝ) + 1)) sp) ∧
      c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ P1291.Visits (p.finite j z.1).2.1.2
  have hT : ∀ N, Surely p c bound s (T N) := fun N => ((hlim _ (pos N)).and (hL.near _ (pos N))).and (surely_real h B)
  have hJ : ∀ J : ℕ → ℕ, (∀ n, n ≤ J n) → Tendsto (fun n => p.scale (J n)) atTop atTop := fun J hJ =>
    hP.comp (tendsto_atTop_mono hJ tendsto_id)
  have hδ : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have seq := fun (hup : sp.up = false) (J : ℕ → ℕ) (z : ℕ → Ω × MosaicMarks) (hJ1 : ∀ n, n ≤ J n) (hz : ∀ n, T n (J n) (z n)) =>
    child_seq (key := (none, 0)) (x := fun n => p.finite (J n) (z n).1) (r := fun n => R (p.finite (J n) (z n).1) (p.scale (J n)) (z n).2)
      hg0 hA hL.size hup (hne hup) hδ (hJ J hJ1) fun n => cut_of (hz n).2.2 hL.sweep hup (hz n).1.1 (hz n).1.2
  refine ⟨childFrame (none, 0) g sp, fun _ => ?_, fun ε hε K => ?_⟩
  · by_cases hup : sp.up = true
    · have e : childFrame (none, 0) g sp = ⟨true, true, true, (none, 0), sp.size, [], 0, 1, 0, 1⟩ := by unfold childFrame; rw [ite_eq_left hup]
      rw [e]; exact ⟨hL.size, fun h => by cases h⟩
    rw [Bool.not_eq_true] at hup
    by_cases hl : sp.land ≤ sp.edge g
    · have e : childFrame (none, 0) g sp = ⟨true, true, false, (none, 0), sp.size, [], 0, 1, 0, 1⟩ := by
        unfold childFrame; rw [ite_eq_right (by simp [hup]), ite_eq_left hl]
      rw [e]; exact ⟨hL.size, fun h => by cases h⟩
    choose J hJ1 z hz using fun N => exists_of_surely h hκ (hT N) N
    have hArc := (seq hup J z hJ1 hz).1 (not_le.1 hl)
    have hMar := hM hup (not_le.1 hl)
    have e : childFrame (none, 0) g sp = ⟨true, false, false, (none, 0), sp.size, g.pool, childLo g sp, childHi g sp, childStart g sp, g.slope * g.size / sp.size⟩ := by
      unfold childFrame; rw [ite_eq_right (by simp [hup]), ite_eq_right hl]
    refine ⟨by rw [e]; exact hL.size, fun _ => ⟨hArc, by rw [e]; exact hpool, hMar⟩⟩
  · by_cases hup : sp.up = true
    · have e : childFrame (none, 0) g sp = ⟨true, true, true, (none, 0), sp.size, [], 0, 1, 0, 1⟩ := by unfold childFrame; rw [ite_eq_left hup]
      rw [e]
      refine (hL.near ε hε).mono ?_
      rintro j w ⟨q, d, z, n, a, -, -, -, -, h5, h6, h7⟩
      rw [h5]
      cases hs : a.step with
      | bridge s k => rw [hs] at h7; simp only at h7; rw [hup] at h7; cases h7.1
      | face s r =>
        refine fresh_near hε ?_ rfl rfl ?_ h6
        · simp only [detachedCaller, hs]; rfl
        · simp only [detachedCaller, hs]; rfl
    rw [Bool.not_eq_true] at hup
    refine surely_of_seq hT fun J z hJ1 hz => ?_
    exact ((seq hup J z hJ1 hz).2 ε hε K (fun n => world c (p.finite (J n) (z n).1) (p.scale (J n)) (z n).2) fun _ _ => rfl).exists

end CriticalFK.P2124
