import CriticalFK.P2219Path

/-! P2271, part 7: **the last time below a level.** f: a right-continuous path with left limits on [s,t), E its left limit at t; no left limit before an upward or downward jump is a minimum from the left (`hb`). `gap`: if f stays above h on [σ,t), it stays above a
larger level. `split`: every level h between the infimum and E has a last time ρ: f ρ = h, or f jumps over h at ρ. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Classical
namespace CriticalFK.P2271
open P143 P1676 P1645 P2186

variable {f : ℝ≥0 → ℝ} {s t σ : ℝ≥0} {E h : ℝ}

theorem gap (hf : IsCadlag f) (hσ : σ < t) (hE : Tendsto f (𝓝[<] t) (𝓝 E)) (hh : h < E) (hb : ∀ τ, 0 < τ → τ < t → Function.leftLim f τ ≠ f τ → ¬ BackAt f τ (Function.leftLim f τ))
    (hu : ∀ u, σ ≤ u → u < t → h < f u) : ∃ h', h < h' ∧ h' < E ∧ ∀ u, σ ≤ u → u < t → h' < f u := by
  have t0 : 0 < t := zero_le.trans_lt hσ
  have := leftNeBot t0
  have hE' : Function.leftLim f t = E := leftLim_eq_of_tendsto hE
  have ex : ∃ h', h < h' ∧ ∀ u, σ ≤ u → u < t → h' < f u := by
    by_contra hn
    push Not at hn
    choose! u u1 u2 u3 using hn
    -- a level sequence
    let g : ℕ → ℝ := fun n => h + 1 / ((n : ℝ) + 1)
    have g1 : ∀ n, h < g n := fun n => by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                          simp only [g]; linarith
    have g2 : Tendsto g atTop (𝓝 h) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add h
      rwa [add_zero] at this
    obtain ⟨τ, hτ, φ, p1, p2⟩ := (isCompact_Icc (a := σ) (b := t)).tendsto_subseq (x := fun n => u (g n)) fun n => ⟨u1 _ (g1 n), (u2 _ (g1 n)).le⟩
    have g3 : Tendsto (fun n => g (φ n)) atTop (𝓝 h) := g2.comp p1.tendsto_atTop
    -- limits from both sides
    have left : 0 < τ → (∃ᶠ n in atTop, u (g (φ n)) < τ) → Function.leftLim f τ ≤ h := fun h0 hfr => by
      have := leftNeBot h0
      have hl : Tendsto f (𝓝[<] τ) (𝓝 (Function.leftLim f τ)) := by
        obtain ⟨l, hl⟩ := hf.2 τ
        rwa [leftLim_eq_of_tendsto hl]
      by_contra hc
      obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 hc)
      have e1 := (hl.eventually_const_lt m2)
      rw [eventually_nhdsWithin_iff] at e1
      obtain ⟨n, n1, n2, n3⟩ := (hfr.and_eventually ((p2.eventually e1).and (g3.eventually_lt_const m1))).exists
      exact absurd (u3 _ (g1 (φ n))) (not_le.2 (n3.trans (n2 n1)))
    have right : (∃ᶠ n in atTop, τ ≤ u (g (φ n))) → f τ ≤ h := fun hfr => by
      by_contra hc
      obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 hc)
      have hr : ContinuousWithinAt f (Ici τ) τ := continuousWithinAt_Ioi_iff_Ici.1 (hf.1 τ)
      have e1 := hr.tendsto.eventually_const_lt m2
      rw [eventually_nhdsWithin_iff] at e1
      obtain ⟨n, n1, n2, n3⟩ := (hfr.and_eventually ((p2.eventually e1).and (g3.eventually_lt_const m1))).exists
      exact absurd (u3 _ (g1 (φ n))) (not_le.2 (n3.trans (n2 n1)))
    rcases eq_or_lt_of_le hτ.2 with e | e
    · subst e
      have := left t0 (Eventually.of_forall fun n => u2 _ (g1 (φ n))).frequently
      rw [hE'] at this; linarith
    have hτ' := hu τ hτ.1 e
    rcases frequently_or_distrib.1 (Eventually.of_forall (f := atTop) fun n => lt_or_ge (u (g (φ n))) τ).frequently with hfr | hfr
    · have st : σ < τ := by
        obtain ⟨n, hn⟩ := hfr.exists
        exact (u1 _ (g1 (φ n))).trans_lt hn
      have τ0 : 0 < τ := zero_le.trans_lt st
      have l1 := left τ0 hfr
      refine hb τ τ0 e (by linarith [l1.trans_lt hτ'] |> fun h : Function.leftLim f τ < f τ => h.ne) ⟨σ, st, fun r hr => l1.trans (hu r hr.1.le (hr.2.trans e)).le⟩
    · exact absurd (right hfr) (not_le.2 hτ')
  obtain ⟨h', h1, h2⟩ := ex
  obtain ⟨m, m1, m2⟩ := exists_between (lt_min h1 hh)
  exact ⟨m, m1, m2.trans_le (min_le_right _ _), fun u a b => (m2.trans_le (min_le_left _ _)).trans (h2 u a b)⟩

theorem split (hf : IsCadlag f) (hE : Tendsto f (𝓝[<] t) (𝓝 E)) (hh : h < E) (hs : ∃ u, s ≤ u ∧ u < t ∧ f u < h) :
    ∃ ρ, s ≤ ρ ∧ ρ < t ∧ (∀ u, ρ < u → u < t → h < f u) ∧ (f ρ = h ∨ s < ρ ∧ Function.leftLim f ρ ≤ h ∧ h < f ρ) := by
  set A : Set ℝ≥0 := {u | s ≤ u ∧ u < t ∧ f u ≤ h} with hA
  obtain ⟨u₀, a1, a2, a3⟩ := hs
  have hn : A.Nonempty := ⟨u₀, a1, a2, a3.le⟩
  have hB : BddAbove A := ⟨t, fun u hu => hu.2.1.le⟩
  have t0 : 0 < t := zero_le.trans_lt a2
  obtain ⟨t', t1, t2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' t0).1 (hE.eventually_const_lt hh)
  have ht' : sSup A ≤ t' := csSup_le hn fun u hu => not_lt.1 fun k => absurd (t2 ⟨k, hu.2.1⟩) (not_lt.2 hu.2.2)
  have hρ : sSup A < t := ht'.trans_lt t1
  have sρ : s ≤ sSup A := a1.trans (le_csSup hB ⟨a1, a2, a3.le⟩)
  have up : ∀ u, sSup A < u → u < t → h < f u := fun u h1 h2 => by
    by_contra k
    exact absurd (le_csSup hB ⟨sρ.trans h1.le, h2, not_lt.1 k⟩) (not_le.2 h1)
  refine ⟨sSup A, sρ, hρ, up, ?_⟩
  have ge : h ≤ f (sSup A) := by
    have hr : Tendsto f (𝓝[>] (sSup A)) (𝓝 (f (sSup A))) := hf.1 _
    have : (𝓝[>] (sSup A)).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, hρ⟩
    exact ge_of_tendsto hr (by filter_upwards [Ioo_mem_nhdsGT hρ] with u hu using (up u hu.1 hu.2).le)
  rcases eq_or_lt_of_le ge with e | e
  · exact .inl e.symm
  right
  have hnot : sSup A ∉ A := fun k => absurd k.2.2 (not_le.2 e)
  obtain ⟨u, hu⟩ := hn
  have s1 : u < sSup A := lt_of_le_of_ne (le_csSup hB hu) fun k => hnot (k ▸ hu)
  have ρ0 : 0 < sSup A := zero_le.trans_lt s1
  refine ⟨hu.1.trans_lt s1, ?_, e⟩
  have := leftNeBot ρ0
  have hl : Tendsto f (𝓝[<] (sSup A)) (𝓝 (Function.leftLim f (sSup A))) := by
    obtain ⟨l, hl⟩ := hf.2 (sSup A)
    rwa [leftLim_eq_of_tendsto hl]
  by_contra hc
  obtain ⟨r, r1, r2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ρ0).1 (hl.eventually_const_lt (not_le.1 hc))
  obtain ⟨w, w1, w2⟩ := exists_lt_of_lt_csSup ⟨u, hu⟩ (show r < sSup A from r1)
  exact absurd (r2 ⟨w2, lt_of_le_of_ne (le_csSup hB w1) fun k => hnot (k ▸ w1)⟩) (not_lt.2 w1.2.2)

end CriticalFK.P2271
