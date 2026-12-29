import CriticalFK.S18StatementsInterfaces

/-! P377: the first-hit charge on the two sides of a visit to the hole. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P377

/-- An initial piece of a curve, run over the whole unit interval. -/
def initial {O : Window} (p : C(unitInterval, O)) (τ : unitInterval) : C(unitInterval, O) :=
  ⟨fun t => p (τ * t), p.continuous.comp (continuous_const.mul continuous_id)⟩

lemma initial_length {O : Window} (d : P02.Distance O) (p : C(unitInterval, O))
    (τ : unitInterval) : P02.curveLength d (initial p τ) ≤ P02.curveLength d p := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  let s : ℕ → unitInterval := fun i => if i ≤ n then τ * t i else 1
  have hs : Monotone s := by
    intro i j hij
    by_cases hj : j ≤ n
    · simp only [s, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact mul_le_mul_right (ht hij) τ
    · simp only [s, ite_eq_right hj]
      exact unitInterval.le_one'
  have hs0 : s 0 = 0 := by simp [s, h0]
  have hs1 : s (n + 1) = 1 := by simp [s]
  refine le_trans ?_ (le_iSup_of_le (n + 1) <| le_iSup_of_le s <| le_iSup_of_le hs <|
    le_iSup_of_le hs0 <| le_iSup_of_le hs1 le_rfl)
  rw [Finset.sum_range_succ]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) le_self_add
  have hi := Finset.mem_range.1 hi
  simp only [s, ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
  rfl

/-- The first time in `[a, b]` at which a continuous function falls to the level `r`. -/
lemma first_hit {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ} (hab : a ≤ b)
    (ha : r < f a) (hb : f b ≤ r) :
    ∃ τ ∈ Icc a b, f τ = r ∧ ∀ s ∈ Ico a τ, r < f s := by
  let S := Icc a b ∩ {t | f t ≤ r}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨τ, ⟨hτ, hτr⟩, hmin⟩ := hS.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hbefore : ∀ s ∈ Ico a τ, r < f s := fun s hs =>
    not_le.1 fun h => (not_le.2 hs.2) (hmin ⟨⟨hs.1, hs.2.le.trans hτ.2⟩, h⟩)
  refine ⟨τ, hτ, ?_, hbefore⟩
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc' hτ.1 hf.continuousOn ⟨hτr, ha.le⟩
  rcases hs.2.eq_or_lt with h | h
  · exact h ▸ hsr
  · exact absurd hsr (hbefore s ⟨hs.1, h⟩).ne'

/-- Near-minimizers of the first-hit cost can be stopped at their first hit. -/
lemma near_minimizer {O : Window} (d : P02.Distance O) (V : Set O) (center : ℂ) (r : ℝ) (p : O)
    (hp : r < dist p.1 center)
    (hfin : (⨅ z ∈ {z : O | dist z.1 center = r}, P02.internalDistance d V p z) < ∞)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ η : C(unitInterval, O), η 0 = p ∧ η 1 ∈ {z : O | dist z.1 center = r} ∧ range η ⊆ V ∧
      (∀ t : unitInterval, t < 1 → r < dist (η t).1 center) ∧
      P02.curveLength d η <
        (⨅ z ∈ {z : O | dist z.1 center = r}, P02.internalDistance d V p z) + ε := by
  have h := ENNReal.lt_add_right hfin.ne (ENNReal.coe_ne_zero.2 hε.ne')
  generalize (⨅ z ∈ {z : O | dist z.1 center = r}, P02.internalDistance d V p z) + (ε : ℝ≥0∞) = M
    at h ⊢
  simp only [P02.internalDistance, iInf_lt_iff] at h
  obtain ⟨z, hz, q, h0, h1, hq, hl⟩ := h
  let f : ℝ → ℝ := fun t => dist (q (projIcc 0 1 zero_le_one t)).1 center
  have hf : Continuous f :=
    (continuous_subtype_val.comp (q.continuous.comp continuous_projIcc)).dist continuous_const
  have hfv (t : unitInterval) : f t = dist (q t).1 center := by simp [f]
  obtain ⟨τ, hτ, hτr, hb⟩ := first_hit hf zero_le_one
    (by simpa using (hfv 0).trans_gt (by rw [h0]; exact hp))
    (by simpa using ((hfv 1).trans (by rw [h1]; exact hz)).le)
  let σ : unitInterval := ⟨τ, hτ⟩
  have hσ : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => ?_
    have h2 := hfv 0
    rw [h0, Set.Icc.coe_zero, h, hτr] at h2
    exact hp.ne h2
  refine ⟨initial q σ, ?_, ?_, ?_, ?_, (initial_length d q σ).trans_lt hl⟩
  · change q (σ * 0) = p
    rw [mul_zero, h0]
  · change dist (q (σ * 1)).1 center = r
    rw [mul_one, ← hfv]
    exact hτr
  · rintro _ ⟨t, rfl⟩
    exact hq _
  · intro t ht
    change r < dist (q (σ * t)).1 center
    rw [← hfv]
    refine hb _ ⟨(σ * t).2.1, ?_⟩
    change τ * (t : ℝ) < τ
    have : (t : ℝ) < 1 := ht
    nlinarith

theorem E9_7_geometric_of : S18.E9_7_geometric := by
  intro O d V center r ρ a w L p₀ p₁ γ _ _ hρr ha hw hp₀ hp₁ hγ hhit hcross circle l₀ l₁
  obtain ⟨-, hγ0, hγL, -, -, -, hdist, -⟩ := hγ
  obtain ⟨t, ht, htρ⟩ := hhit
  have hc : Continuous fun s : ℝ => dist (γ s).1 center :=
    (continuous_subtype_val.comp γ.continuous).dist continuous_const
  obtain ⟨s₀, hs₀, hs₀r, -⟩ := first_hit hc ht.1 (by simpa only [hγ0] using hp₀)
    (htρ.trans hρr.le)
  obtain ⟨u, hu, hur, -⟩ := first_hit (f := fun s => dist (γ (L - s)).1 center)
    (hc.comp (continuous_const.sub continuous_id)) (a := 0) (b := L - t) (r := r)
    (by linarith [ht.2]) (by simpa only [sub_zero, hγL] using hp₁)
    (by simpa only [sub_sub_cancel] using htρ.trans hρr.le)
  have hLI : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ht.1.trans ht.2⟩
  have hLL : L ∈ Icc 0 L := ⟨ht.1.trans ht.2, le_rfl⟩
  have hsI : s₀ ∈ Icc 0 L := ⟨hs₀.1, hs₀.2.trans ht.2⟩
  have huI : L - u ∈ Icc 0 L := ⟨by linarith [hu.2, ht.1], by linarith [hu.1]⟩
  have h0 : l₀ ≤ ENNReal.ofReal s₀ := by
    refine (iInf₂_le (γ s₀) hs₀r).trans (le_of_eq ?_)
    rw [← hγ0, hdist 0 hLI s₀ hsI, zero_sub, abs_neg, abs_of_nonneg hs₀.1]
  have h1 : l₁ ≤ ENNReal.ofReal u := by
    refine (iInf₂_le (γ (L - u)) hur).trans (le_of_eq ?_)
    rw [← hγL, hdist L hLL _ huI, sub_sub_cancel, abs_of_nonneg hu.1]
  have haw : 0 < a * w := mul_pos ha hw
  have c0 : a * w ≤ t - s₀ := by
    have h := hcross (γ s₀) (γ t) hs₀r htρ
    rw [hdist s₀ hsI t ht, abs_sub_comm, abs_of_nonneg (by linarith [hs₀.2])] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hs₀.2])).1 h
  have c1 : a * w ≤ L - u - t := by
    have h := hcross (γ (L - u)) (γ t) hur htρ
    rw [hdist _ huI t ht, abs_of_nonneg (by linarith [hu.2])] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hu.2])).1 h
  have f0 : l₀ < ∞ := h0.trans_lt ENNReal.ofReal_lt_top
  have f1 : l₁ < ∞ := h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨f0, f1, ?_, ?_⟩
  · refine (add_le_add (add_le_add h0 h1) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add hs₀.1 hu.1, ← ENNReal.ofReal_add (add_nonneg hs₀.1 hu.1)
      (by nlinarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rintro ε hε p (rfl | rfl)
    · exact near_minimizer d V center r _ hp₀ f0 ε hε
    · exact near_minimizer d V center r _ hp₁ f1 ε hε

end CriticalFK.P377
