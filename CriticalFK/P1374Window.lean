import CriticalFK.P1374Follow

/-! P1374: the two ends of a window of steps, and short runs next to a time of the limit path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- An end of a window: a neutral time, or the step at a jump of the limit, or the step after it. -/
def End (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (t : ℝ≥0) : Prop :=
  (G (path v) t = 0 ∧ ∀ j, f j = ⌊F05.peelingTime (p.scale j) * t⌋₊) ∨
    (G (path v) t ≠ 0 ∧ ∃ I c, c ≤ 1 ∧ At p ω a v I t ∧ ∀ᶠ j in atTop, f j = I j + c)

theorem at_tendsto (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {I τ} (h : At p ω a v I τ) :
    Tendsto (fun j => (I j : ℝ) / T p j) atTop (𝓝 τ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.near g hv (half_pos hε)] with j hj
  rw [Real.dist_eq]
  exact hj.trans_lt (by linarith)

theorem End.tendsto (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f t} (h : End p ω a v f t) :
    Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 t) := by
  have hT := T_atTop g.scale
  rcases h with ⟨-, h⟩ | ⟨-, I, c, -, h1, h2⟩
  · have h3 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (t:ℝ)) t.coe_nonneg).comp hT
    refine h3.congr fun j => ?_
    simp only [Function.comp, h j]
    rw [mul_comm]
  · have h3 := (at_tendsto g hv h1).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop hT)
    rw [add_zero] at h3
    refine h3.congr' (h2.mono fun j hj => ?_)
    simp only [hj, Nat.cast_add, add_div]

/-- Steps with separated limits are ordered. -/
theorem lt_ev {l : Filter ℕ} {J : ℕ → ℕ} (g : Base p ω) (hJ : Tendsto J l atTop) {f h : ℕ → ℕ} {s t : ℝ}
    (h1 : Tendsto (fun N => (f N : ℝ) / T p (J N)) l (𝓝 s)) (h2 : Tendsto (fun N => (h N : ℝ) / T p (J N)) l (𝓝 t))
    (hst : s < t) : ∀ᶠ N in l, f N < h N := by
  filter_upwards [h1.eventually_lt h2 hst, hJ.eventually ((T_atTop g.scale).eventually_gt_atTop 0)] with N h3 h4
  exact_mod_cast (div_lt_div_iff_of_pos_right h4).1 h3

/-- The step at a jump, if it is in the window infinitely often, is in it from some size on. -/
theorem stays (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f h : ℕ → ℕ} {s t θ : ℝ≥0}
    (hf : End p ω a v f s) (hh : End p ω a v h t) {I : ℕ → ℕ} (hθ : G (path v) θ ≠ 0) (hI : At p ω a v I θ)
    (hs : s ≤ θ) (ht : θ ≤ t) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ} (hJ : Tendsto J l atTop)
    (hin : ∀ᶠ N in l, f (J N) ≤ I (J N) ∧ I (J N) < h (J N)) : ∀ᶠ j in atTop, f j ≤ I j ∧ I j < h j := by
  refine Eventually.and ?_ ?_
  · rcases hs.eq_or_lt with rfl | hlt
    · obtain ⟨-, I', c, hc, h1, h2⟩ := hf.resolve_left fun h => hθ h.1
      have h3 := h1.same g hv hI
      obtain ⟨N, h4, h5, h6⟩ := (hin.and (hJ.eventually (h2.and h3))).exists
      filter_upwards [h2, h3] with j h7 h8
      omega
    · exact (lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 hlt)).mono fun j h => h.le
  · rcases ht.eq_or_lt with rfl | hlt
    · obtain ⟨-, I', c, hc, h1, h2⟩ := hh.resolve_left fun h => hθ h.1
      have h3 := h1.same g hv hI
      obtain ⟨N, h4, h5, h6⟩ := (hin.and (hJ.eventually (h2.and h3))).exists
      filter_upwards [h2, h3] with j h7 h8
      omega
    · exact lt_ev g tendsto_id (at_tendsto g hv hI) (hh.tendsto g hv) (NNReal.coe_lt_coe.2 hlt)

/-- **Room in the window** on the side of the steps `i`, away from the step at a jump. -/
theorem room (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f h : ℕ → ℕ} {s t θ : ℝ≥0}
    (hf : End p ω a v f s) (hh : End p ω a v h t) (hs : s ≤ θ) (ht : θ ≤ t) {V : Ultrafilter ℕ} {J i : ℕ → ℕ}
    (hJ : Tendsto J V atTop) (hin : ∀ᶠ N in (V : Filter ℕ), f (J N) ≤ i N ∧ i N < h (J N)) {I : ℕ → ℕ}
    (hI : G (path v) θ ≠ 0 → At p ω a v I θ)
    (hne : ∀ᶠ N in (V : Filter ℕ), ¬ (G (path v) θ ≠ 0 ∧ i N = I (J N))) :
    (s < θ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → i N < I (J N)) ∨
      (θ < t ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → I (J N) < i N) := by
  by_cases h0 : G (path v) θ = 0
  · rcases hs.lt_or_eq with h1 | rfl
    · exact Or.inl ⟨h1, Eventually.of_forall fun N h => absurd h0 h⟩
    rcases ht.lt_or_eq with h1 | rfl
    · exact Or.inr ⟨h1, Eventually.of_forall fun N h => absurd h0 h⟩
    exfalso
    obtain ⟨-, h2⟩ := hf.resolve_right fun h => h.1 h0
    obtain ⟨-, h3⟩ := hh.resolve_right fun h => h.1 h0
    obtain ⟨N, h4, h5⟩ := hin.exists
    rw [h2] at h4; rw [h3] at h5; omega
  · have hA := hI h0
    have h1 : ∀ᶠ N in (V : Filter ℕ), i N < I (J N) ∨ I (J N) < i N :=
      hne.mono fun N h => lt_or_gt_of_ne fun h' => h ⟨h0, h'⟩
    rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
    · refine Or.inl ⟨hs.lt_of_ne ?_, h1.mono fun N h _ => h⟩
      rintro rfl
      obtain ⟨-, I', c, hc, h2, h3⟩ := hf.resolve_left fun h => h0 h.1
      obtain ⟨N, h4, h5, h6, h7⟩ := (h1.and (hin.and (hJ.eventually (h3.and (h2.same g hv hA))))).exists
      omega
    · refine Or.inr ⟨ht.lt_of_ne ?_, h1.mono fun N h _ => h⟩
      rintro rfl
      obtain ⟨-, I', c, hc, h2, h3⟩ := hh.resolve_left fun h => h0 h.1
      obtain ⟨N, h4, h5, h6, h7⟩ := (h1.and (hin.and (hJ.eventually (h3.and (h2.same g hv hA))))).exists
      omega

/-- **A short run without the jump at `θ` is small.** -/
theorem run_small (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hM : SweepMesh p ω) {ε : ℝ} (hε : 0 < ε) (θ : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ≥0, |(σ : ℝ) - θ| < δ → ∀ (l : Filter ℕ) (J i k I : ℕ → ℕ), Tendsto J l atTop →
      Tendsto (fun N => (i N : ℝ) / T p (J N)) l (𝓝 θ) → Tendsto (fun N => (k N : ℝ) / T p (J N)) l (𝓝 σ) →
      (G (path v) θ ≠ 0 → At p ω a v I θ) →
      (∀ᶠ N in l, G (path v) θ ≠ 0 → max (i N) (k N) < I (J N) ∨ I (J N) < min (i N) (k N)) →
      ∀ᶠ N in l, Small ε (p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (min (i N) (k N)) (max (i N) (k N) + 1)) := by
  obtain ⟨s, hs, hsm⟩ := hM a ε hε
  obtain ⟨δ, hδ, hiso⟩ := isolate v θ (half_pos hs)
  refine ⟨min (δ / 2) (s / 4), by positivity, fun σ hσ l J i k I hJ hi hk hI hav => ?_⟩
  have m1 := min_le_left (δ / 2) (s / 4)
  have m2 := min_le_right (δ / 2) (s / 4)
  have hT := T_atTop g.scale
  have hr : 0 < min (δ / 2) (s / 4) := by positivity
  filter_upwards [hJ.eventually hsm, hJ.eventually (big_near g hv hs hδ hiso hI), hav,
    hJ.eventually (hT.eventually_gt_atTop 0), Metric.tendsto_nhds.1 hi _ hr, Metric.tendsto_nhds.1 hk _ hr,
    hJ.eventually (((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT).eventually_lt_const (show 0 < s / 4 by positivity))]
    with N h1 h2 h3 h4 h5 h6 h7
  rw [Real.dist_eq] at h5 h6
  rw [abs_lt] at h5 h6 hσ
  refine h1 _ _ ?_ fun i' e hi1 hi2 he => ?_
  · have key : ((max (i N) (k N) + 1 : ℕ) : ℝ) - (min (i N) (k N) : ℕ) ≤ (s / T p (J N) * T p (J N)) * T p (J N) := by
      rw [div_mul_cancel₀ _ h4.ne']
      rw [← div_le_iff₀ h4, Nat.cast_add, Nat.cast_one, sub_div, add_div]
      rcases le_total (i N) (k N) with h | h
      · rw [max_eq_right h, min_eq_left h]; linarith
      · rw [max_eq_left h, min_eq_right h]; linarith
    rwa [div_mul_cancel₀ _ h4.ne'] at key
  · by_contra hc
    have hb : |(i' : ℝ) / F05.peelingTime (p.scale (J N)) - θ| ≤ δ := by
      have a1 : ((min (i N) (k N) : ℕ) : ℝ) / T p (J N) ≤ (i' : ℝ) / T p (J N) := by gcongr
      have a2 : (i' : ℝ) / T p (J N) ≤ ((max (i N) (k N) : ℕ) : ℝ) / T p (J N) := by gcongr; omega
      change |(i' : ℝ) / T p (J N) - θ| ≤ δ
      rw [abs_le]
      rcases le_total (i N) (k N) with h | h
      · rw [max_eq_right h] at a2; rw [min_eq_left h] at a1; constructor <;> linarith
      · rw [max_eq_left h] at a2; rw [min_eq_right h] at a1; constructor <;> linarith
    obtain ⟨b1, b2⟩ := h2 i' e he hb (not_le.1 hc)
    rcases h3 b1 with h | h <;> omega

end CriticalFK.P1374
#print axioms CriticalFK.P1374.room
#print axioms CriticalFK.P1374.run_small
#print axioms CriticalFK.P1374.stays
