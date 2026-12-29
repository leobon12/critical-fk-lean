import CriticalFK.P1229Alike
import CriticalFK.P191Couple

/-! P1229: `P909.Gap4`, one coupling for each pair (perimeter, window) with the fans of a `Master`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1229
open S48 P658 P908 P909

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def ep (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
theorem ep_pos (l : ℕ) : 0 < ep l := by unfold ep; positivity

theorem prob (k : ℕ) : IsProbabilityMeasure (fanLaw k) := P910.fan_prob k

theorem valid_ratio {c : ℕ × Window} (h : Fit c.1 c.2) : Valid (ratio c) := by
  obtain ⟨k, w⟩ := c
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  cases w with
  | none => intro h; exact absurd h (by simp [ratio])
  | some p =>
    intro _
    obtain ⟨g1, g2, -⟩ := h2 p rfl
    refine ⟨by simp only [ratio]; positivity, ?_, ?_⟩
    · simp only [ratio]; exact div_lt_div_of_pos_right (by exact_mod_cast g1) hk
    · simp only [ratio]; exact (div_le_one hk).2 (by exact_mod_cast g2)

theorem fits_of_close {M : Master T} {s : P909.Start} {δ : ℝ} {c : ℕ × Window} (h : Fit c.1 c.2)
    (hs : StartClose δ (toStart s) (toStart (ratio c))) : Fits (M.fan s) δ c.1 c.2 := by
  obtain ⟨k, w⟩ := c
  cases w with
  | none =>
    change toStart s = none
    cases h1 : toStart s with
    | none => rfl
    | some p => rw [h1] at hs; exact hs.elim
  | some q =>
    obtain ⟨g1, g2, -⟩ := h.2 q rfl
    cases h1 : toStart s with
    | none => rw [h1] at hs; exact hs.elim
    | some p =>
      rw [h1] at hs
      refine ⟨g1, g2, p, h1, ?_, ?_⟩
      · rw [abs_sub_comm]; exact hs.1
      · rw [abs_sub_comm]; exact hs.2

/-- A coupling as a function of the noise and one uniform number. -/
theorem kernel_of_coupled {N : Type} [MeasurableSpace N] {μ : Measure N} {k : ℕ} {ε : ℝ} {P : FanInput → N → Prop}
    (h : P191.CoupledUpTo ε (fanLaw k) μ P) :
    ∃ (H : N × I → FanInput) (B : Set (N × I)), Measurable H ∧ MeasurableSet B ∧ (μ.prod volume).map H = fanLaw k ∧
      (μ.prod volume) B ≤ ENNReal.ofReal ε ∧ ∀ y ∉ B, P (H y) y.1 := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := h
  obtain ⟨f, hf, h4⟩ := P191.noise (Q := Q)
  rw [h2] at h4
  have hm : Measurable fun z : N × I => (f z.1 z.2, z.1) := hf.prodMk measurable_fst
  refine ⟨Function.uncurry f, (fun z : N × I => (f z.1 z.2, z.1)) ⁻¹' toMeasurable Q {z | ¬ P z.1 z.2}, hf,
    hm (measurableSet_toMeasurable _ _), ?_, ?_, fun z hz => ?_⟩
  · rw [← h1, ← h4, Measure.map_map measurable_fst hm]; rfl
  · rw [← Measure.map_apply hm (measurableSet_toMeasurable _ _), h4, measure_toMeasurable]; exact h3
  · by_contra hc
    exact hz (subset_toMeasurable Q {z | ¬ P z.1 z.2} hc)

theorem coupled_one {N : Type} [MeasurableSpace N] {μ : Measure N} [IsProbabilityMeasure μ] (k : ℕ) (P : FanInput → N → Prop) :
    P191.CoupledUpTo (ep 0) (fanLaw k) μ P := by
  have := prob k
  refine ⟨(fanLaw k).prod μ, inferInstance, ?_, ?_, prob_le_one.trans (by simp [ep])⟩
  · change ((fanLaw k).prod μ).fst = _; rw [Measure.fst_prod]
  · change ((fanLaw k).prod μ).snd = _; rw [Measure.snd_prod]

/-- Along convergent windows the fans with the FINITE windows are coupled with every precision. -/
theorem coupled_eventually [StandardBorelSpace Ω] {d : ℕ} (hd : AllCoupled T d) {M : Master T} (hM : M.Good) {c : ℕ → ℕ × Window}
    {s : P909.Start} (hs : Valid s) (hc : ∀ n, Fit (c n).1 (c n).2) (hk : Tendsto (fun n => (c n).1) atTop atTop)
    (hw : ∀ ε > 0, ∀ᶠ n in atTop, StartClose ε (toStart s) (toStart (ratio (c n)))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, P191.CoupledUpTo ε (fanLaw (c n).1) M.law (ChildNear (M.fan (ratio (c n))) (c n).2 d ε) := by
  have := hM.1
  have ht : ∀ n, Valid (ratio (c n)) := fun n => valid_ratio (hc n)
  have hfan := hM.2.2.2.1
  obtain ⟨δ, hδ, h1⟩ := hd M.N (M.fan s) (hfan s hs) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
  have h2 : Tendsto (fun n => M.law {ν | ¬ Alike (M.fan s) (M.fan (ratio (c n))) d N ν}) atTop (𝓝 0) :=
    P492.measure_bad_tendsto (fun n => alike_null (hfan s hs) (hfan _ (ht n)) rfl d N)
      ((alike_eventually hM hs ht hw).mono fun ν h => h d N)
  filter_upwards [hk.eventually h1, hw δ hδ, h2.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε))] with n g1 g2 g3
  obtain ⟨Q, q0, q1, q2, q3⟩ := g1 (c n).2 (fits_of_close (hc n) g2)
  refine ⟨Q, q0, q1, q2, ?_⟩
  have hsub : {z : FanInput × M.N | ¬ ChildNear (M.fan (ratio (c n))) (c n).2 d ε z.1 z.2} ⊆
      {z | ¬ FanNear (M.fan s) (c n).2 d (ε / 2) z.1 z.2} ∪ Prod.snd ⁻¹' {ν | ¬ Alike (M.fan s) (M.fan (ratio (c n))) d N ν} := by
    intro z hz
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact hz ((not_not.1 hcon.2 : Alike _ _ d N z.2).near rfl (half_pos hε) (half_le_self hε.le) hN
      (childNear_of_fanNear (not_not.1 hcon.1)))
  have hb : Q (Prod.snd ⁻¹' {ν | ¬ Alike (M.fan s) (M.fan (ratio (c n))) d N ν}) ≤ ENNReal.ofReal (ε / 2) := by
    refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
    rw [q2]; exact g3.le
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add q3 hb
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem childKernel : ChildKernel := by
  intro Ω _ _ T d hd M hM
  have := hM.1
  let A : ℕ × Window → ℕ → Prop := fun c l =>
    P191.CoupledUpTo (ep l) (fanLaw c.1) M.law (ChildNear (M.fan (ratio c)) c.2 d (ep l))
  let L : ℕ × Window → ℕ := fun c => Nat.findGreatest (A c) c.1
  have hA : ∀ c, A c (L c) := fun c => Nat.findGreatest_spec (P := A c) (Nat.zero_le _) (coupled_one _ _)
  choose H B h1 h2 h3 h4 h5 using fun c => kernel_of_coupled (hA c)
  refine ⟨H, B, fun c => ep (L c), fun c => ⟨h1 c, h2 c, h3 c, h4 c, fun _ => h5 c⟩, fun c s hs hc hk hw => ?_⟩
  have hL : Tendsto (fun n => L (c n)) atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [coupled_eventually hd hM hs hc hk hw (ep_pos l), hk.eventually_ge_atTop l] with n hn hln
    exact Nat.le_findGreatest hln hn
  have hδ : Tendsto (fun n => ep (L (c n))) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hL
  refine ⟨hδ, ?_⟩
  filter_upwards [alike_eventually hM hs (fun n => valid_ratio (hc n)) hw] with ν hν ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
  filter_upwards [hν d N, hδ.eventually_lt_const hε] with n g1 g2 x hx
  exact g1.symm.near rfl (ep_pos _) g2.le hN hx

/-- **`P909.Gap4`.** The two named inputs are not needed. -/
theorem Gap4_of : CriticalFK.P909.Gap4 := fun _ _ => childKernel

end CriticalFK.P1229
#print axioms CriticalFK.P1229.Gap4_of
