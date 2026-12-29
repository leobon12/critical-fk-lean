import CriticalFK.P1697Finite
import CriticalFK.P1693Sweep
import CriticalFK.P1644Steps

/-! P1697: limits of label positions along a run. The position of the target, and of a label which passes to a child, are read from
source, route and the position in the child, up to multiples of the perimeter. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1159 P1163 P560 P594 P1644
open P1693 (osz per_ev per_pos)

/-- Numbers which are nearly multiples of `p` tend to a multiple of the limit of `p`. -/
theorem whole {X p ε : ℕ → ℝ} {A T : ℝ} (hX : Tendsto X atTop (𝓝 A)) (hp : Tendsto p atTop (𝓝 T)) (hT : 0 < T)
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ᶠ n in atTop, ∃ k : ℤ, |X n - k * p n| ≤ ε n) : ∃ k : ℤ, A = k * T := by
  have hm : A / T ∈ range ((↑) : ℤ → ℝ) := by
    rw [← Int.isClosedEmbedding_coe_real.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    have h1 := (hX.div hp hT.ne').eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    have h2 := (hε.div hp hT.ne').eventually_lt_const (show 0 / T < δ / 2 by rw [zero_div]; positivity)
    obtain ⟨n, ⟨k, h3⟩, h4, h5, h6⟩ := (h.and (h1.and (h2.and (hp.eventually_const_lt hT)))).exists
    refine ⟨k, ⟨k, rfl⟩, ?_⟩
    have h7 : |X n / p n - k| < δ / 2 := by
      refine lt_of_le_of_lt ?_ h5
      rw [show X n / p n - k = (X n - k * p n) / p n by field_simp, abs_div, abs_of_pos h6]
      exact div_le_div_of_nonneg_right h3 h6.le
    have h4 : |X n / p n - A / T| < δ / 2 := by simpa [Real.dist_eq] using h4
    rw [Real.dist_eq]
    rw [abs_lt] at *
    constructor <;> linarith [h4.1, h4.2, h7.1, h7.2]
  obtain ⟨k, hk⟩ := hm
  exact ⟨k, by rw [hk]; field_simp⟩

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

abbrev fin (P : ℕ → ℝ) (x : ℕ → PalmSample) (n : ℕ) : S12.PrimaryInput := finitePrimary (x n) (P n) (pairAreaUnit (P n))

theorem label_lim (h : Run c P x m t C) (a : S12.Address) (j : ℕ) :
    Tendsto (fun n => labelAt (fin P x n) a j) atTop (𝓝 (labelAt t a j)) := by
  have hc : Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 j).elim (fun _ => 1) id : ℝ) :=
    continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))
  exact (hc.tendsto _).comp (h.seq.node a)

theorem source_lim (h : Run c P x m t C) (a : S12.Address) : Tendsto (fun n => sourceOf (fin P x n a)) atTop (𝓝 (sourceOf (t a))) := by
  have hc : Continuous sourceOf := continuous_const.sumElim (by fun_prop)
  exact (hc.tendsto _).comp (h.seq.node a)

theorem target_num {x : PalmSample} {d : FanCaller (ST1.representative x.2.1.1.1)} {u : ℕ} (h : d.target x.2.1 = some u) :
    ∃ N, d.targetAt x.2.1 N = some u := by
  unfold FanCaller.target at h
  split_ifs at h with h1
  exact ⟨_, h⟩

/-- From some size on the caller at a has a boundary, a target and labels. -/
theorem caller_ev (h : Run c P x m t C) (a : S12.Address) : ∀ᶠ n in atTop, ∃ d, finiteCaller (x n) a = some d ∧ 0 < d.disk.filling.1 ∧
    d.originalRim ≠ [] ∧ ∃ u, d.target (x n).2.1 = some u := by
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨v, hv, -⟩ := h.fine.good.node a
  have hl : 0 < v.2.2.2.2.1 := by
    have h1 := (h.fine.nice a).good.life_pos
    simp only [niceVal, hv] at h1
    exact h1
  filter_upwards [hF a, (P872.present_ae (p := seqData P x t H) (ω := ()) (g.node a)).2 v hv hl] with n ⟨d, h1, h2⟩ ⟨d', h3, h4⟩
  cases h1.symm.trans h3
  obtain ⟨u, hu⟩ : ∃ u, d.target (x n).2.1 = some u := by
    cases h5 : d.target (x n).2.1 with
    | some u => exact ⟨u, rfl⟩
    | none =>
      have h4 : 0 < (callerTrace (x n).2.1 d).length := h4
      simp [callerTrace, h5] at h4
  obtain ⟨N, hN⟩ := target_num hu
  exact ⟨d, h1, h2, List.ne_nil_of_mem (P964.rim_of_target hN), u, hu⟩

theorem scale_zero (h : Run c P x m t C) (r : ℝ) : Tendsto (fun n => r / P n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.seq.scale

/-- The source of a caller, up to multiples of the perimeter. -/
theorem source_place {x : PalmSample} {n a : S12.Address} {d} {P U : ℝ} (hc : mosaicCaller x n = some d) (ha : finiteCaller x a = some d)
    (hp : 0 < d.disk.filling.1) (h0 : d.fresh = true → 0 ≤ sourceSeed x.2.1.2 d.disk.key) :
    ∃ z : ℤ, |(d.sourceIndex : ℝ) - sourceOf (finitePrimary x P U a) * d.disk.filling.1 - z * d.disk.filling.1| ≤ 1 := by
  have e : sourceOf (finitePrimary x P U a) = if d.fresh ∧ 0 < d.disk.filling.1 then sourceSeed x.2.1.2 d.disk.key else 0 := by
    simp only [sourceOf, finitePrimary, ha, callerNode, Sum.elim_inr]
  rcases (P964.clear_mosaic n hc).shape with ⟨hf, D, b, rfl⟩ | ⟨hf, hs⟩
  · rw [e, ite_eq_left ⟨hf, hp⟩]
    have h0 := h0 hf
    change 0 < D.filling.1 at hp
    change 0 ≤ sourceSeed x.2.1.2 D.key at h0
    have hs : (freshCaller x.2.1 D b).sourceIndex = ⌊sourceSeed x.2.1.2 D.key * D.filling.1⌋₊ % D.filling.1 := by
      simp only [freshCaller, cyclicSlot, dite_eq_left hp, Option.map_some, Option.getD_some]
    rw [hs]
    change ∃ z : ℤ, |_ - sourceSeed x.2.1.2 D.key * (D.filling.1 : ℝ) - z * (D.filling.1 : ℝ)| ≤ 1
    set y := sourceSeed x.2.1.2 D.key * (D.filling.1 : ℝ)
    have hy : 0 ≤ y := by positivity
    obtain ⟨q, hq⟩ : ∃ q : ℕ, ⌊y⌋₊ % D.filling.1 + D.filling.1 * q = ⌊y⌋₊ := ⟨_, Nat.mod_add_div _ _⟩
    refine ⟨-(q : ℤ), ?_⟩
    have h1 : ((⌊y⌋₊ % D.filling.1 : ℕ) : ℝ) + D.filling.1 * (q : ℝ) = ⌊y⌋₊ := by exact_mod_cast hq
    have h2 := Nat.floor_le hy
    have h3 := Nat.lt_floor_add_one y
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · rw [e, hs, ite_eq_right (by rw [hf]; simp)]
    exact ⟨0, by simp⟩

end CriticalFK.P1697
