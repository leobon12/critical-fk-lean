import CriticalFK.P30Flow

/-! P571: the arclength in an open set is at most the lower limit of the dyadic advances which stay in the set;
the arclengths of the dyadic pieces of a curve add up to at most the arclength of the curve. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Dyadic times. -/
def grid (m l : ℕ) : Time := projIcc 0 1 zero_le_one ((l : ℝ) / 2 ^ m)

theorem grid_val {m l : ℕ} (h : l ≤ 2 ^ m) : (grid m l : ℝ) = (l : ℝ) / 2 ^ m := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [grid, projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hp).2 (by exact_mod_cast h)⟩]

open Classical in
/-- Sum of the advances over the dyadic cells of level `m` which are mapped into `V`. -/
def step (m : ℕ) (V : Set X) (β : Curve X) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (2 ^ m),
    {β : Curve X | MapsTo β (ccell m l) V}.indicator
      (fun β => edist (β (grid m l)) (β (grid m (l + 1)))) β

theorem idx_div {n m : ℕ} (h : n ≤ m) (t : Time) : idx n t = idx m t / 2 ^ (m - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  clear h
  induction d with
  | zero => simp
  | succ d ih => rw [ih, idx_succ (n + d) t, Nat.div_div_eq_div_mul, pow_succ, mul_comm 2]; rfl

theorem grid_idx_tendsto (t : Time) : Tendsto (fun m => grid m (idx m t)) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun m : ℕ => (t : ℝ) - (1 / 2) ^ m) atTop (𝓝 ((t : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m => ?_) fun m => ?_
  all_goals
    have h2 := (idx_eq_iff m _ t).1 rfl
    rw [grid_val (by have := idx_lt m t; omega)]
  · have := h2.2
    rw [add_div, ← one_div_pow] at this
    linarith
  · exact h2.1

theorem variation_nat {E : Type*} [PseudoEMetricSpace E] (g : ℕ → E) (p q : ℕ) :
    eVariationOn g (Icc p q) ≤ ∑ l ∈ Finset.Ico p q, edist (g l) (g (l + 1)) := by
  rcases lt_or_ge q p with h | h
  · rw [Icc_eq_empty (not_le.2 h), eVariationOn.subsingleton g subsingleton_empty]; exact zero_le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Icc p (p + (n + 1)) = Icc p (p + n) ∪ {p + n, p + n + 1} := by
      ext i; simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff]; omega
    rw [e, eVariationOn.union g (x := p + n) (isGreatest_Icc (by omega))
      ⟨by simp, by rintro y (rfl | rfl) <;> omega⟩, eVariationOn.pair,
      show p + (n + 1) = (p + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    gcongr

theorem variation_step_le (β : Curve X) {n m k : ℕ} (h : n ≤ m) {V : Set X}
    (hk : MapsTo β (ccell n k) V) :
    eVariationOn (fun t => β (grid m (idx m t))) (cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) ≤
      ∑ l ∈ (Finset.range (2 ^ m)).filter (fun l => l / 2 ^ (m - n) = k),
        {β : Curve X | MapsTo β (ccell m l) V}.indicator
          (fun β => edist (β (grid m l)) (β (grid m (l + 1)))) β := by
  set d := m - n with hd
  have hp : 0 < 2 ^ d := by positivity
  set p := k * 2 ^ d
  set q := min (p + 2 ^ d - 1) (2 ^ m)
  have hmaps : MapsTo (idx m) (cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) (Icc p q) := by
    intro t ht
    have h1 := (idx_eq_iff n k t).2 ht
    rw [idx_div h] at h1
    have h2 := (Nat.div_eq_iff hp).1 h1
    have h3 := idx_lt m t
    exact ⟨h2.1, le_min h2.2 (by omega)⟩
  refine (eVariationOn.comp_le_of_monotoneOn (fun l => β (grid m l)) (idx m)
    ((idx_mono m).monotoneOn _) hmaps).trans ((variation_nat _ p q).trans ?_)
  have hsub : Finset.Ico p q ⊆ (Finset.range (2 ^ m)).filter (fun l => l / 2 ^ d = k) := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hl
    have h3 := lt_min_iff.1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h3.2, (Nat.div_eq_iff hp).2 ⟨h1, by omega⟩⟩
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset hsub)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hl
  have h3 := (lt_min_iff.1 h2).1
  have hgood : β ∈ {β : Curve X | MapsTo β (ccell m l) V} := by
    refine hk.mono_left fun t ht => ?_
    have hn : (0 : ℝ) < 2 ^ n := by positivity
    have hdd : (0 : ℝ) < 2 ^ d := by positivity
    have hm : (2 : ℝ) ^ m = 2 ^ n * 2 ^ d := by rw [← pow_add, Nat.add_sub_cancel' h]
    have h4 : (k : ℝ) * 2 ^ d ≤ l := by exact_mod_cast h1
    have h5 : (l : ℝ) + 1 ≤ (k + 1) * 2 ^ d := by
      have : l + 1 ≤ (k + 1) * 2 ^ d := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    refine ⟨le_trans ?_ ht.1, ht.2.trans ?_⟩
    · rw [hm, div_le_div_iff₀ hn (by positivity)]; nlinarith
    · rw [hm, div_le_div_iff₀ (by positivity) hn]; nlinarith
  rw [indicator_of_mem hgood]

theorem arcMeasure_le_liminf_step (β : Curve X) {V : Set X} (hV : IsOpen V) :
    arcMeasure β V ≤ liminf (fun m => step m V β) atTop := by
  classical
  rw [arcMeasure_open β hV]
  refine iSup_le fun n => ?_
  let f : ℕ → ℕ → ℝ≥0∞ := fun m k => if k ∈ Finset.range (2 ^ n + 1) ∧ MapsTo β (ccell n k) V then
    eVariationOn (fun t => β (grid m (idx m t))) (cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) else 0
  have h1 : ∀ k ∈ Finset.range (2 ^ n + 1), {γ : Curve X | MapsTo γ (ccell n k) V}.indicator
      (fun γ => eVariationOn γ (cell (k / 2 ^ n) ((k + 1) / 2 ^ n))) β ≤
        liminf (fun m => f m k) atTop := by
    intro k hk
    by_cases hg : MapsTo β (ccell n k) V
    · rw [indicator_of_mem (show β ∈ {γ : Curve X | MapsTo γ (ccell n k) V} from hg)]
      simp only [f, hk, hg, and_self, ite_true]
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      have h2 := eVariationOn.lowerSemicontinuous_aux (p := atTop) (v := c')
        (F := fun m : ℕ => fun t : Time => β (grid m (idx m t))) (f := β)
        (s := cell (k / 2 ^ n) ((k + 1) / 2 ^ n))
        (fun t _ => (β.continuous.tendsto t).comp (grid_idx_tendsto t)) hc2
      exact hc1.trans_le (le_liminf_of_le (by isBoundedDefault) (h2.mono fun _ h => h.le))
    · rw [indicator_of_notMem (show β ∉ {γ : Curve X | MapsTo γ (ccell n k) V} from hg)]
      exact zero_le
  have h0 : ∀ m k, k ∉ Finset.range (2 ^ n + 1) → f m k = 0 := fun m k hk => by
    simp only [f, hk, false_and, ite_false]
  calc _ ≤ ∑ k ∈ Finset.range (2 ^ n + 1), liminf (fun m => f m k) atTop := Finset.sum_le_sum h1
    _ ≤ ∑' k, liminf (fun m => f m k) atTop := ENNReal.sum_le_tsum _
    _ = ∫⁻ k, liminf (fun m => f m k) atTop ∂Measure.count := (lintegral_count _).symm
    _ ≤ liminf (fun m => ∫⁻ k, f m k ∂Measure.count) atTop :=
        lintegral_liminf_le fun m => measurable_of_countable _
    _ ≤ liminf (fun m => step m V β) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [lintegral_count, tsum_eq_sum (fun k hk => h0 m k hk)]
      calc ∑ k ∈ Finset.range (2 ^ n + 1), f m k ≤ ∑ k ∈ Finset.range (2 ^ n + 1),
            ∑ l ∈ (Finset.range (2 ^ m)).filter (fun l => l / 2 ^ (m - n) = k),
              {β : Curve X | MapsTo β (ccell m l) V}.indicator
                (fun β => edist (β (grid m l)) (β (grid m (l + 1)))) β := by
            refine Finset.sum_le_sum fun k hk => ?_
            by_cases hg : MapsTo β (ccell n k) V
            · simp only [f, hk, hg, and_self, ite_true]
              exact variation_step_le β hm hg
            · simp [f, hg]
        _ = step m V β := by
            refine Finset.sum_fiberwise_of_maps_to (fun l hl => ?_) _
            have hl' := Finset.mem_range.1 hl
            rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity)]
            have : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hm]
            rw [add_mul, one_mul, ← this]
            have : 0 < 2 ^ (m - n) := by positivity
            omega

/-- The affine map onto one dyadic cell. -/
def sub (m l : ℕ) : C(Time, Time) :=
  ⟨fun t => projIcc 0 1 zero_le_one (((l : ℝ) + t) / 2 ^ m), by fun_prop⟩

theorem sub_val {m l : ℕ} (h : l < 2 ^ m) (t : Time) : (sub m l t : ℝ) = ((l : ℝ) + t) / 2 ^ m := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (l : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast h
  change ((projIcc 0 1 zero_le_one (((l : ℝ) + t) / 2 ^ m) : Time) : ℝ) = _
  rw [projIcc_of_mem zero_le_one ⟨div_nonneg (add_nonneg l.cast_nonneg t.2.1) hp.le,
    (div_le_one hp).2 (by linarith [t.2.2])⟩]

theorem sub_mem {m l : ℕ} (h : l < 2 ^ m) (t : Time) : sub m l t ∈ ccell m l := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · rw [sub_val h]; exact div_le_div_of_nonneg_right (by linarith [t.2.1]) hp.le
  · rw [sub_val h]; exact div_le_div_of_nonneg_right (by linarith [t.2.2]) hp.le

theorem sub_zero' {m l : ℕ} (h : l < 2 ^ m) : sub m l ⟨0, by norm_num⟩ = grid m l :=
  Subtype.ext (by rw [sub_val h, grid_val h.le]; simp)

theorem sub_one' {m l : ℕ} (h : l < 2 ^ m) : sub m l ⟨1, by norm_num⟩ = grid m (l + 1) :=
  Subtype.ext (by rw [sub_val h, grid_val h]; simp)

theorem sub_mono (m l : ℕ) : Monotone (sub m l) := fun s t h =>
  monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (by simpa using h) (by positivity))

theorem arcMeasure_sub_le (γ : Curve X) {m l : ℕ} (h : l < 2 ^ m) :
    arcMeasure (γ.comp (sub m l)) ≤ arcOn γ (l / 2 ^ m) ((l + 1) / 2 ^ m) := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  refine withDensity_mono ?_
  filter_upwards [ae_notMem_countable (countable_singleton (γ (grid m (l + 1))))] with x hx
  refine ENat.toENNReal_le.2 (encard_le_encard_of_injOn (f := sub m l) (fun t ht => ?_) ?_)
  · refine ⟨⟨(sub_mem h t).1, lt_of_le_of_ne (sub_mem h t).2 fun e => hx ?_⟩, ht⟩
    have : sub m l t = grid m (l + 1) := Subtype.ext (by rw [e, grid_val h]; push_cast; rfl)
    rw [← this]; exact (show γ (sub m l t) = x from ht).symm
  · intro s _ t _ e
    have e' := congrArg (Subtype.val) e
    rw [sub_val h, sub_val h, div_left_inj' hp.ne'] at e'
    exact Subtype.ext (by linarith)

theorem sum_lineIntegral_sub_le (γ : Curve X) (m : ℕ) {ρ : X → ℝ≥0∞} :
    ∑ l ∈ Finset.range (2 ^ m), lineIntegral ρ (γ.comp (sub m l)) ≤ lineIntegral ρ γ := by
  have key : ∀ N, N ≤ 2 ^ m → ∑ l ∈ Finset.range N, lineIntegral ρ (γ.comp (sub m l)) ≤
      ∫⁻ x, ρ x ∂arcOn γ 0 (N / 2 ^ m) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ, arcOn_add γ (b := (N : ℝ) / 2 ^ m) (by positivity)
        (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)), lintegral_add_measure]
      refine add_le_add (ih (by omega)) (lintegral_mono' ?_ le_rfl)
      have := arcMeasure_sub_le γ (m := m) (l := N) (by omega)
      push_cast; exact this
  refine (key _ le_rfl).trans (lintegral_mono' ?_ le_rfl)
  rw [← arcOn_full]
  exact arcOn_le γ (by rw [cell_univ]; exact subset_univ _)

end CriticalFK.P571

#print axioms CriticalFK.P571.arcMeasure_le_liminf_step
#print axioms CriticalFK.P571.sum_lineIntegral_sub_le
