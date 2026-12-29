import CriticalFK.P156Walk

/-! Sums over a fine grid of a function of two successive values, which vanishes
for small increments, converge to the sum over the jumps of the path. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

lemma right_tendsto (w : CadlagPath) (s : ℝ≥0) : Tendsto w.val (𝓝[≥] s) (𝓝 (w.val s)) :=
  (continuousWithinAt_Ioi_iff_Ici.1 (w.2.isRightContinuous s)).tendsto

/-- Index of the grid cell `(k δ, (k+1) δ]` which contains `s > 0`. -/
def cell (δ s : ℝ≥0) : ℕ := ⌈(s : ℝ) / δ⌉₊ - 1

lemma cell_spec {δ s : ℝ≥0} (hδ : 0 < δ) (hs : 0 < s) :
    (cell δ s : ℝ≥0) * δ < s ∧ s ≤ (cell δ s + 1 : ℕ) * δ := by
  have hd : (0 : ℝ) < δ := hδ
  have hs' : (0 : ℝ) < s := hs
  have hc : 0 < ⌈(s : ℝ) / δ⌉₊ := Nat.ceil_pos.2 (div_pos hs' hd)
  have e : cell δ s + 1 = ⌈(s : ℝ) / δ⌉₊ := Nat.sub_add_cancel hc
  constructor
  · have h1 : cell δ s < ⌈(s : ℝ) / δ⌉₊ := by omega
    have := Nat.lt_ceil.1 h1
    rw [lt_div_iff₀ hd] at this
    exact_mod_cast this
  · rw [e]
    have := Nat.le_ceil ((s : ℝ) / δ)
    rw [div_le_iff₀ hd] at this
    exact_mod_cast this

lemma cell_unique {δ s : ℝ≥0} (hs : 0 < s) {k : ℕ} (h1 : (k : ℝ≥0) * δ < s)
    (h2 : s ≤ (k + 1 : ℕ) * δ) : cell δ s = k := by
  have hδ : 0 < δ := by
    rcases eq_or_ne δ 0 with rfl | h
    · simp at h2; exact absurd h2 hs.ne'
    · exact pos_iff_ne_zero.2 h
  obtain ⟨a, b⟩ := cell_spec hδ hs
  have l1 : (k : ℝ≥0) < (cell δ s + 1 : ℕ) := lt_of_mul_lt_mul_right (h1.trans_le b) (zero_le (a := δ))
  have l2 : (cell δ s : ℝ≥0) < (k + 1 : ℕ) := lt_of_mul_lt_mul_right (a.trans_le h2) (zero_le (a := δ))
  have := Nat.cast_lt.1 l1; have := Nat.cast_lt.1 l2; omega

section
variable {T : ℝ≥0}

lemma mesh_mul' (T : ℝ≥0) (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0) * mesh T n = T := by
  exact_mod_cast mesh_mul T n

lemma cell_lt (hT : 0 < T) {s : ℝ≥0} (hs : 0 < s) (hsT : s ≤ T) (n : ℕ) :
    cell (mesh T n) s < n + 1 := by
  have h := (cell_spec (mesh_pos hT n) hs).1.trans_le (hsT.trans (mesh_mul' T n).ge)
  exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right h zero_le)

/-- The two grid points around a jump time converge from the two sides. -/
lemma cell_left (hT : 0 < T) (w : CadlagPath) {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n => w.val (cell (mesh T n) s * mesh T n)) atTop (𝓝 (Function.leftLim w.val s)) := by
  refine (w.2.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨?_,
    .of_forall fun n => (cell_spec (mesh_pos hT n) hs).1⟩)
  rw [← NNReal.tendsto_coe]
  have h : Tendsto (fun n => (s : ℝ) - mesh T n) atTop (𝓝 s) := by
    simpa using (NNReal.tendsto_coe.2 (mesh_zero T)).const_sub (s : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_) fun n =>
    NNReal.coe_le_coe.2 (cell_spec (mesh_pos hT n) hs).1.le
  have := NNReal.coe_le_coe.2 (cell_spec (mesh_pos hT n) hs).2
  push_cast at this ⊢; linarith

lemma cell_right (hT : 0 < T) (w : CadlagPath) {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n => w.val ((cell (mesh T n) s + 1 : ℕ) * mesh T n)) atTop (𝓝 (w.val s)) := by
  refine (right_tendsto w s).comp (tendsto_nhdsWithin_iff.2 ⟨?_,
    .of_forall fun n => (cell_spec (mesh_pos hT n) hs).2⟩)
  rw [← NNReal.tendsto_coe]
  have h : Tendsto (fun n => (s : ℝ) + mesh T n) atTop (𝓝 s) := by
    simpa using (NNReal.tendsto_coe.2 (mesh_zero T)).const_add (s : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n =>
    NNReal.coe_le_coe.2 (cell_spec (mesh_pos hT n) hs).2) fun n => ?_
  have := NNReal.coe_lt_coe.2 (cell_spec (mesh_pos hT n) hs).1
  push_cast at this ⊢; linarith

/-- Jump times up to `T` with a jump of size at least `ε`. -/
def bigTimes (w : CadlagPath) (T : ℝ≥0) (ε : ℝ) : Set ℝ≥0 :=
  {s | 0 < s ∧ s ≤ T ∧ ε ≤ dist (Function.leftLim w.val s) (w.val s)}

/-- Two points in a small neighbourhood of `s`, not separated by `s` as a jump time,
have close values. -/
lemma near_time (w : CadlagPath) (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ b ∈ U, a < b → ε ≤ dist (w.val a) (w.val b) → a < s ∧ s ≤ b := by
  have h1 : ∀ᶠ r in 𝓝[<] s, dist (w.val r) (Function.leftLim w.val s) < ε / 2 :=
    (w.2.tendsto_nhdsLT_leftLim s).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : ∀ᶠ r in 𝓝[≥] s, dist (w.val r) (w.val s) < ε / 2 :=
    (right_tendsto w s).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨_, (eventually_nhdsWithin_iff.1 h1).and (eventually_nhdsWithin_iff.1 h2), ?_⟩
  intro a ha b hb hab hd
  constructor
  · by_contra hc
    have := dist_triangle_right (w.val a) (w.val b) (w.val s)
    linarith [ha.2 (not_lt.1 hc), hb.2 ((not_lt.1 hc).trans hab.le)]
  · by_contra hc
    have := dist_triangle_right (w.val a) (w.val b) (Function.leftLim w.val s)
    linarith [ha.1 (hab.trans (not_le.1 hc)), hb.1 (not_le.1 hc)]

lemma bigTimes_finite (w : CadlagPath) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (bigTimes w T ε).Finite := by
  -- near each time there is at most that time
  have key : ∀ s : ℝ≥0, ∃ U ∈ 𝓝 s, ∀ r ∈ U, r ≠ s → r ∉ bigTimes w T ε := by
    intro s
    obtain ⟨U, hU, h⟩ := near_time w s (half_pos hε)
    refine ⟨interior U, interior_mem_nhds.2 hU, fun r hr hrs hb => ?_⟩
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb.1⟩
    have hl := (w.2.tendsto_nhdsLT_leftLim r).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hin : ∀ᶠ a in 𝓝[<] r, a ∈ interior U :=
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hr)
    have hcase : ∀ᶠ a in 𝓝[<] r, ¬ (a < s ∧ s ≤ r) := by
      rcases lt_or_gt_of_ne hrs with h' | h'
      · exact .of_forall fun a ha => absurd ha.2 (not_le.2 h')
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h')] with a ha hh
        exact lt_asymm hh.1 ha
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := (hl.and (hin.and (hcase.and self_mem_nhdsWithin))).exists
    refine ha3 (h a (interior_subset ha2) r (interior_subset hr) ha4 ?_)
    have := dist_triangle_left (Function.leftLim w.val r) (w.val r) (w.val a)
    have h1 : dist (w.val a) (Function.leftLim w.val r) < ε / 2 := ha1
    linarith [hb.2.2]
  choose U hU h using key
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).elim_nhds_subcover U fun s _ => hU s
  refine t.finite_toSet.subset fun r hr => ?_
  obtain ⟨s, hs, hrs⟩ := mem_iUnion₂.1 (ht ⟨zero_le, hr.2.1⟩)
  by_cases he : r = s
  · rw [he]; exact hs
  · exact absurd hr (h s r hrs he)

/-- For a fine grid, a large increment comes from a jump of at least half the size. -/
lemma eventually_cell (hT : 0 < T) (w : CadlagPath) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ, k < n + 1 →
      ε ≤ dist (w.val (k * mesh T n)) (w.val ((k + 1 : ℕ) * mesh T n)) →
        ∃ s ∈ bigTimes w T (ε / 2), cell (mesh T n) s = k := by
  -- every time has a neighbourhood where increments ≥ ε straddle it and then it is a big jump
  have key : ∀ s : ℝ≥0, ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ b ∈ U, a < b → ε ≤ dist (w.val a) (w.val b) →
      a < s ∧ s ≤ b ∧ ε / 2 ≤ dist (Function.leftLim w.val s) (w.val s) := by
    intro s
    obtain ⟨U, hU, h⟩ := near_time w s hε
    have h1 : ∀ᶠ r in 𝓝[<] s, dist (w.val r) (Function.leftLim w.val s) < ε / 4 :=
      (w.2.tendsto_nhdsLT_leftLim s).eventually (Metric.ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ r in 𝓝[≥] s, dist (w.val r) (w.val s) < ε / 4 :=
      (right_tendsto w s).eventually (Metric.ball_mem_nhds _ (by positivity))
    refine ⟨U ∩ _, inter_mem hU ((eventually_nhdsWithin_iff.1 h1).and
      (eventually_nhdsWithin_iff.1 h2)), fun a ha b hb hab hd => ?_⟩
    obtain ⟨l, r⟩ := h a ha.1 b hb.1 hab hd
    refine ⟨l, r, ?_⟩
    have x := ha.2.1 l; have y := hb.2.2 r
    have t1 := dist_triangle4 (w.val a) (Function.leftLim w.val s) (w.val s) (w.val b)
    rw [dist_comm (w.val s) (w.val b)] at t1
    linarith
  choose U hU h using key
  obtain ⟨ρ, hρ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
    (c := fun s => interior (U s)) (fun s => isOpen_interior)
    (fun s _ => mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 (hU s)⟩)
  have hm : ∀ᶠ n in atTop, (mesh T n : ℝ) < ρ := by
    have := NNReal.tendsto_coe.2 (mesh_zero T)
    exact this.eventually_lt_const (by simpa using hρ)
  filter_upwards [hm] with n hn k hk hd
  set δ := mesh T n
  have hδ : 0 < δ := mesh_pos hT n
  have hlt : (k : ℝ≥0) * δ < (k + 1 : ℕ) * δ :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.2 k.lt_succ_self) hδ
  have hbT : ((k + 1 : ℕ) : ℝ≥0) * δ ≤ T := by
    rw [← mesh_mul' T n]; exact mul_le_mul_left (Nat.cast_le.2 hk) _
  obtain ⟨s, hs⟩ := hL _ ⟨zero_le, hlt.le.trans hbT⟩
  have ha := interior_subset (hs (Metric.mem_ball_self hρ))
  have hb := interior_subset (hs (show ((k + 1 : ℕ) : ℝ≥0) * δ ∈ Metric.ball ((k : ℝ≥0) * δ) ρ by
    rw [Metric.mem_ball, NNReal.dist_eq]; push_cast
    rw [show ((k : ℝ) + 1) * δ - k * δ = δ by ring]
    exact (abs_of_nonneg δ.2).trans_lt hn))
  obtain ⟨l, r, hj⟩ := h s _ ha _ hb hlt hd
  exact ⟨s, ⟨zero_le.trans_lt l, r.trans hbT, hj⟩, cell_unique (zero_le.trans_lt l) l r⟩

/-- Convergence of the grid sums to the jump sum. -/
theorem jump_sum (hT : 0 < T) (w : CadlagPath) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) (hF0 : ∀ a b, dist a b < ε → F (a, b) = 0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1),
        F (w.val (k * mesh T n), w.val ((k + 1 : ℕ) * mesh T n))) atTop
      (𝓝 (∑ s ∈ (bigTimes_finite w T (half_pos hε)).toFinset, F (Function.leftLim w.val s, w.val s))) := by
  set J := (bigTimes_finite w T (half_pos hε)).toFinset with hJ
  have mem : ∀ s, s ∈ J ↔ s ∈ bigTimes w T (ε / 2) := fun s => Set.Finite.mem_toFinset _
  have h1 : Tendsto (fun n => ∑ s ∈ J, F (w.val (cell (mesh T n) s * mesh T n),
      w.val ((cell (mesh T n) s + 1 : ℕ) * mesh T n))) atTop
      (𝓝 (∑ s ∈ J, F (Function.leftLim w.val s, w.val s))) :=
    tendsto_finsetSum _ fun s hs => (hF.tendsto _).comp
      ((cell_left hT w ((mem s).1 hs).1).prodMk_nhds (cell_right hT w ((mem s).1 hs).1))
  refine h1.congr' ?_
  -- distinct jump times are in distinct cells
  have hinj : ∀ᶠ n in atTop, ∀ s ∈ J, ∀ r ∈ J, cell (mesh T n) s = cell (mesh T n) r → s = r := by
    simp only [Filter.eventually_all_finset]
    intro s hs r hr
    rcases eq_or_ne s r with h | h
    · exact .of_forall fun _ _ => h
    have hm : ∀ᶠ n in atTop, (mesh T n : ℝ) < dist s r :=
      (NNReal.tendsto_coe.2 (mesh_zero T)).eventually_lt_const (by simpa using dist_pos.2 h)
    filter_upwards [hm] with n hn he
    exfalso
    obtain ⟨a1, a2⟩ := cell_spec (mesh_pos hT n) ((mem s).1 hs).1
    obtain ⟨b1, b2⟩ := cell_spec (mesh_pos hT n) ((mem r).1 hr).1
    rw [he] at a1 a2
    have a1' := NNReal.coe_lt_coe.2 a1; have a2' := NNReal.coe_le_coe.2 a2
    have b1' := NNReal.coe_lt_coe.2 b1; have b2' := NNReal.coe_le_coe.2 b2
    push_cast at a1' a2' b1' b2'
    have : dist s r < mesh T n := by
      rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
    linarith
  filter_upwards [hinj, eventually_cell hT w hε] with n hn hc
  rw [← Finset.sum_image (f := fun k : ℕ => F (w.val (k * mesh T n), w.val ((k + 1 : ℕ) * mesh T n)))
    (fun s hs r hr h => hn s hs r hr h)]
  refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => hF0 _ _ (not_le.1 fun hd => hk' ?_)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (cell_lt hT ((mem s).1 hs).1 ((mem s).1 hs).2.1 n)
  · obtain ⟨s, hs, he⟩ := hc k (Finset.mem_range.1 hk) hd
    exact Finset.mem_image.2 ⟨s, (mem s).2 hs, he⟩

end
end CriticalFK.P156
