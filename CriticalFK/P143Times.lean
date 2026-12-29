import CriticalFK.P143Pairs
import CriticalFK.P143Links

/-! # P143, part 16. Two independent paths have no common record time -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

/-- No two different times are linked. -/
def NoLink (f : ℝ≥0 → ℝ) : Prop := ∀ s t h, s < t → Val f s h → Val f t h →
  (∀ r ∈ Ioo s t, h ≤ f r) → False

lemma mem_cell {w : SP} (hw : NoLink w.val) {n k : ℕ} {s t : ℝ≥0} {h : ℝ}
    (ht : t ∈ Ioo (pt τ (k - 1)) (pt τ k)) (hv : Val w.val t h) (hr : ∀ r ∈ Ioo s t, h ≤ w.val r)
    (hs : ∀ j, 1 ≤ j → j ≤ n → j ≤ k → s < pt τ (k - j)) : w ∈ cell τ n k := by
  have hlt : ∀ j ≤ n, 1 ≤ j → j ≤ k → h < w.val (pt τ (k - j)) := by
    intro j hj h1 hk
    have a := hs j h1 hj hk
    have b : pt τ (k - j) < t := (pt_mono τ (by omega)).trans_lt ht.1
    exact lt_of_le_of_ne (hr _ ⟨a, b⟩) fun e =>
      hw _ t h b (Or.inl e.symm) hv fun r hr' => hr r ⟨a.trans hr'.1, hr'.2⟩
  have hfin : ∀ l : Filter ℝ≥0, Tendsto w.val l (𝓝 h) →
      ∀ᶠ r in l, ∀ j ∈ Finset.range (n + 1), 1 ≤ j → j ≤ k → w.val r < w.val (pt τ (k - j)) := by
    intro l hl
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hc : 1 ≤ j ∧ j ≤ k
    · filter_upwards [hl.eventually_lt_const
        (hlt j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hc.1 hc.2)] with r hr _ _ using hr
    · exact Eventually.of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ hc
  have hU : Ioo (pt τ (k - 1)) (pt τ k) ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨a, b, hab, hI⟩ : ∃ a b : ℝ≥0, a < b ∧ Ioo a b ⊆ {r | r ∈ Ioo (pt τ (k - 1)) (pt τ k) ∧
      ∀ j ∈ Finset.range (n + 1), 1 ≤ j → j ≤ k → w.val r < w.val (pt τ (k - j))} := by
    rcases hv with hv | hv
    · have h1 : Tendsto w.val (𝓝[>] t) (𝓝 h) := by
        rw [← hv]; exact (w.property.isRightContinuous t).tendsto
      obtain ⟨u, hu, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((eventually_of_mem (mem_nhdsWithin_of_mem_nhds hU) fun _ h => h).and (hfin _ h1))
      exact ⟨t, u, hu, hI⟩
    · have h1 : Tendsto w.val (𝓝[<] t) (𝓝 h) := by
        rw [← hv]; exact w.property.tendsto_nhdsLT_leftLim t
      obtain ⟨u, hu, hI⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_le.trans_lt ht.1)).1
        ((eventually_of_mem (mem_nhdsWithin_of_mem_nhds hU) fun _ h => h).and (hfin _ h1))
      exact ⟨u, t, hu, hI⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hab)
  obtain ⟨h1, h2⟩ := hI hi
  exact mem_iUnion.2 ⟨⟨i, h1⟩, fun j hj h1 hk => h2 j (Finset.mem_range.2 (by omega)) h1 hk⟩

/-- The two sorts of cells. -/
def kc (b : Bool) (τ : ℝ≥0) (n K k : ℕ) : Set SP := if b then cell τ n k else fcell τ n K k

def kd (b : Bool) (τ : ℝ≥0) (n k : ℕ) : Set SP := if b then backMin τ n k else fgrid τ n k

lemma kind_all (hμ : IsC μ) (hτ : 0 < τ) (b : Bool) (A n : ℕ) :
    Kind μ n (win A n) (kc b τ n ((A + 3) * (n + 1))) (kd b τ n) := by
  cases b
  · have h := kind_fwd hμ hτ n ((A + 3) * (n + 1)) (win A n) (by
      intro k hk
      have := Finset.mem_Ico.1 hk
      have e : (A + 3) * (n + 1) = A * (n + 1) + 3 * (n + 1) := by ring
      omega)
    exact h
  · exact kind_back hμ hτ n (win A n)

/-- A record which lasts at least `d`, on the left (`true`) or on the right (`false`). -/
def LRec (b : Bool) (d : ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := ∃ h, Val f t h ∧
  if b then ∀ r, t < r + d → r < t → h ≤ f r else ∀ r, t < r → r < t + d → h ≤ f r

def dd (N : ℕ) : ℝ≥0 := 1 / ((N : ℝ≥0) + 1)

lemma dd_pos (N : ℕ) : 0 < dd N := by unfold dd; positivity

lemma dd_anti {M N : ℕ} (h : M ≤ N) : dd N ≤ dd M := by
  unfold dd
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

lemma exists_dd {x : ℝ≥0} (hx : 0 < x) : ∃ N₀, ∀ N ≥ N₀, dd N < x := by
  obtain ⟨N₀, h⟩ := exists_nat_one_div_lt hx
  exact ⟨N₀, fun N hN => (dd_anti hN).trans_lt h⟩

lemma loc_lrec {f : ℝ≥0 → ℝ} {t : ℝ≥0} (h : Loc f t) : ∃ b N₀, ∀ N ≥ N₀, LRec b (dd N) f t := by
  obtain ⟨a, hv, ⟨s, hs, hr⟩ | ⟨s, hs, hr⟩⟩ := h
  · obtain ⟨N₀, h0⟩ := exists_dd (tsub_pos_of_lt hs)
    refine ⟨true, N₀, fun N hN => ⟨a, hv, ?_⟩⟩
    simp only [if_true]
    intro r h1 h2
    refine hr r ⟨?_, h2⟩
    have h3 := lt_tsub_iff_right.1 (h0 N hN)
    rw [add_comm] at h1
    exact lt_of_add_lt_add_left (h3.trans h1)
  · obtain ⟨N₀, h0⟩ := exists_dd (tsub_pos_of_lt hs)
    refine ⟨false, N₀, fun N hN => ⟨a, hv, ?_⟩⟩
    simp only [Bool.false_eq_true, if_false]
    exact fun r h1 h2 => hr r ⟨h1, h2.trans (lt_tsub_iff_left.1 (h0 N hN))⟩

lemma lrec_loc {b : Bool} {d : ℝ≥0} (hd : 0 < d) {f : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t)
    (h : LRec b d f t) : Loc f t := by
  obtain ⟨a, hv, hr⟩ := h
  cases b
  · simp only [Bool.false_eq_true, if_false] at hr
    exact ⟨a, hv, Or.inr ⟨t + d, lt_add_of_pos_right _ hd, fun r h => hr r h.1 h.2⟩⟩
  · simp only [if_true] at hr
    refine ⟨a, hv, Or.inl ⟨t - d, tsub_lt_self ht hd, fun r h => hr r ?_ h.2⟩⟩
    exact lt_add_of_tsub_lt_right h.1

end CriticalFK.P143
