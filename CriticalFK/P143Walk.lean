import CriticalFK.P143ReverseLaw
import CriticalFK.P143Soft

/-! # P143, part 4. The path on a grid

`stayP m` is the probability that the path is nonnegative at the first `m` grid times.
It is at most `(m+1)^{-1/2}`, because the position of the minimum of the walk has the
law `u_k u_{m-k}`. Backward and forward grid minima both renew with these probabilities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

def pt (τ : ℝ≥0) (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * τ

lemma pt_add (τ : ℝ≥0) (i j : ℕ) : pt τ (i + j) = pt τ i + pt τ j := by
  simp [pt, add_mul]

lemma pt_mono (τ : ℝ≥0) : Monotone (pt τ) := fun i j h => by
  unfold pt
  gcongr

lemma pt_strictMono (hτ : 0 < τ) : StrictMono (pt τ) := fun i j h => by
  unfold pt
  gcongr

lemma pt_sub (τ : ℝ≥0) {i j : ℕ} (h : j ≤ i) : pt τ i - pt τ j = pt τ (i - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pt_add, Nat.add_sub_cancel_left, add_tsub_cancel_left]

@[simp] lemma pt_zero (τ : ℝ≥0) : pt τ 0 = 0 := by simp [pt]

/-- Nonnegative at the first `m` grid times. -/
def stay (τ : ℝ≥0) (m : ℕ) : Set SP := {w | ∀ j ≤ m, 0 ≤ w.val (pt τ j)}

lemma setOf_forall_le (m : ℕ) (p : ℕ → SP → Prop) :
    {w : SP | ∀ j ≤ m, p j w} = ⋂ j ∈ Finset.range (m + 1), {w | p j w} := by
  ext w; simp [Nat.lt_succ_iff]

lemma past_forall (m : ℕ) {p : ℕ → SP → Prop} {t : ℝ≥0}
    (h : ∀ j ≤ m, MeasurableSet[past μ t] {w | p j w}) :
    MeasurableSet[past μ t] {w : SP | ∀ j ≤ m, p j w} := by
  rw [setOf_forall_le]
  exact Finset.measurableSet_biInter _ fun j hj => h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

lemma past_le_set (hμ : IsC μ) {s s' t : ℝ≥0} (h : s ≤ t) (h' : s' ≤ t) :
    MeasurableSet[past μ t] {w : SP | w.val s ≤ w.val s'} :=
  @measurableSet_le _ _ _ _ _ (past μ t) _ _ _ _ _ (past_eval hμ h) (past_eval hμ h')

lemma past_stay (hμ : IsC μ) (m : ℕ) : MeasurableSet[past μ (pt τ m)] (stay τ m) :=
  past_forall m fun _ hj => (past_eval hμ (pt_mono τ hj)) measurableSet_Ici

lemma measurable_stay (hμ : IsC μ) (m : ℕ) : MeasurableSet (stay τ m) :=
  (past μ).le _ _ (past_stay hμ m)

/-- The probability to stay nonnegative on the grid of mesh one. -/
def stayP (μ : Measure SP) (m : ℕ) : ℝ≥0∞ := μ (stay 1 m)

lemma stay_scale (hμ : IsC μ) (hτ : 0 < τ) (m : ℕ) : μ (stay τ m) = stayP μ m := by
  rw [stayP, ← (scale_preserving hμ τ hτ).measure_preimage (measurable_stay (τ := 1) hμ m).nullMeasurableSet]
  congr 1
  ext w
  have hτ' : (0 : ℝ) < τ := hτ
  simp only [stay, mem_ofPred_eq, mem_preimage, scale]
  refine forall₂_congr fun j _ => ?_
  have e : τ * pt 1 j = pt τ j := by simp [pt, mul_comm]
  rw [e]
  exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hτ')).symm

lemma stayP_anti (μ : Measure SP) : Antitone (stayP μ) := fun _ _ h =>
  measure_mono fun _ hw j hj => hw j (hj.trans h)

/-- Values of the path, looked at backwards from a grid time. -/
lemma rev_grid (hμ : IsC μ) (τ : ℝ≥0) (k : ℕ) : ∀ᵐ w ∂μ, ∀ j ≤ k,
    (rev (pt τ k) w).val (pt τ j) = w.val (pt τ k) - w.val (pt τ (k - j)) := by
  rw [ae_all_iff]
  intro j
  filter_upwards [rev_ae hμ (pt τ k) (pt τ j)] with w hw hj
  rw [hw, min_eq_left (pt_mono τ hj), max_eq_right (pt_mono τ hj), pt_sub τ hj]
  ring

/-- Grid minimum at the last time of a block. -/
def lastMin (τ : ℝ≥0) (r : ℕ) : Set SP := {w | ∀ j ≤ r, w.val (pt τ r) ≤ w.val (pt τ (r - j))}

lemma past_lastMin (hμ : IsC μ) (r : ℕ) : MeasurableSet[past μ (pt τ r)] (lastMin τ r) :=
  past_forall r fun _ _ => past_le_set hμ le_rfl (pt_mono τ (Nat.sub_le _ _))

lemma lastMin_prob (hμ : IsC μ) (hτ : 0 < τ) (r : ℕ) : μ (lastMin τ r) = stayP μ r := by
  rw [← stay_scale hμ hτ, ← (neg_preserving hμ).measure_preimage
    (measurable_stay hμ r).nullMeasurableSet, ← (rev_preserving hμ (pt τ r)).measure_preimage
    ((measurable_neg (measurable_stay hμ r)).nullMeasurableSet)]
  apply measure_congr
  filter_upwards [rev_grid hμ τ r] with w hw
  apply propext
  change (∀ j ≤ r, _) ↔ ∀ j ≤ r, 0 ≤ (neg (rev (pt τ r) w)).val (pt τ j)
  refine forall₂_congr fun j hj => ?_
  rw [neg_val, hw j hj]
  constructor <;> intro h <;> linarith

/-! ## The bound `u_m ≤ (m+1)^{-1/2}` -/

def minAt (τ : ℝ≥0) (m k : ℕ) : Set SP := {w | ∀ j ≤ m, w.val (pt τ k) ≤ w.val (pt τ j)}

lemma minAt_prob (hμ : IsC μ) (hτ : 0 < τ) {m k : ℕ} (h : k ≤ m) :
    μ (minAt τ m k) = stayP μ k * stayP μ (m - k) := by
  have e : minAt τ m k = lastMin τ k ∩ shift (pt τ k) ⁻¹' stay τ (m - k) := by
    ext w
    simp only [minAt, lastMin, stay, mem_inter_iff, mem_ofPred_eq, mem_preimage, shift_val,
      ← pt_add, sub_nonneg]
    constructor
    · exact fun hw => ⟨fun j _ => hw _ (by omega), fun j _ => hw _ (by omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases le_total j k with hjk | hjk
      · simpa [Nat.sub_sub_self hjk] using h1 (k - j) (by omega)
      · simpa [Nat.add_sub_cancel' hjk] using h2 (j - k) (by omega)
  rw [e, past_future hμ (past_lastMin hμ k) (measurable_stay hμ _), lastMin_prob hμ hτ,
    stay_scale hμ hτ]

lemma no_ties (hμ : IsC μ) {s t : ℝ≥0} (h : s < t) : μ {w | w.val t = w.val s} = 0 := by
  have hl := incr_law hμ h.le
  have h0 : {w : SP | w.val t = w.val s} = (fun w : SP => w.val t - w.val s) ⁻¹' {0} := by
    ext w; simp [sub_eq_zero]
  rw [h0, ← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _), hl.map_eq,
    cauchyMeasure_of_scale_ne_zero 0 (SmallBall.scale_ne_zero (tsub_pos_of_lt h))]
  exact (withDensity_absolutelyContinuous _ _) (by simp)

theorem stayP_bound (hμ : IsC μ) (m : ℕ) : (m + 1) * (stayP μ m * stayP μ m) ≤ 1 := by
  have := hμ.prob
  have hd : Set.Pairwise (Finset.range (m + 1) : Set ℕ) (Function.onFun (AEDisjoint μ) (minAt 1 m)) := by
    have key : ∀ i j, i < j → j ≤ m → AEDisjoint μ (minAt 1 m i) (minAt 1 m j) := by
      intro i j hij hj
      refine measure_mono_null ?_ (no_ties hμ (pt_strictMono one_pos hij))
      intro w hw
      exact le_antisymm (hw.2 i (by omega)) (hw.1 j hj)
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  have hm : ∀ k, MeasurableSet (minAt 1 m k) := fun k => by
    unfold minAt
    rw [setOf_forall_le]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_eval _) (measurable_eval _)
  calc (m + 1) * (stayP μ m * stayP μ m) = ∑ k ∈ Finset.range (m + 1), stayP μ m * stayP μ m := by
        simp
    _ ≤ ∑ k ∈ Finset.range (m + 1), μ (minAt 1 m k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [minAt_prob hμ one_pos hk']
        exact mul_le_mul' (stayP_anti μ hk') (stayP_anti μ (Nat.sub_le _ _))
    _ = μ (⋃ k ∈ Finset.range (m + 1), minAt 1 m k) :=
        (measure_biUnion_finset₀ hd fun k _ => (hm k).nullMeasurableSet).symm
    _ ≤ 1 := prob_le_one

/-! ## Backward and forward grid minima -/

/-- The value at grid time `k` is minimal among the `m` earlier ones. -/
def backMin (τ : ℝ≥0) (m k : ℕ) : Set SP :=
  {w | ∀ j ≤ m, j ≤ k → w.val (pt τ k) ≤ w.val (pt τ (k - j))}

/-- The value at grid time `k` is minimal among the `m` later ones. -/
def fwdMin (τ : ℝ≥0) (m k : ℕ) : Set SP := {w | ∀ j ≤ m, w.val (pt τ k) ≤ w.val (pt τ (k + j))}

lemma past_backMin (hμ : IsC μ) (m k : ℕ) : MeasurableSet[past μ (pt τ k)] (backMin τ m k) := by
  refine past_forall m fun j _ => ?_
  by_cases hj : j ≤ k
  · simpa [hj] using past_le_set hμ le_rfl (pt_mono τ (Nat.sub_le k j))
  · simp [hj]

lemma fwdMin_eq (τ : ℝ≥0) (m k : ℕ) : fwdMin τ m k = shift (pt τ k) ⁻¹' stay τ m := by
  ext w
  simp only [fwdMin, stay, mem_ofPred_eq, mem_preimage, shift_val, ← pt_add, sub_nonneg]

lemma measurable_fwdMin (hμ : IsC μ) (m k : ℕ) : MeasurableSet (fwdMin τ m k) := by
  rw [fwdMin_eq]
  exact measurable_shift _ (measurable_stay hμ m)

lemma measurable_backMin (hμ : IsC μ) (m k : ℕ) : MeasurableSet (backMin τ m k) :=
  (past μ).le _ _ (past_backMin hμ m k)

lemma fwdMin_prob (hμ : IsC μ) (hτ : 0 < τ) (m k : ℕ) : μ (fwdMin τ m k) = stayP μ m := by
  rw [fwdMin_eq, (shift_preserving hμ _).measure_preimage (measurable_stay hμ m).nullMeasurableSet,
    stay_scale hμ hτ]

lemma backMin_prob (hμ : IsC μ) (hτ : 0 < τ) {m k : ℕ} (h : m ≤ k) :
    μ (backMin τ m k) = stayP μ m := by
  have e : backMin τ m k = shift (pt τ (k - m)) ⁻¹' lastMin τ m := by
    ext w
    simp only [backMin, lastMin, mem_ofPred_eq, mem_preimage, shift_val, ← pt_add,
      Nat.sub_add_cancel h, sub_le_sub_iff_right]
    refine forall₂_congr fun j hj => ?_
    rw [show k - m + (m - j) = k - j by omega]
    exact ⟨fun hh => hh (by omega), fun hh _ => hh⟩
  rw [e, (shift_preserving hμ _).measure_preimage
    ((past μ).le _ _ (past_lastMin hμ m)).nullMeasurableSet, lastMin_prob hμ hτ]

theorem backMin_renews (hμ : IsC μ) (hτ : 0 < τ) (m r₁ : ℕ) :
    Renews μ (backMin τ m) (stayP μ) 0 r₁ := by
  intro k r _ _ J hJ
  have hE : MeasurableSet[past μ (pt τ k)] (backMin τ m k ∩ ⋂ j ∈ J, (backMin τ m j)ᶜ) :=
    (past_backMin hμ m k).inter (Finset.measurableSet_biInter _ fun j hj =>
      ((past μ).mono (pt_mono τ (hJ j hj).le) _ (past_backMin hμ m j)).compl)
  rw [mul_comm, ← lastMin_prob hμ hτ, ← past_future hμ hE ((past μ).le _ _ (past_lastMin hμ r))]
  apply measure_mono
  rintro w ⟨hw, hr⟩
  refine ⟨hw, fun j hj hjk => ?_⟩
  simp only [lastMin, mem_preimage, mem_ofPred_eq, shift_val, ← pt_add, sub_le_sub_iff_right] at hr
  rcases le_total j r with h | h
  · rw [show k + r - j = k + (r - j) by omega]
    exact hr j h
  · refine (hr r le_rfl).trans ?_
    rw [Nat.sub_self, Nat.add_zero, show k + r - j = k - (j - r) by omega]
    exact hw.1 (j - r) (by omega) (by omega)

theorem fwdMin_renews (hμ : IsC μ) (hτ : 0 < τ) (m r₁ : ℕ) :
    Renews μ (fwdMin τ m) (stayP μ) 0 r₁ := by
  intro k r _ _ J hJ
  let Q : ℕ → Set SP := fun j => {w | ∀ i ≤ m, j + i ≤ k → w.val (pt τ j) ≤ w.val (pt τ (j + i))}
  have hQ : ∀ j ∈ J, MeasurableSet[past μ (pt τ k)] (Q j) := fun j hj => by
    refine past_forall m fun i _ => ?_
    by_cases hi : j + i ≤ k
    · simpa [hi] using past_le_set hμ (pt_mono τ (hJ j hj).le) (pt_mono τ hi)
    · simp [hi]
  have hE : MeasurableSet[past μ (pt τ k)] (⋂ j ∈ J, (Q j)ᶜ) :=
    Finset.measurableSet_biInter _ fun j hj => (hQ j hj).compl
  have e : fwdMin τ m k ∩ ⋂ j ∈ J, (fwdMin τ m j)ᶜ = (⋂ j ∈ J, (Q j)ᶜ) ∩ fwdMin τ m k := by
    rw [inter_comm]
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    refine and_congr_left fun hw => forall₂_congr fun j hj => not_congr ?_
    constructor
    · exact fun h i hi _ => h i hi
    · intro h i hi
      have hjk := hJ j hj
      rcases le_total (j + i) k with hik | hik
      · exact h i hi hik
      · have h1 := h (k - j) (by omega) (by omega)
        rw [show j + (k - j) = k by omega] at h1
        refine h1.trans ?_
        have h2 := hw (j + i - k) (by omega)
        rwa [show k + (j + i - k) = j + i by omega] at h2
  have hS := (past_stay (τ := τ) hμ r)
  have h2 : MeasurableSet (stay τ r ∩ shift (pt τ r) ⁻¹' stay τ m) :=
    ((past μ).le _ _ hS).inter (measurable_shift _ (measurable_stay hμ m))
  calc stayP μ r * μ (fwdMin τ m k ∩ ⋂ j ∈ J, (fwdMin τ m j)ᶜ)
      = μ (⋂ j ∈ J, (Q j)ᶜ) * μ (stay τ r ∩ shift (pt τ r) ⁻¹' stay τ m) := by
        rw [e, fwdMin_eq, past_future hμ hE (measurable_stay hμ m),
          past_future hμ hS (measurable_stay hμ m), stay_scale hμ hτ, stay_scale hμ hτ]
        ring
    _ = μ ((⋂ j ∈ J, (Q j)ᶜ) ∩ shift (pt τ k) ⁻¹' (stay τ r ∩ shift (pt τ r) ⁻¹' stay τ m)) :=
        (past_future hμ hE h2).symm
    _ ≤ _ := by
        rw [e]
        apply measure_mono
        rintro w ⟨hw, h3, h4⟩
        simp only [stay, mem_ofPred_eq, shift_val, ← pt_add, sub_nonneg] at h3
        have h4' : ∀ j ≤ m, w.val (pt τ (k + r)) ≤ w.val (pt τ (k + r + j)) := by
          intro j hj
          have := h4 j hj
          simp only [shift_val, ← pt_add] at this
          rw [← add_assoc] at this
          linarith
        refine ⟨⟨hw, fun j hj => ?_⟩, h4'⟩
        rcases le_total j r with h | h
        · exact h3 j h
        · refine (h3 r le_rfl).trans ?_
          have := h4' (j - r) (by omega)
          rwa [show k + r + (j - r) = k + j by omega] at this

end CriticalFK.P143
