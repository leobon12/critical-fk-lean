import CriticalFK.P143Times

/-! # P143, part 17. Two independent paths have no common record time: the theorem -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

lemma pt_add_lt {a b : ℕ} {x : ℝ≥0} (h : pt τ a < x) : pt τ (a + b) < x + pt τ b := by
  rw [pt_add]; exact add_lt_add_left h _

/-- A long record at a time inside a cell is seen by the cell. -/
lemma rec_cell {w : SP} {b : Bool} {d : ℝ≥0} {n A k : ℕ} (hd : d = pt τ (n + 1))
    (hτ : 0 < τ) (hA : 1 ≤ A) (h1 : NoLink w.val) (h2 : NoLink (back (pt τ ((A + 3) * (n + 1))) w).val)
    (hk : k ∈ win A n) {t : ℝ≥0} (ht : t ∈ Ioo (pt τ (k - 1)) (pt τ k))
    (hr : LRec b d w.val t) : w ∈ kc b τ n ((A + 3) * (n + 1)) k := by
  have hk' := Finset.mem_Ico.1 hk
  have e : (A + 3) * (n + 1) = A * (n + 1) + 3 * (n + 1) := by ring
  obtain ⟨h, hv, hr⟩ := hr
  cases b
  · simp only [Bool.false_eq_true, if_false] at hr
    change back (pt τ ((A + 3) * (n + 1))) w ∈ cell τ n ((A + 3) * (n + 1) - k + 1)
    set K := (A + 3) * (n + 1) with hK
    have hkK : k + n + 1 ≤ K := by omega
    have htK : t < pt τ K := ht.2.trans_le (pt_mono τ (by omega))
    have hsK : t + d ≤ pt τ K := by
      calc t + d ≤ pt τ k + pt τ (n + 1) := by rw [hd]; exact add_le_add ht.2.le le_rfl
        _ = pt τ (k + (n + 1)) := (pt_add τ _ _).symm
        _ ≤ _ := pt_mono τ (by omega)
    have hback := back_ge hsK w (s := t) (a := h) fun r hr' => hr r hr'.1 hr'.2
    refine mem_cell (s := pt τ K - (t + d)) (t := pt τ K - t) h2 ?_
      (back_Val (zero_le.trans_lt ht.1) htK w hv) hback ?_
    · constructor
      · rw [Nat.add_sub_cancel, ← pt_sub τ (by omega : k ≤ K)]
        exact tsub_lt_tsub_left_of_le (pt_mono τ (by omega)) ht.2
      · rw [show K - k + 1 = K - (k - 1) by omega, ← pt_sub τ (by omega : k - 1 ≤ K)]
        exact tsub_lt_tsub_left_of_le htK.le ht.1
    · intro j hj1 hjn hjk
      rw [show K - k + 1 - j = K - (k - 1 + j) by omega, ← pt_sub τ (by omega : k - 1 + j ≤ K)]
      refine tsub_lt_tsub_left_of_le hsK ?_
      refine (pt_add_lt ht.1).trans_le (add_le_add le_rfl ?_)
      rw [hd]
      exact pt_mono τ (by omega)
  · simp only [if_true] at hr
    change w ∈ cell τ n k
    refine mem_cell (s := t - d) h1 ht hv (fun r hr' => hr r (lt_add_of_tsub_lt_right hr'.1) hr'.2) ?_
    intro j hj1 hjn hjk
    have h3 : t < pt τ (k - j) + d := by
      rw [hd, ← pt_add]
      exact ht.2.trans_le (pt_mono τ (by omega))
    have hp : 0 < pt τ (k - j) := by
      have h5 := Nat.le_mul_of_pos_left (n + 1) (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hA))
      exact (pt_zero τ).symm.trans_lt (pt_strictMono hτ (by omega : 0 < k - j))
    rcases le_total d t with h4 | h4
    · exact (tsub_lt_iff_right h4).2 h3
    · rwa [tsub_eq_zero_of_le h4]

lemma pt_ta (N n : ℕ) : pt (dd N / ((n : ℝ≥0) + 1)) (n + 1) = dd N := by
  rw [pt]; push_cast
  exact mul_div_cancel₀ _ (by positivity)

/-- The events on which two records of length `dd N` occur at one time in `[A d, (A+1) d)`. -/
def commonCells (b b' : Bool) (A N : ℕ) : Set (SP × SP) := ⋂ n : ℕ, ⋃ k ∈ win A n,
  kc b (dd N / ((n : ℝ≥0) + 1)) n ((A + 3) * (n + 1)) k ×ˢ
    kc b' (dd N / ((n : ℝ≥0) + 1)) n ((A + 3) * (n + 1)) k

lemma ae_common (hμ : IsC μ) : ∀ᵐ p ∂μ.prod μ, ∀ b b' A N, 1 ≤ A → p ∉ commonCells b b' A N := by
  simp only [ae_all_iff]
  intro b b' A N hA
  have hτ : ∀ n : ℕ, 0 < dd N / ((n : ℝ≥0) + 1) := fun n => div_pos (dd_pos N) (by positivity)
  exact measure_eq_zero_iff_ae_notMem.1 (common_cells_null hμ hA
    (fun n => kind_all hμ (hτ n) b A n) (fun n => kind_all hμ (hτ n) b' A n))

/-- What is needed of one path. -/
def Good (w : SP) : Prop := NoLink w.val ∧
  (∀ A N n : ℕ, NoLink (back (pt (dd N / ((n : ℝ≥0) + 1)) ((A + 3) * (n + 1))) w).val) ∧
  ∀ N n k : ℕ, 0 < k → ¬ Loc w.val (pt (dd N / ((n : ℝ≥0) + 1)) k)

lemma ae_good (hμ : IsC μ) : ∀ᵐ w ∂μ, Good w := by
  have h1 : ∀ᵐ w ∂μ, NoLink w.val := no_link hμ
  refine h1.and (Filter.Eventually.and ?_ ?_)
  · simp only [ae_all_iff]
    exact fun A N n => (back_preserving hμ _).quasiMeasurePreserving.ae h1
  · simp only [ae_all_iff]
    intro N n k hk
    exact no_fixed_record hμ ((pt_zero _).symm.trans_lt
      (pt_strictMono (div_pos (dd_pos N) (by positivity)) hk))

/-- **No common record time of two independent paths.** -/
theorem no_common_record (hμ : IsC μ) : ∀ᵐ p ∂μ.prod μ, ∀ t > 0,
    ¬ (Loc p.1.val t ∧ Loc p.2.val t) := by
  have := hμ.prob
  filter_upwards [ae_common hμ, Measure.quasiMeasurePreserving_fst.ae (ae_good hμ),
    Measure.quasiMeasurePreserving_snd.ae (ae_good hμ)] with p h0 g1 g2 t ht hL
  obtain ⟨b, N₁, h1⟩ := loc_lrec hL.1
  obtain ⟨b', N₂, h2⟩ := loc_lrec hL.2
  obtain ⟨N₃, h3⟩ := exists_dd ht
  set N := max N₁ (max N₂ N₃)
  have r1 := h1 N (le_max_left _ _)
  have r2 := h2 N ((le_max_left _ _).trans (le_max_right _ _))
  have r3 := h3 N ((le_max_right _ _).trans (le_max_right _ _))
  have hd := dd_pos N
  set A := ⌊t / dd N⌋₊
  have hA : 1 ≤ A := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).2 r3.le)
  refine h0 b b' A N hA (mem_iInter.2 fun n => ?_)
  set τ := dd N / ((n : ℝ≥0) + 1) with hτ'
  have hτ : 0 < τ := div_pos hd (by positivity)
  have hdt : dd N = pt τ (n + 1) := (pt_ta N n).symm
  set m := ⌊t / τ⌋₊
  have m1 : pt τ m ≤ t := (le_div_iff₀ hτ).1 (Nat.floor_le zero_le)
  have m2 : t < pt τ (m + 1) := by
    have := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / τ))
    rw [pt]; push_cast; exact this
  have a1 : pt τ (A * (n + 1)) ≤ t := by
    have : (A : ℝ≥0) * dd N ≤ t := (le_div_iff₀ hd).1 (Nat.floor_le (zero_le (a := t / dd N)))
    refine le_trans (le_of_eq ?_) this
    rw [hdt, pt, pt]; push_cast; ring
  have a2 : t < pt τ ((A + 1) * (n + 1)) := by
    have : t < ((A : ℝ≥0) + 1) * dd N := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (t / dd N))
    refine lt_of_lt_of_eq this ?_
    rw [hdt, pt, pt]; push_cast; ring
  have b1 : A * (n + 1) < m + 1 := (pt_strictMono hτ).lt_iff_lt.1 (a1.trans_lt m2)
  have b2 : m < (A + 1) * (n + 1) := (pt_strictMono hτ).lt_iff_lt.1 (m1.trans_lt a2)
  have hm0 : 0 < m := by
    have := Nat.le_mul_of_pos_left (n + 1) hA
    omega
  have m1' : pt τ m < t := lt_of_le_of_ne m1 fun e => g1.2.2 N n m hm0 (by
    change Loc p.1.val (pt τ m); rw [e]; exact hL.1)
  have hk : m + 1 ∈ win A n := by
    refine Finset.mem_Ico.2 ⟨by omega, ?_⟩
    have : (A + 1) * (n + 1) = A * (n + 1) + (n + 1) := by ring
    omega
  exact mem_iUnion₂.2 ⟨m + 1, hk, rec_cell hdt hτ hA g1.1 (g1.2.1 A N n) hk ⟨m1', m2⟩ r1,
    rec_cell hdt hτ hA g2.1 (g2.2.1 A N n) hk ⟨m1', m2⟩ r2⟩

end CriticalFK.P143
