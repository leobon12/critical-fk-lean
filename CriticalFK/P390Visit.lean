import CriticalFK.P390Hit

/-! P390: from the exit bound at band states to the tail of the number of
band visits, by induction on the horizon. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- Number of entries of a path in a set. -/
def cnt (I : ℕ → Prop) (l : List ℕ) : ℕ := l.countP fun q => decide (I q)

theorem cnt_cons (I : ℕ → Prop) (p : ℕ) (l : List ℕ) :
    cnt I (p :: l) = cnt I l + if I p then 1 else 0 := by
  simp [cnt, List.countP_cons]

/-- Probability of at least `m` visits in the first `n + 1` states. -/
def tail (T : ℕ → ℕ → ℝ≥0∞) (I : ℕ → Prop) (n m p : ℕ) : ℝ≥0∞ :=
  pathSum T n (fun l => if m ≤ cnt I l then 1 else 0) p

variable {T : ℕ → ℕ → ℝ≥0∞} {I : ℕ → Prop}

theorem tail_succ (n m p : ℕ) :
    tail T I (n + 1) m p = ∑' q, T p q * tail T I n (m - if I p then 1 else 0) q := by
  rw [tail, pathSum]
  refine tsum_congr fun q => ?_
  congr 1
  rw [tail]
  congr 1
  funext l
  rw [cnt_cons]
  exact if_congr (by omega) rfl rfl

theorem tail_le_one (hT : ∀ p, ∑' q, T p q = 1) (n m p : ℕ) : tail T I n m p ≤ 1 := by
  rw [← pathSum_one hT n p]
  exact pathSum_mono T n fun l _ => by split_ifs <;> simp

theorem tail_anti (n p : ℕ) {m m' : ℕ} (h : m ≤ m') : tail T I n m' p ≤ tail T I n m p :=
  pathSum_mono T n fun l _ => by
    by_cases h' : m' ≤ cnt I l
    · simp [h', h.trans h']
    · simp [h']

theorem tail_short {n m : ℕ} (h : n + 1 < m) (p : ℕ) : tail T I n m p = 0 := by
  rw [← pathSum_zero T n p]
  refine le_antisymm (pathSum_mono T n fun l hl => ?_) (by rw [pathSum_zero]; exact zero_le)
  have : cnt I l ≤ l.length := List.countP_le_length
  rw [ite_eq_right (by omega)]

theorem tail_dead (h0 : ∀ q, T 0 q = if q = 0 then 1 else 0) (hI : ¬ I 0) (n m : ℕ)
    (hm : 0 < m) : tail T I n m 0 = 0 := by
  rw [tail, pathSum_cemetery h0, ite_eq_right]
  have : cnt I (List.replicate (n + 1) 0) = 0 := by simp [cnt, List.countP_replicate, hI]
  omega

/-- Restart after `L` steps: they contain at most `L` visits. -/
theorem tail_restart (L n m p : ℕ) :
    tail T I (L + n) m p ≤ pathSum T L (fun l => tail T I n (m - L) (l.getLastD 0)) p := by
  induction L generalizing m p with
  | zero => simp [pathSum]
  | succ L ih =>
    rw [show L + 1 + n = (L + n) + 1 by ring, tail_succ,
      pathSum_last T (fun q => tail T I n (m - (L + 1)) q)]
    refine ENNReal.tsum_le_tsum fun q => mul_le_mul_right ?_ _
    calc _ ≤ tail T I (L + n) (m - 1) q := tail_anti _ _ (by split_ifs <;> omega)
      _ ≤ _ := ih _ _
      _ = _ := by rw [Nat.sub_sub, add_comm 1 L]

theorem tail_bound (hT : ∀ p, ∑' q, T p q = 1) (h0 : ∀ q, T 0 q = if q = 0 then 1 else 0)
    (hI : ¬ I 0) {a : ℝ≥0∞} {L : ℕ} (hL : 0 < L)
    (hhit : ∀ p, I p → a ≤ hit T L p) (n m p : ℕ) :
    tail T I n m p ≤ (1 - a) ^ ((m - 1) / L) := by
  induction n using Nat.strong_induction_on generalizing m p with
  | _ n ih =>
    by_cases hm : (m - 1) / L = 0
    · rw [hm, pow_zero]; exact tail_le_one hT n m p
    have hmL : L ≤ m - 1 := by
      by_contra h; exact hm (Nat.div_eq_of_lt (by omega))
    by_cases hp : I p
    · by_cases hn : n < L
      · rw [tail_short (by omega)]; exact zero_le
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      refine (tail_restart L n' m p).trans ?_
      have hle : ∀ l : List ℕ, tail T I n' (m - L) (l.getLastD 0) ≤
          (if l.getLastD 0 = 0 then 0 else 1) * (1 - a) ^ ((m - L - 1) / L) := by
        intro l
        split_ifs with h
        · rw [h, tail_dead h0 hI n' _ (by omega), zero_mul]
        · rw [one_mul]; exact ih n' (by omega) _ _
      refine (pathSum_mono T L fun l _ => hle l).trans ?_
      rw [pathSum_mul]
      have hsum : pathSum T L (fun l => if l.getLastD 0 = 0 then 0 else 1) p + hit T L p = 1 := by
        rw [hit, ← pathSum_add]
        refine Eq.trans ?_ (pathSum_one hT L p)
        congr 1
        funext l
        split_ifs <;> simp
      have hlive : pathSum T L (fun l => if l.getLastD 0 = 0 then 0 else 1) p ≤ 1 - a := by
        have hf : hit T L p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
          (hsum ▸ le_add_self)
        rw [ENNReal.eq_sub_of_add_eq hf hsum]
        exact tsub_le_tsub_left (hhit p hp) _
      have hdiv : (m - 1) / L = (m - L - 1) / L + 1 := by
        rw [show m - 1 = (m - L - 1) + L by omega, Nat.add_div_right _ hL]
      rw [hdiv, pow_succ, mul_comm]
      exact mul_le_mul_right hlive _
    · rcases n with _ | n
      · rw [tail, pathSum, ite_eq_right]
        · exact zero_le
        · simp [cnt, hp]; omega
      · rw [tail_succ, ite_eq_right hp, Nat.sub_zero]
        calc _ ≤ ∑' q, T p q * (1 - a) ^ ((m - 1) / L) :=
              ENNReal.tsum_le_tsum fun q => mul_le_mul_right (ih n (by omega) m q) _
          _ = _ := by rw [ENNReal.tsum_mul_right, hT, one_mul]

/-! The number of visits of an infinite path. -/

theorem cnt_pre_succ (I : ℕ → Prop) (n : ℕ) (x : ℕ → ℕ) :
    cnt I (pre (n + 1) x) = cnt I (pre n x) + if I (x (n + 1)) then 1 else 0 := by
  rw [pre, List.range_succ, List.map_append, cnt, List.countP_append]
  change cnt I (pre n x) + _ = _
  congr 1
  simp [List.countP_cons]

theorem cnt_pre (I : ℕ → Prop) (n : ℕ) (x : ℕ → ℕ) :
    (cnt I (pre n x) : ℝ≥0∞) = ∑ j ∈ Finset.range (n + 1), if I (x j) then 1 else 0 := by
  induction n with
  | zero =>
    have : cnt I (pre 0 x) = if I (x 0) then 1 else 0 := by simp [cnt, pre, List.countP_cons]
    rw [this, Finset.sum_range_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, cnt_pre_succ, Nat.cast_add]
    congr 1
    split_ifs <;> simp

theorem visits_iff (I : ℕ → Prop) (x : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    (m : ℝ≥0∞) ≤ (∑' j, if I (x j) then 1 else 0) ↔ ∃ n, m ≤ cnt I (pre n x) := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have : (∑' j, if I (x j) then (1 : ℝ≥0∞) else 0) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      refine (Finset.sum_le_sum_of_subset (Finset.range_mono n.le_succ)).trans ?_
      rw [← cnt_pre]
      exact_mod_cast Nat.le_sub_one_of_lt (hno n)
    have := h.trans this
    have : m ≤ m - 1 := by exact_mod_cast this
    omega
  · rintro ⟨n, hn⟩
    calc (m : ℝ≥0∞) ≤ (cnt I (pre n x) : ℝ≥0∞) := by exact_mod_cast hn
      _ = _ := cnt_pre I n x
      _ ≤ _ := ENNReal.sum_le_tsum _

theorem cnt_pre_mono (I : ℕ → Prop) (x : ℕ → ℕ) {n n' : ℕ} (h : n ≤ n') :
    cnt I (pre n x) ≤ cnt I (pre n' x) := by
  have : (cnt I (pre n x) : ℝ≥0∞) ≤ cnt I (pre n' x) := by
    rw [cnt_pre, cnt_pre]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact_mod_cast this

theorem visits_bound (hT : ∀ p, ∑' q, T p q = 1) (h0 : ∀ q, T 0 q = if q = 0 then 1 else 0)
    (hI : ¬ I 0) {a : ℝ≥0∞} {L : ℕ} (hL : 0 < L)
    (hhit : ∀ p, I p → a ≤ hit T L p) (m p : ℕ) :
    spineLaw T p {x | (m : ℝ≥0∞) ≤ ∑' j, if I (x j) then 1 else 0} ≤
      (1 - a) ^ ((m - 1) / L) := by
  obtain ⟨hprob, -⟩ := spine_spec hT p
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hset : {x : ℕ → ℕ | (m : ℝ≥0∞) ≤ ∑' j, if I (x j) then 1 else 0} =
      ⋃ n, {x | m ≤ cnt I (pre n x)} := by
    ext x; simpa using visits_iff I x hm
  have hmono : Monotone fun n => {x : ℕ → ℕ | m ≤ cnt I (pre n x)} :=
    fun n n' h x hx => le_trans hx (cnt_pre_mono I x h)
  rw [hset, hmono.measure_iUnion]
  refine iSup_le fun n => le_trans (le_of_eq ?_) (tail_bound hT h0 hI hL hhit n m p)
  have hmeas : MeasurableSet {x : ℕ → ℕ | m ≤ cnt I (pre n x)} := by
    have h := measurable_pre n fun l => if m ≤ cnt I l then 1 else 0
    convert h (measurableSet_singleton 1) using 1
    ext x; simp
  rw [tail, ← lintegral_spine hT p n, ← lintegral_indicator_one hmeas]
  refine lintegral_congr fun x => ?_
  by_cases hx : m ≤ cnt I (pre n x) <;> simp [hx]

end CriticalFK.P390
