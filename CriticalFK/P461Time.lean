import CriticalFK.S44StatementsMap

/-! P461, part 3: the calculus of the slow time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal
namespace CriticalFK.P461
open S44
open scoped Classical

variable {h : HField}

theorem summable_pause : Summable pauseLen := by
  have := (summable_geometric_two).mul_left (1 / 2 : ℝ)
  refine this.congr fun n => ?_
  rw [pauseLen, pow_succ']

theorem tsum_pause : ∑' n, pauseLen n = 1 := by
  refine Eq.trans (tsum_congr fun n => ?_) (tsum_geometric_two' (1 : ℝ))
  simp [pauseLen, pow_succ', div_eq_mul_inv]

theorem ite_pause_nonneg (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : 0 ≤ if p n then pauseLen n else 0 := by
  split_ifs; exacts [(pauseLen_pos n).le, le_rfl]

theorem ite_pause_le (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : (if p n then pauseLen n else 0) ≤ pauseLen n := by
  split_ifs; exacts [le_rfl, (pauseLen_pos n).le]

theorem summable_ite (p : ℕ → Prop) [DecidablePred p] : Summable fun n => if p n then pauseLen n else 0 :=
  summable_pause.of_nonneg_of_le (ite_pause_nonneg p) (ite_pause_le p)

theorem tsum_ite_mono {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ n, p n → q n) :
    ∑' n, (if p n then pauseLen n else 0) ≤ ∑' n, if q n then pauseLen n else 0 := by
  refine (summable_ite p).tsum_le_tsum (fun n => ?_) (summable_ite q)
  by_cases hp : p n
  · rw [ite_eq_left hp, ite_eq_left (hpq n hp)]
  · rw [ite_eq_right hp]; exact ite_pause_nonneg q n

theorem le_slowBefore (u : ℝ≥0) : (u : ℝ) ≤ slowBefore h u :=
  le_add_of_nonneg_right (tsum_nonneg (ite_pause_nonneg fun n => Met h n ∧ contact h n < u))

theorem slowBefore_le (u : ℝ≥0) : slowBefore h u ≤ slowAfter h u :=
  add_le_add_right (tsum_ite_mono (p := fun n => Met h n ∧ contact h n < u) (q := fun n => Met h n ∧ contact h n ≤ u)
    fun _ hn => ⟨hn.1, hn.2.le⟩) _

theorem slowAfter_le (u : ℝ≥0) : slowAfter h u ≤ u + 1 := by
  refine add_le_add_right ?_ _
  rw [← tsum_pause]
  exact (summable_ite fun n => Met h n ∧ contact h n ≤ u).tsum_le_tsum (ite_pause_le _) summable_pause

theorem slowAfter_lt {u v : ℝ≥0} (huv : u < v) : slowAfter h u < slowBefore h v :=
  add_lt_add_of_lt_of_le (NNReal.coe_lt_coe.2 huv) (tsum_ite_mono (p := fun n => Met h n ∧ contact h n ≤ u)
    (q := fun n => Met h n ∧ contact h n < v) fun _ hn => ⟨hn.1, hn.2.trans_lt huv⟩)

theorem slowBefore_zero : slowBefore h 0 = 0 := by simp [slowBefore]

theorem slowAfter_eq {u : ℝ≥0} (hu : ∀ n, Met h n → contact h n ≠ u) : slowAfter h u = slowBefore h u := by
  unfold slowAfter slowBefore
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hn : Met h n
  · simp only [hn, true_and, (hu n hn).le_iff_lt]
  · simp only [hn, false_and]

/-- Different met loops have different contacts. -/
def Sep (h : HField) : Prop := ∀ n m, Met h n → Met h m → contact h n = contact h m → n = m

theorem slowAfter_contact (hs : Sep h) {n : ℕ} (hn : Met h n) :
    slowAfter h (contact h n) = slowBefore h (contact h n) + pauseLen n := by
  unfold slowAfter slowBefore
  rw [add_assoc]
  congr 1
  have e : ∀ m, (if Met h m ∧ contact h m ≤ contact h n then pauseLen m else 0) =
      (if Met h m ∧ contact h m < contact h n then pauseLen m else 0) + if m = n then pauseLen m else 0 := fun m => by
    by_cases hm : Met h m
    · rcases eq_or_ne m n with rfl | hne
      · simp [hm]
      · have : contact h m ≠ contact h n := fun he => hne (hs m n hm hn he)
        simp only [hm, true_and, this.le_iff_lt, hne, ite_false, add_zero]
    · have : m ≠ n := fun he => hm (he ▸ hn)
      simp [hm, this]
  rw [tsum_congr e, (summable_ite fun m => Met h m ∧ contact h m < contact h n).tsum_add (summable_ite fun m => m = n), tsum_ite_eq]

theorem tendsto_right (u : ℝ≥0) : Tendsto (slowAfter h) (𝓝[>] u) (𝓝 (slowAfter h u)) := by
  refine ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).add ?_
  refine tendsto_tsum_of_dominated_convergence summable_pause (fun n => ?_)
    (Eventually.of_forall fun v n => by
      rw [Real.norm_of_nonneg (ite_pause_nonneg (fun n => Met h n ∧ contact h n ≤ v) n)]
      exact ite_pause_le (fun n => Met h n ∧ contact h n ≤ v) n)
  refine tendsto_const_nhds.congr' ?_
  by_cases hn : contact h n ≤ u
  · filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [hn, hn.trans (le_of_lt hv)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hn))] with v hv
    simp only [hn, not_le.2 (mem_Iio.1 hv)]

theorem tendsto_left (u : ℝ≥0) : Tendsto (slowAfter h) (𝓝[<] u) (𝓝 (slowBefore h u)) := by
  refine ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).add ?_
  refine tendsto_tsum_of_dominated_convergence summable_pause (fun n => ?_)
    (Eventually.of_forall fun v n => by
      rw [Real.norm_of_nonneg (ite_pause_nonneg (fun n => Met h n ∧ contact h n ≤ v) n)]
      exact ite_pause_le (fun n => Met h n ∧ contact h n ≤ v) n)
  refine tendsto_const_nhds.congr' ?_
  by_cases hn : contact h n < u
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hn)] with v hv
    simp only [hn, (mem_Ioi.1 hv).le]
  · filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [hn, not_le.2 (lt_of_lt_of_le hv (not_lt.1 hn))]

/-- The slow time of a trunk time, before and after the pause. -/
def sB (h : HField) (u : ℝ≥0) : ℝ≥0 := ⟨slowBefore h u, u.2.trans (le_slowBefore u)⟩
def sA (h : HField) (u : ℝ≥0) : ℝ≥0 := ⟨slowAfter h u, (u.2.trans (le_slowBefore u)).trans (slowBefore_le u)⟩

theorem sB_le_sA (u : ℝ≥0) : sB h u ≤ sA h u := slowBefore_le (h := h) u
theorem sA_lt_sB {u v : ℝ≥0} (huv : u < v) : sA h u < sB h v := slowAfter_lt (h := h) huv
theorem sB_zero : sB h 0 = 0 := NNReal.eq slowBefore_zero
theorem le_sB (u : ℝ≥0) : u ≤ sB h u := le_slowBefore (h := h) u
theorem sB_strictMono : StrictMono (sB h) := fun _ _ huv => (sB_le_sA _).trans_lt (sA_lt_sB huv)
theorem sA_strictMono : StrictMono (sA h) := fun _ _ huv => (sA_lt_sB huv).trans_le (sB_le_sA _)
theorem sA_le (u : ℝ≥0) : sA h u ≤ u + 1 := slowAfter_le (h := h) u

theorem slowTrunk_spec (r : ℝ≥0) : sB h (slowTrunk h r) ≤ r ∧ r ≤ sA h (slowTrunk h r) := by
  set S : Set ℝ≥0 := {u | (r : ℝ) ≤ slowAfter h u} with hS
  have hne : S.Nonempty := ⟨r, (le_slowBefore r).trans (slowBefore_le r)⟩
  have hT : slowTrunk h r = sInf S := rfl
  constructor
  · rw [hT]
    rcases eq_or_ne (sInf S) 0 with h0 | h0
    · rw [h0, sB_zero]; exact zero_le
    · have : NeBot (𝓝[<] sInf S) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      refine NNReal.coe_le_coe.1 (le_of_tendsto (tendsto_left (h := h) (sInf S)) ?_)
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (not_le.1 fun hle => notMem_of_lt_csInf hv (OrderBot.bddBelow S) hle).le
  · rw [hT]
    refine NNReal.coe_le_coe.1 (ge_of_tendsto (tendsto_right (h := h) (sInf S)) ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt hne hv
    exact hw.trans (NNReal.coe_le_coe.2 (sA_strictMono.monotone hwv.le))

theorem slowTrunk_eq {r u : ℝ≥0} (h1 : sB h u ≤ r) (h2 : r ≤ sA h u) : slowTrunk h r = u := by
  obtain ⟨h3, h4⟩ := slowTrunk_spec (h := h) r
  rcases lt_trichotomy (slowTrunk h r) u with hlt | he | hlt
  · exact absurd ((h4.trans_lt (sA_lt_sB hlt)).trans_le h1) (lt_irrefl _)
  · exact he
  · exact absurd ((h2.trans_lt (sA_lt_sB hlt)).trans_le h3) (lt_irrefl _)

theorem slowTrunk_sB (u : ℝ≥0) : slowTrunk h (sB h u) = u := slowTrunk_eq le_rfl (sB_le_sA u)
theorem slowTrunk_sA (u : ℝ≥0) : slowTrunk h (sA h u) = u := slowTrunk_eq (sB_le_sA u) le_rfl
theorem slowTrunk_zero : slowTrunk h 0 = 0 := by rw [← sB_zero (h := h), slowTrunk_sB, sB_zero]

theorem slowTrunk_mono : Monotone (slowTrunk h) := fun r r' hr => by
  by_contra hlt
  have := (slowTrunk_spec (h := h) r').2.trans_lt (sA_lt_sB (not_le.1 hlt))
  exact absurd ((this.trans_le (slowTrunk_spec (h := h) r).1).trans_le hr) (lt_irrefl _)

theorem slowTrunk_surjective : Function.Surjective (slowTrunk h) := fun u => ⟨_, slowTrunk_sB u⟩

theorem slowTrunk_continuous : Continuous (slowTrunk h) := slowTrunk_mono.continuous_of_surjective slowTrunk_surjective

theorem le_slowTrunk (r : ℝ≥0) : r ≤ slowTrunk h r + 1 := (slowTrunk_spec r).2.trans (sA_le _)

theorem slowTrunk_tendsto : Tendsto (slowTrunk h) atTop atTop := by
  refine slowTrunk_mono.tendsto_atTop_atTop fun u => ⟨sB h u, (slowTrunk_sB u).ge⟩

/-! ### The tours -/

/-- Start and end of the tour of the loop `n` in slow time. -/
def tS (h : HField) (n : ℕ) : ℝ≥0 := sB h (contact h n)
def tE (h : HField) (n : ℕ) : ℝ≥0 := sA h (contact h n)

theorem tE_eq (hs : Sep h) {n : ℕ} (hn : Met h n) : (tE h n : ℝ) = tS h n + pauseLen n := slowAfter_contact hs hn
theorem tS_lt_tE (hs : Sep h) {n : ℕ} (hn : Met h n) : tS h n < tE h n :=
  NNReal.coe_lt_coe.1 (by rw [tE_eq hs hn]; exact lt_add_of_pos_right _ (pauseLen_pos n))

theorem slowTrunk_tour {n : ℕ} {r : ℝ≥0} (hr : r ∈ Icc (tS h n) (tE h n)) : slowTrunk h r = contact h n :=
  slowTrunk_eq hr.1 hr.2

theorem mem_tour_iff {n : ℕ} {r : ℝ≥0} : r ∈ Icc (tS h n) (tE h n) ↔ slowTrunk h r = contact h n :=
  ⟨slowTrunk_tour, fun he => by have := slowTrunk_spec (h := h) r; rw [he] at this; exact this⟩

theorem slow_tour (hs : Sep h) {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : r ∈ Icc (tS h n) (tE h n)) :
    slow h r = loopRun h n ((r - tS h n) / pauseLen n) := by
  have hT := slowTrunk_tour hr
  have H : ∃ m, Met h m ∧ contact h m = slowTrunk h r := ⟨n, hn, hT.symm⟩
  have hf : Nat.find H = n := by
    have := Nat.find_spec H
    exact hs _ _ this.1 hn (this.2.trans hT)
  unfold slow
  rw [dite_eq_left H, hf, hT]
  rfl

theorem slow_off {r : ℝ≥0} (hr : ∀ n, Met h n → contact h n ≠ slowTrunk h r) : slow h r = trunkAt h (slowTrunk h r) := by
  unfold slow
  rw [dite_eq_right]
  rintro ⟨n, hn, he⟩
  exact hr n hn he

end CriticalFK.P461
