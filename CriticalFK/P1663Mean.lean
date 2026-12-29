import CriticalFK.P1663Step

/-! P1663: the mean over the first target. Targets close to an end of an interval are a small part of a wide set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193 S48

/-- The first live label is uniform on the live slots. -/
theorem mean_le {ρ : ℝ} {k : ℕ} {E : Set ℕ} {κ : Measure ℕ} (hκ : Flat k E κ) {a : S12.Address} {D : Finset ℕ}
    (hD : ∀ t, t ∈ D ↔ t ∈ E ∧ 0 < t ∧ t < k) (T : ℕ → ℝ≥0∞)
    (hT : ∀ t ∈ D, ∀ p : List ℕ, (∀ s ∈ p, Dead k s) → loss ρ k κ a (p ++ [t]) ≤ T t) {p : List ℕ} (hp : ∀ s ∈ p, Dead k s) :
    D.card * loss ρ k κ a p ≤ ∑ t ∈ D, T t := by
  have := hκ.1
  obtain ⟨-, θ, h0, h1⟩ := hκ
  let S : ℝ≥0∞ := ⨆ p : {p : List ℕ // ∀ s ∈ p, Dead k s}, loss ρ k κ a p.1
  have hS1 : S ≤ 1 := iSup_le fun p => loss_le_one _ _ _ _ _
  have hDθ : ∀ t ∈ D, κ {t} = θ := fun t ht => by rw [h1 t ((hD t).1 ht).2.2 ((hD t).1 ht).2.1, ite_eq_left ((hD t).1 ht).1]
  have hκD : κ (D : Set ℕ) = D.card * θ := by
    rw [← sum_measure_singleton, Finset.sum_congr rfl hDθ, Finset.sum_const, nsmul_eq_mul]
  have key : ∀ p : List ℕ, (∀ s ∈ p, Dead k s) → loss ρ k κ a p ≤ κ (D : Set ℕ)ᶜ * S + θ * ∑ t ∈ D, T t := by
    intro p hp
    have e : loss ρ k κ a p = ∑' t, κ {t} * loss ρ k κ a (p ++ [t]) := by
      have hF : Measurable fun τ : ℕ → ℕ => lossAt ρ k (slotMode k (put p τ)) a := (lossAt_measurable _ _ _ _).comp (put_measurable p)
      rw [loss, slots_cons κ hF]
      exact tsum_congr fun t => by simp only [loss, put_put]
    have hle : ∀ t, κ {t} * loss ρ k κ a (p ++ [t]) ≤
        (D : Set ℕ)ᶜ.indicator (fun t => κ {t}) t * S + (D : Set ℕ).indicator (fun t => θ * T t) t := by
      intro t
      by_cases ht : t ∈ D
      · rw [indicator_of_notMem (by simpa using ht), indicator_of_mem (by exact ht), zero_mul, zero_add, hDθ t ht]
        exact mul_le_mul_right (hT t ht p hp) _
      · rw [indicator_of_mem (by simpa using ht), indicator_of_notMem (by exact ht), add_zero]
        by_cases hd : Dead k t
        · refine mul_le_mul_right ?_ _
          exact le_iSup (fun p : {p : List ℕ // ∀ s ∈ p, Dead k s} => loss ρ k κ a p.1) ⟨p ++ [t], fun s hs => by
            rcases List.mem_append.1 hs with h | h
            · exact hp s h
            · rwa [List.mem_singleton.1 h]⟩
        · have h2 : 0 < t ∧ t < k := by unfold Dead at hd; omega
          rw [h1 t h2.2 h2.1, ite_eq_right fun h => ht ((hD t).2 ⟨h, h2⟩), zero_mul]; exact zero_le
    rw [e]
    refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete, Finset.mul_sum]
    congr 1
    rw [tsum_eq_sum (s := D) fun t ht => indicator_of_notMem (by simpa using ht) _]
    exact Finset.sum_congr rfl fun t ht => indicator_of_mem (by exact ht) _
  have hS : S ≤ κ (D : Set ℕ)ᶜ * S + θ * ∑ t ∈ D, T t := iSup_le fun p => key p.1 p.2
  have hSt : S ≠ ∞ := (hS1.trans_lt ENNReal.one_lt_top).ne
  have hone : S = κ (D : Set ℕ)ᶜ * S + θ * (D.card * S) := by
    calc S = (κ (D : Set ℕ) + κ (D : Set ℕ)ᶜ) * S := by rw [prob_add_prob_compl .of_discrete, one_mul]
      _ = _ := by rw [hκD]; ring
  have h3 : θ * (D.card * S) ≤ θ * ∑ t ∈ D, T t := by
    refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (measure_ne_top _ _) hSt)).1 (hone.symm.le.trans hS)
  rcases D.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp
  · have hθ : θ ≠ ∞ := by rw [← hDθ t ht]; exact measure_ne_top _ _
    refine le_trans ?_ ((ENNReal.mul_le_mul_iff_right h0 hθ).1 h3)
    exact mul_le_mul_right (le_iSup (fun p : {p : List ℕ // ∀ s ∈ p, Dead k s} => loss ρ k κ a p.1) ⟨p, hp⟩) _

/-- The number of slots at distance less than `r` from `x`. -/
theorem near_card (D : Finset ℕ) (r : ℝ) (x : ℕ) : ((D.filter fun t : ℕ => |(x : ℝ) - t| < r).card : ℝ) ≤ 2 * ⌈r⌉₊ := by
  have h : (D.filter fun t : ℕ => |(x : ℝ) - t| < r) ⊆ Finset.Ico (x + 1 - ⌈r⌉₊) (x + ⌈r⌉₊) := by
    intro t ht
    have h1 := abs_lt.1 (Finset.mem_filter.1 ht).2
    have h2 := Nat.le_ceil r
    rw [Finset.mem_Ico]
    constructor
    · have : (x : ℝ) < t + ⌈r⌉₊ := by linarith
      have : x < t + ⌈r⌉₊ := by exact_mod_cast this
      omega
    · have : (t : ℝ) < x + ⌈r⌉₊ := by linarith
      exact_mod_cast this
  have h1 := Finset.card_le_card h
  rw [Nat.card_Ico] at h1
  have h2 : (D.filter fun t : ℕ => |(x : ℝ) - t| < r).card ≤ 2 * ⌈r⌉₊ := by omega
  exact_mod_cast h2

/-- A target which is not close to an end: the split is not pinched and the other labels have a law as in `StepEstimate`. -/
def Good (n : ℕ) (δ : ℝ) (k : ℕ) (E : Set ℕ) (t : ℕ) : Prop :=
  δ * k ≤ (t - 1 : ℕ) ∧ δ * k ≤ (k - t - 1 : ℕ) ∧ Ends δ k t n E

/-- A union of wide sets is below the perimeter. -/
theorem Broad.sub {ρ : ℝ} {k : ℕ} : ∀ {n : ℕ} {E : Set ℕ}, Broad ρ k n E → E ⊆ Iio k
  | 0, _, h => by rw [show _ = ∅ from h]; exact empty_subset _
  | n+1, _, ⟨F, G, h, hF, hG⟩ => by
    rw [h]
    refine union_subset ?_ hG.sub
    rcases hF with rfl | ⟨A, B, rfl, hAB, -⟩
    · exact empty_subset _
    · exact fun t ⟨i, _, h⟩ => h.trans_le (hAB i).1

/-- One of the sets is wide, so there is a long interval. -/
theorem Broad.long {ρ : ℝ} {k : ℕ} : ∀ {n : ℕ} {E : Set ℕ}, Broad ρ k n E → E.Nonempty →
    ∃ a b : ℕ, a < b ∧ b ≤ k ∧ ρ * k ≤ (b : ℝ) - a ∧ Ico a b ⊆ E
  | 0, _, h, hn => absurd h hn.ne_empty
  | n+1, _, ⟨F, G, h, hF, hG⟩, hn => by
    rcases hF with rfl | ⟨A, B, rfl, hAB, i, hi⟩
    · rw [empty_union] at h
      subst h
      exact hG.long hn
    · exact ⟨A i, B i, hi, (hAB i).1, (hAB i).2.resolve_left (by omega), fun t ht => h ▸ .inl ⟨i, ht.1, ht.2⟩⟩

/-- A target which is not close to finitely many ends is good for the sets. -/
theorem Broad.ends {ρ δ : ℝ} {k : ℕ} (hδ : δ ≤ ρ) : ∀ {n : ℕ} {E : Set ℕ}, Broad ρ k n E →
    ∃ S : Finset ℕ, S.card ≤ 4 * n ∧ ∀ t : ℕ, (∀ x ∈ S, δ * k ≤ |(x : ℝ) - t|) → Ends δ k t n E
  | 0, _, h => ⟨∅, by simp, fun _ _ => h⟩
  | n+1, _, ⟨F, G, h, hF, hG⟩ => by
    obtain ⟨S, hS, hS'⟩ := hG.ends hδ
    rcases hF with rfl | ⟨A, B, rfl, hAB, -⟩
    · exact ⟨S, by omega, fun t ht => ⟨fun _ => 0, fun _ => 0, G, by rw [h]; simp [arcs], fun i => ⟨Nat.zero_le _, .inl le_rfl⟩, hS' t ht⟩⟩
    · refine ⟨S ∪ ({A 0, A 1} ∪ {B 0, B 1}), ?_, fun t ht => ⟨A, B, G, h, fun i => ⟨(hAB i).1, (hAB i).2.imp_right fun h2 =>
        ⟨(mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg k)).trans h2, ht _ ?_, ht _ ?_⟩⟩, hS' t fun x hx => ht x (Finset.mem_union_left _ hx)⟩⟩
      · have h1 := Finset.card_union_le S ({A 0, A 1} ∪ {B 0, B 1})
        have h2 := Finset.card_union_le ({A 0, A 1} : Finset ℕ) {B 0, B 1}
        have h3 := Finset.card_le_two (a := A 0) (b := A 1)
        have h4 := Finset.card_le_two (a := B 0) (b := B 1)
        omega
      · fin_cases i <;> simp
      · fin_cases i <;> simp

/-- The possible targets of an entry: a union of wide sets. -/
def Range (n : ℕ) (ρ : ℝ) (k : ℕ) (E : Set ℕ) : Prop := Broad ρ k n E ∧ E.Nonempty

theorem sub_real {δ : ℝ} {k t : ℕ} (hk : 1 ≤ δ * k) (h1 : 2 * δ * k ≤ t) (h2 : 2 * δ * k ≤ (k : ℝ) - t) :
    0 < t ∧ t < k ∧ δ * k ≤ (t - 1 : ℕ) ∧ δ * k ≤ (k - t - 1 : ℕ) := by
  have h3 : 0 < t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  have h4 : t < k := by
    have : (t : ℝ) < k := by linarith
    exact_mod_cast this
  refine ⟨h3, h4, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  · rw [Nat.cast_sub (by omega), Nat.cast_sub h4.le]; push_cast; linarith

/-- **Mean over the first target.** -/
theorem average (n : ℕ) {ρ₀ : ℝ} (h0 : 0 < ρ₀) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (ρ : ℝ) (a : S12.Address) (E : Set ℕ) (κ : Measure ℕ) (c : ℝ≥0∞), Range n ρ₀ k E → Flat k E κ →
    (∀ t, 0 < t → t < k → t ∈ E → Good n δ k E t → ∀ p : List ℕ, (∀ s ∈ p, Dead k s) → loss ρ k κ a (p ++ [t]) ≤ c) →
    ∀ p : List ℕ, (∀ s ∈ p, Dead k s) → loss ρ k κ a p ≤ c + η := by
  obtain ⟨e, he0, he1, heη⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ENNReal.ofReal e ≤ η := by
    obtain ⟨x, hx, hx'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    refine ⟨min x 1, lt_min (by exact_mod_cast hx) one_pos, min_le_right _ _, ?_⟩
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    rw [ENNReal.ofReal_coe_nnreal]; exact hx'.le
  let m : ℝ := min ρ₀ 1
  have hm : 0 < m := lt_min h0 one_pos
  have hm0 : m ≤ ρ₀ := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  -- there are at most `4 n + 2` ends, and `r k` is the distance which has to be kept
  let C : ℝ := 8 * n + 4
  have hC : 4 ≤ C := by simp only [C]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hem : 0 < e * m := mul_pos he0 hm
  have hem0 : e * m ≤ ρ₀ := (mul_le_of_le_one_left hm.le he1).trans hm0
  have hem1 : e * m ≤ 1 := (mul_le_of_le_one_left hm.le he1).trans hm1
  let r : ℝ := e * m / (2 * C)
  have hr : 0 < r := by positivity
  have hrC : 2 * (C * r) = e * m := by simp only [r]; field_simp
  have hr8 : 8 * r ≤ e * m := by nlinarith
  refine ⟨r / 2, by positivity, by linarith, ⌈2 * (C + 1) / (e * m) + 2 / r⌉₊, fun k hk ρ a E κ c hE hκ hgood p hp => ?_⟩
  have hk1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hk)
  have hk2 : 2 * (C + 1) ≤ e * m * k := by
    have : 2 * (C + 1) / (e * m) ≤ k := by linarith [show 0 < 2 / r by positivity]
    rwa [div_le_iff₀' hem] at this
  have hk3 : 2 ≤ r * k := by
    have : 2 / r ≤ k := by linarith [show 0 < 2 * (C + 1) / (e * m) by positivity]
    rwa [div_le_iff₀' hr] at this
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hrk : 2 * (C * (r * k)) = e * m * k := by rw [← hrC]; ring
  obtain ⟨hE, hne⟩ := hE
  have hsub := hE.sub
  obtain ⟨S, hS, hends⟩ := hE.ends (δ := r / 2) (by linarith)
  let D : Finset ℕ := (Finset.range k).filter fun t => t ∈ E ∧ 0 < t
  have hD : ∀ t, t ∈ D ↔ t ∈ E ∧ 0 < t ∧ t < k := fun t => by
    simp only [D, Finset.mem_filter, Finset.mem_range]; tauto
  let N : ℕ → Finset ℕ := fun x => D.filter fun t : ℕ => |(x : ℝ) - t| < r * k
  let S' : Finset ℕ := S ∪ {0, k}
  let bad : Finset ℕ := S'.biUnion N
  have hN : ∀ x, ((N x).card : ℝ) ≤ 2 * (r * k + 1) := fun x => by
    refine (near_card D (r * k) x).trans ?_
    have := (Nat.ceil_lt_add_one (show 0 ≤ r * k by positivity)).le
    linarith
  have hbad : (bad.card : ℝ) ≤ C * (r * k + 1) := by
    have h1 : (bad.card : ℝ) ≤ ∑ x ∈ S', ((N x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have h2 : (S'.card : ℝ) ≤ 4 * n + 2 := by
      have h3 := Finset.card_union_le S ({0, k} : Finset ℕ)
      have h4 := Finset.card_le_two (a := 0) (b := k)
      have h5 : S'.card ≤ 4 * n + 2 := by simp only [S']; omega
      exact_mod_cast h5
    calc (bad.card : ℝ) ≤ ∑ x ∈ S', ((N x).card : ℝ) := h1
      _ ≤ ∑ _x ∈ S', 2 * (r * k + 1) := Finset.sum_le_sum fun x _ => hN x
      _ = S'.card * (2 * (r * k + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * n + 2) * (2 * (r * k + 1)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by simp only [C]; ring
  have hcard : ρ₀ * k - 1 ≤ D.card := by
    obtain ⟨x, y, hxy, hyk, hlong, hin⟩ := hE.long hne
    have h1 : Finset.Ico (x + 1) y ⊆ D := fun t ht => by
      have h2 := Finset.mem_Ico.1 ht
      exact (hD t).2 ⟨hin ⟨by omega, h2.2⟩, by omega, by omega⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Ico] at h2
    have h4 : y ≤ D.card + (x + 1) := by omega
    have h5 : (y : ℝ) ≤ D.card + (x + 1) := by exact_mod_cast h4
    linarith
  have hratio : (bad.card : ℝ) ≤ e * D.card := by
    have h1 : e * (ρ₀ * k - 1) ≤ e * D.card := mul_le_mul_of_nonneg_left hcard he0.le
    have h2 : e * m * k ≤ e * (ρ₀ * k) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm0 hk0) he0.le
    nlinarith
  have hDpos : (0 : ℝ) < D.card := by
    have : e * m * k ≤ ρ₀ * k := mul_le_mul_of_nonneg_right hem0 hk0
    linarith
  -- targets which are not close to an end are good
  have hT := mean_le (ρ := ρ) hκ (a := a) hD (fun t => if t ∈ bad then 1 else c) (fun t ht p hp => by
    have := hκ.1
    split_ifs with hb
    · exact loss_le_one _ _ _ _ _
    · have hfar : ∀ x ∈ S', r * k ≤ |(x : ℝ) - t| := fun x hx => by
        by_contra hc
        exact hb (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨ht, not_le.1 hc⟩⟩)
      obtain ⟨ht1, ht2, ht3⟩ := (hD t).1 ht
      have h1 := hfar 0 (by simp [S'])
      have h2 := hfar k (by simp [S'])
      have h3 : (t : ℝ) ≤ k := by exact_mod_cast ht3.le
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg t)] at h1
      rw [abs_of_nonneg (by linarith)] at h2
      obtain ⟨-, -, h4, h5⟩ := sub_real (δ := r / 2) (k := k) (t := t) (by linarith) (by linarith) (by linarith)
      exact hgood t ht2 ht3 ht1 ⟨h4, h5, hends t fun x hx => le_trans (by linarith) (hfar x (Finset.mem_union_left _ hx))⟩ p hp) hp
  have hsum : ∑ t ∈ D, (if t ∈ bad then (1 : ℝ≥0∞) else c) ≤ D.card * (c + ENNReal.ofReal e) := by
    calc _ ≤ ∑ t ∈ D, ((if t ∈ bad then (1 : ℝ≥0∞) else 0) + c) := Finset.sum_le_sum fun t _ => by split_ifs <;> simp
      _ = ((D.filter fun t => t ∈ bad).card : ℝ≥0∞) + D.card * c := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (e * D.card) + D.card * c := by
        refine add_le_add ?_ le_rfl
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hratio)
        exact_mod_cast Finset.card_le_card fun t ht => (Finset.mem_filter.1 ht).2
      _ = _ := by rw [ENNReal.ofReal_mul he0.le, ENNReal.ofReal_natCast]; ring
  have hD0 : (D.card : ℝ≥0∞) ≠ 0 := by
    have : D.card ≠ 0 := by rintro h; rw [h] at hDpos; simp at hDpos
    exact_mod_cast this
  exact ((ENNReal.mul_le_mul_iff_right hD0 (ENNReal.natCast_ne_top _)).1 (hT.trans hsum)).trans (add_le_add le_rfl heη)

end CriticalFK.P1663
