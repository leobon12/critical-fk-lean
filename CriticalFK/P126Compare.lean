import CriticalFK.P126Paths

/-! Two length elements which are locally proportional, with a continuous positive factor:
one is the weighted variation of the other. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06

/-- Additivity on `[0,1]`. -/
def Additive01 (ℓ : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 → ℓ a b + ℓ b c = ℓ a c

theorem additive_length {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) {p : ℝ → ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ C) : Additive01 (length D p) :=
  fun _ _ _ h0 hab hbc h1 => length_add h hab hbc fun t ht => hp t ⟨h0.trans ht.1, ht.2.trans h1⟩

theorem Additive01.sum {ℓ : ℝ → ℝ → ℝ≥0∞} (h : Additive01 ℓ) (h00 : ∀ a, 0 ≤ a → a ≤ 1 → ℓ a a = 0) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ)
    (h0 : 0 ≤ t 0) (h1 : t n ≤ 1) : ∑ i ∈ Finset.range n, ℓ (t i) (t (i + 1)) = ℓ (t 0) (t n) := by
  induction n with
  | zero => simp [h00 _ h0 h1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih ((ht (Nat.le_succ n)).trans h1)]
    exact h _ _ _ h0 (ht (Nat.zero_le n)) (ht (Nat.le_succ n)) h1

/-- The lower Darboux sums. -/
def darb (ℓ : ℝ → ℝ → ℝ≥0∞) (w : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w u) * ℓ (t i) (t (i + 1))

/-- Fine partitions. -/
theorem exists_fine {a b : ℝ} (hab : a ≤ b) (R : ℝ → ℝ → Prop)
    (H : ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → |s - t₀| < δ → |t - t₀| < δ → R s t) :
    ∃ (n : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = a ∧ t n = b ∧ (∀ i, t i ∈ Icc a b) ∧ ∀ i, R (t i) (t (i + 1)) := by
  choose! δ hδ hR using H
  obtain ⟨t, h0, hm, ⟨n, hn⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c := fun i : Icc a b => Metric.ball i (δ i))
    (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ _ x.2)⟩
  refine ⟨n, fun i => t i, fun i j hij => hm hij, by simp [h0], by simp [hn n le_rfl], fun i => (t i).2, fun i => ?_⟩
  obtain ⟨x, hx⟩ := hc i
  have h1 : t i ≤ t (i + 1) := hm (Nat.le_succ i)
  exact hR _ x.2 _ _ (t i).2 (t (i + 1)).2 h1 (hx (left_mem_Icc.2 h1)) (hx (right_mem_Icc.2 h1))

theorem ofReal_exp_add (a b : ℝ) : ENNReal.ofReal (Real.exp (a + b)) = ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem le_of_exp_mul {x y : ℝ≥0∞} (h : ∀ ε > 0, x ≤ ENNReal.ofReal (Real.exp ε) * y) : x ≤ y := by
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp ε) * y) (𝓝[>] 0) (𝓝 (1 * y)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp 0))) :=
      (ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto 0
    simpa using h2.mono_left nhdsWithin_le_nhds
  rw [one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

/-- **Comparison.** `ℓ₂ = e^φ ℓ₁` near each time, up to factors close to one. -/
theorem darb_eq {ℓ₁ ℓ₂ : ℝ → ℝ → ℝ≥0∞} (h₁ : Additive01 ℓ₁) (h₂ : Additive01 ℓ₂)
    (z₁ : ∀ a, 0 ≤ a → a ≤ 1 → ℓ₁ a a = 0) (z₂ : ∀ a, 0 ≤ a → a ≤ 1 → ℓ₂ a a = 0) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1))
    (H : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → |s - t₀| < δ → |t - t₀| < δ →
      ENNReal.ofReal (Real.exp (φ t₀ - ε)) * ℓ₁ s t ≤ ℓ₂ s t ∧ ℓ₂ s t ≤ ENNReal.ofReal (Real.exp (φ t₀ + ε)) * ℓ₁ s t) :
    ℓ₂ 0 1 = darb ℓ₁ fun t => ENNReal.ofReal (Real.exp (φ t)) := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (φ t)) with hw
  have key : ∀ ε > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → |s - t₀| < δ → |t - t₀| < δ →
      (⨅ u ∈ Icc s t, w u) * ℓ₁ s t ≤ ENNReal.ofReal (Real.exp ε) * ℓ₂ s t ∧
        ℓ₂ s t ≤ ENNReal.ofReal (Real.exp ε) * ((⨅ u ∈ Icc s t, w u) * ℓ₁ s t) := by
    intro ε hε t₀ ht₀
    obtain ⟨δ₁, hδ₁, h1⟩ := H t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.1 hφ t₀ ht₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs ht hst hs' ht' => ?_⟩
    obtain ⟨h3, h4⟩ := h1 s t hs ht hst (hs'.trans_le (min_le_left _ _)) (ht'.trans_le (min_le_left _ _))
    have h5 : ∀ u ∈ Icc s t, |φ u - φ t₀| < ε / 2 := fun u hu => h2 u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ <| by
      have a1 := abs_lt.1 (hs'.trans_le (min_le_right _ _))
      have a2 := abs_lt.1 (ht'.trans_le (min_le_right _ _))
      exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    constructor
    · refine le_trans ?_ (mul_le_mul_right h3 _)
      rw [← mul_assoc, ← ofReal_exp_add]
      gcongr
      refine (iInf₂_le s (left_mem_Icc.2 hst)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      linarith [(abs_lt.1 (h5 s (left_mem_Icc.2 hst))).2]
    · refine h4.trans ?_
      rw [← mul_assoc]
      gcongr
      rw [show φ t₀ + ε / 2 = ε + (φ t₀ - ε / 2) by ring, ofReal_exp_add]
      gcongr
      refine le_iInf₂ fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      linarith [(abs_lt.1 (h5 u hu)).1]
  refine le_antisymm (le_of_exp_mul fun ε hε => ?_) (le_of_exp_mul fun ε hε => ?_)
  · obtain ⟨n, t, hm, h0, hn, hI, hR⟩ := exists_fine zero_le_one _ (key ε hε)
    rw [← h0, ← hn, ← h₂.sum z₂ hm n h0.ge hn.le]
    refine (Finset.sum_le_sum fun i _ => (hR i).2).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    exact le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le hm <| le_iSup_of_le h0 <| le_iSup_of_le hn le_rfl
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hI : ∀ i, i ≤ n → t i ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
    have h3 : ∀ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w u) * ℓ₁ (t i) (t (i + 1)) ≤ ENNReal.ofReal (Real.exp ε) * ℓ₂ (t i) (t (i + 1)) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have hi0 := hI i hi.le
      have hi1 := hI (i + 1) hi
      have hle := ht (Nat.le_succ i)
      obtain ⟨m, s, hm, hs0, hsm, hsI, hR⟩ := exists_fine hle _ fun t₀ h₀ => by
        obtain ⟨δ, hδ, h⟩ := key ε hε t₀ ⟨hi0.1.trans h₀.1, h₀.2.trans hi1.2⟩
        exact ⟨δ, hδ, fun s t hs ht => h s t ⟨hi0.1.trans hs.1, hs.2.trans hi1.2⟩ ⟨hi0.1.trans ht.1, ht.2.trans hi1.2⟩⟩
      have e1 := h₁.sum z₁ hm m (hs0 ▸ hi0.1) (hsm ▸ hi1.2)
      have e2 := h₂.sum z₂ hm m (hs0 ▸ hi0.1) (hsm ▸ hi1.2)
      rw [hs0, hsm] at e1 e2
      rw [← e1, ← e2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => le_trans ?_ (hR j).1
      refine mul_le_mul_left (le_iInf₂ fun u hu => iInf₂_le u ?_) _
      exact ⟨(hsI j).1.trans hu.1, hu.2.trans (hsI (j + 1)).2⟩
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, h₂.sum z₂ ht n h0.ge hn.le, h0, hn]

theorem length_self {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) {p : ℝ → ℂ} {a : ℝ} (ha : p a ∈ C) : length D p a a = 0 := by
  have h1 := length_add h (p := p) (le_refl a) (le_refl a) fun t ht => by rwa [le_antisymm ht.2 ht.1]
  refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_) bot_le
  have e : ∀ i, i ≤ n → t i = a := fun i hi => le_antisymm (hn ▸ ht hi) (h0 ▸ ht (Nat.zero_le i))
  refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
  rw [e i (Finset.mem_range.1 hi).le, e (i + 1) (Finset.mem_range.1 hi), h.self _ ha]

/-- Two length elements which agree near each time agree. -/
theorem length_eq_of_local {C₁ C₂ : Set ℂ} {D₁ D₂ : ℂ → ℂ → ℝ≥0∞} (h₁ : IsTri C₁ D₁) (h₂ : IsTri C₂ D₂) {p q : ℝ → ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ C₁) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ C₂)
    (H : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → |s - t₀| < δ → |t - t₀| < δ →
      length D₁ p s t = length D₂ q s t) : length D₁ p 0 1 = length D₂ q 0 1 := by
  obtain ⟨n, t, hm, h0, hn, -, hR⟩ := exists_fine zero_le_one _ H
  have e1 := (additive_length h₁ hp).sum (fun a h h' => length_self h₁ (hp a ⟨h, h'⟩)) hm n h0.ge hn.le
  have e2 := (additive_length h₂ hq).sum (fun a h h' => length_self h₂ (hq a ⟨h, h'⟩)) hm n h0.ge hn.le
  rw [h0, hn] at e1 e2
  rw [← e1, ← e2]
  exact Finset.sum_congr rfl fun i _ => hR i

/-- The weighted length as a Darboux sum. -/
theorem weightedLength_eq (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) : weightedLength D w p = darb (length D p) fun t => w (p t) := rfl

theorem darb_congr {ℓ ℓ' : ℝ → ℝ → ℝ≥0∞} {w w' : ℝ → ℝ≥0∞} (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ℓ s t = ℓ' s t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = w' t) : darb ℓ w = darb ℓ' w' := by
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 => iSup_congr fun hn => ?_
  have hI : ∀ i, i ≤ n → t i ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h _ _ (hI i hi.le).1 (ht (Nat.le_succ i)) (hI (i + 1) hi).2]
  congr 1
  exact iInf_congr fun u => iInf_congr fun hu => hw u ⟨(hI i hi.le).1.trans hu.1, hu.2.trans (hI (i + 1) hi).2⟩

end CriticalFK.P126
