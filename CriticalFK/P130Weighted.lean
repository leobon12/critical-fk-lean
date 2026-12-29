import CriticalFK.P126Compare
import CriticalFK.P120Paths

/-! P130: calculus of `S06.weightedLength`: restriction, change of time, reversal, splitting; the
weighted distance of a domain is a pseudo-distance. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P126 CriticalFK.P120

theorem isTri_of_semi {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : SemiMetric U D) : IsTri U D :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- The weighted variation on a time interval. -/
def wl (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = a) (_ : t n = b),
    ∑ i ∈ Finset.range n,
      (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) * length D p (t i) (t (i + 1))

theorem wl_eq (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) :
    weightedLength D w p = wl D w p 0 1 := rfl

/-- Every partition of a part of the interval. -/
theorem sum_le_wl (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : a ≤ t 0) (hn : t n ≤ b) :
    ∑ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) * length D p (t i) (t (i + 1))
      ≤ wl D w p a b := by
  let u : ℕ → ℝ := fun i => if i = 0 then a else if i ≤ n + 1 then t (i - 1) else b
  have hu0 : u 0 = a := by simp [u]
  have hu1 : ∀ i ≤ n, u (i + 1) = t i := by intro i hi; simp [u, hi]
  have hu2 : u (n + 2) = b := by simp [u]
  have hum : Monotone u := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hu0, hu1 0 (Nat.zero_le n)]; exact h0
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rcases Nat.lt_trichotomy k n with hk | hk | hk
      · rw [hu1 k hk.le, hu1 (k + 1) hk]; exact ht (Nat.le_succ k)
      · subst hk; rw [hu1 k le_rfl, hu2]; exact hn
      · have h1 : u (k + 1) = b := by simp [u]; omega
        have h2 : u (k + 1 + 1) = b := by simp [u]; omega
        rw [h1, h2]
  have hle : ∑ i ∈ Finset.range (n + 2),
      (⨅ v ∈ Icc (u i) (u (i + 1)), w (p v)) * length D p (u i) (u (i + 1)) ≤ wl D w p a b := by
    unfold wl
    exact le_iSup_of_le (n + 2) (le_iSup_of_le u (le_iSup_of_le hum
      (le_iSup_of_le hu0 (le_iSup_of_le hu2 le_rfl))))
  refine le_trans ?_ hle
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  refine le_trans (le_of_eq ?_) ((le_self_add).trans le_self_add)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [hu1 i hi.le, hu1 (i + 1) hi]

theorem wl_mono (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b c d : ℝ} (h1 : a ≤ c)
    (h2 : d ≤ b) : wl D w p c d ≤ wl D w p a b := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  exact sum_le_wl D w p n t ht (h0 ▸ h1) (hn ▸ h2)

theorem length_comp_le (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {φ : ℝ → ℝ} (hφ : Monotone φ) (a b : ℝ) :
    length D (fun t => p (φ t)) a b ≤ length D p (φ a) (φ b) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  exact sum_le_length D p n (fun i => φ (t i)) (hφ.comp ht) (by simp [h0]) (by simp [hn])

theorem iInf_comp_le {w : ℂ → ℝ≥0∞} {p : ℝ → ℂ} {φ : ℝ → ℝ} (hc : Continuous φ) {a b : ℝ}
    (hab : a ≤ b) : (⨅ u ∈ Icc a b, w (p (φ u))) ≤ ⨅ u ∈ uIcc (φ a) (φ b), w (p u) := by
  refine le_iInf₂ fun u hu => ?_
  obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc (a := a) (b := b) hc.continuousOn hu
  rw [uIcc_of_le hab] at hv
  exact iInf₂_le v hv

theorem wl_comp_le (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hc : Continuous φ) (a b : ℝ) : wl D w (fun t => p (φ t)) a b ≤ wl D w p (φ a) (φ b) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (sum_le_wl D w p n (fun i => φ (t i)) (hφ.comp ht) (by simp [h0]) (by simp [hn]))
  have h := ht (Nat.le_succ i)
  refine mul_le_mul' ((iInf_comp_le hc h).trans (le_of_eq ?_)) (length_comp_le D p hφ _ _)
  rw [uIcc_of_le (hφ h)]

/-- Reversal of the time. -/
theorem length_rev_le {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric U D) {p : ℝ → ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    length D (fun t => p (1 - t)) a b ≤ length D p (1 - b) (1 - a) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i ≤ n, 1 - t i ∈ Icc (0 : ℝ) 1 := fun i hi => by
    have h1 := ht (Nat.zero_le i); have h2 := ht hi
    constructor <;> linarith
  refine le_trans (le_of_eq ?_) (sum_le_length D p n (fun i => 1 - t (n - i))
    (fun i j hij => by have := ht (Nat.sub_le_sub_left hij n); simp only; linarith)
    (by simp [hn]) (by simp [h0]))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have e1 : n - 1 - i + 1 = n - i := by omega
  have e2 : n - 1 - i = n - (i + 1) := by omega
  simp only
  rw [e1, e2]
  exact hD.2.1 _ (hp _ (hm _ (by omega))) _ (hp _ (hm _ (by omega)))

theorem wl_rev_le {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric U D) (w : ℂ → ℝ≥0∞) {p : ℝ → ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) :
    wl D w (fun t => p (1 - t)) 0 1 ≤ wl D w p 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  refine le_trans ?_ (sum_le_wl D w p n (fun i => 1 - t (n - i))
    (fun i j hij => by have := ht (Nat.sub_le_sub_left hij n); simp only; linarith)
    (by simp [hn]) (by simp [h0]))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have e1 : n - 1 - i + 1 = n - i := by omega
  have e2 : n - 1 - i = n - (i + 1) := by omega
  rw [e1, e2]
  have h := ht (show n - (i + 1) ≤ n - i by omega)
  refine mul_le_mul' ((iInf_comp_le (φ := fun t => 1 - t) (by fun_prop) h).trans (le_of_eq ?_))
    (length_rev_le hD hp (hm _ (by omega)).1 (hm _ (by omega)).2)
  rw [uIcc_comm, uIcc_of_le (by linarith)]

/-- Splitting at an intermediate time. -/
theorem wl_split_le {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric U D) (w : ℂ → ℝ≥0∞) {p : ℝ → ℂ}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hp : ∀ t ∈ Icc a c, p t ∈ U) :
    wl D w p a c ≤ wl D w p a b + wl D w p b c := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i ≤ n, t i ∈ Icc a c := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  refine le_trans ?_ (add_le_add
    (sum_le_wl D w p (a := a) (b := b) n (fun i => min (t i) b)
      (fun i j hij => min_le_min_right _ (ht hij)) (by simp [h0, hab]) (min_le_right _ _))
    (sum_le_wl D w p (a := b) (b := c) n (fun i => max (t i) b)
      (fun i j hij => max_le_max_right _ (ht hij)) (le_max_right _ _) (by simp [hn, hbc])))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have h := ht (Nat.le_succ i)
  have m1 := hm i hi.le
  have m2 := hm (i + 1) hi
  rcases le_total (t (i + 1)) b with hb | hb
  · rw [min_eq_left hb, min_eq_left (h.trans hb)]; exact le_self_add
  · rcases le_total (t i) b with hb' | hb'
    · rw [min_eq_left hb', min_eq_right hb, max_eq_right hb', max_eq_left hb,
        ← length_add (isTri_of_semi hD) hb' hb fun s hs => hp s ⟨m1.1.trans hs.1, hs.2.trans m2.2⟩, mul_add]
      exact add_le_add (mul_le_mul_left (biInf_mono fun u hu => ⟨hu.1, hu.2.trans hb⟩) _)
        (mul_le_mul_left (biInf_mono fun u hu => ⟨hb'.trans hu.1, hu.2⟩) _)
    · rw [max_eq_left hb, max_eq_left hb']; exact le_add_self

theorem length_congr' {D : ℂ → ℂ → ℝ≥0∞} {p q : ℝ → ℂ} {a b : ℝ} (h : ∀ s ∈ Icc a b, p s = q s) :
    length D p a b = length D q a b :=
  P126.length_congr fun s hs t ht _ => by rw [h s hs, h t ht]

theorem wl_congr {D : ℂ → ℂ → ℝ≥0∞} {w w' : ℂ → ℝ≥0∞} {p q : ℝ → ℂ} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, p s = q s) (hw : ∀ s ∈ Icc a b, w (p s) ≤ w' (q s)) :
    wl D w p a b ≤ wl D w' q a b := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_le_wl D w' q n t ht h0.ge hn.le)
  have hi := Finset.mem_range.mp hi
  have hs : ∀ s ∈ Icc (t i) (t (i + 1)), s ∈ Icc a b := fun s hs =>
    ⟨(h0 ▸ ht (Nat.zero_le i)).trans hs.1, hs.2.trans (hn ▸ ht hi)⟩
  exact mul_le_mul' (iInf₂_mono fun s hs' => hw s (hs s hs'))
    (length_congr' fun s hs' => h s (hs s hs')).le

/-- A bounded weight. -/
theorem wl_le_mul {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric U D) {w : ℂ → ℝ≥0∞} {p : ℝ → ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) {c : ℝ≥0∞} (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (p t) ≤ c) :
    weightedLength D w p ≤ c * length D p 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hT := isTri_of_semi hD
  have e := (additive_length hT hp).sum (fun a h h' => length_self hT (hp a ⟨h, h'⟩)) ht n h0.ge hn.le
  rw [h0, hn] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_left ?_ _
  have hi := Finset.mem_range.mp hi
  exact (iInf₂_le (t i) (left_mem_Icc.2 (ht (Nat.le_succ i)))).trans
    (hw _ ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi.le⟩)

theorem wdist_le {U : Set ℂ} (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : InteriorPath U) :
    weightedDistance U D w (p.1 0) (p.1 1) ≤ weightedLength D w p.1 :=
  iInf_le_of_le p (iInf_le_of_le rfl (iInf_le_of_le rfl le_rfl))

theorem exists_path {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {x y : ℂ} {L : ℝ≥0∞}
    (h : weightedDistance U D w x y < L) :
    ∃ p : InteriorPath U, p.1 0 = x ∧ p.1 1 = y ∧ weightedLength D w p.1 < L := by
  simp only [weightedDistance, iInf_lt_iff] at h
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3⟩

/-- Two times of one path. -/
theorem wdist_sub {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (w : ℂ → ℝ≥0∞) (p : InteriorPath U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    weightedDistance U D w (p.1 s) (p.1 t) ≤ weightedLength D w p.1 := by
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  let q : InteriorPath U := ⟨⟨fun r => p.1 (s + r * (t - s)), by fun_prop⟩, fun r hr => p.2 _ (hin r hr)⟩
  have h := wdist_le D w q
  have e0 : q.1 0 = p.1 s := by simp [q]
  have e1 : q.1 1 = p.1 t := by simp [q]
  rw [e0, e1] at h
  refine h.trans ?_
  rw [wl_eq, wl_eq]
  refine (wl_comp_le D w p.1 (φ := fun r => s + r * (t - s)) (fun a b hab => ?_) (by fun_prop) 0 1).trans
    (wl_mono D w _ (by simpa using hs) (by simpa using ht))
  have := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hst)
  simp only; linarith

/-- The weighted distance is a pseudo-distance on the domain. -/
theorem semi_wdist {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric U D) (w : ℂ → ℝ≥0∞) :
    SemiMetric U (weightedDistance U D w) := by
  have hsymm : ∀ x y, weightedDistance U D w x y ≤ weightedDistance U D w y x := by
    intro x y
    refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    let q : InteriorPath U := ⟨⟨fun t => p.1 (1 - t), by fun_prop⟩, fun t ht => p.2 _ (hin t ht)⟩
    have h := wdist_le D w q
    have e0 : q.1 0 = x := by simp [q, h1]
    have e1 : q.1 1 = y := by simp [q, h0]
    rw [e0, e1] at h
    exact h.trans (wl_rev_le hD w p.2)
  refine ⟨fun x hx => ?_, fun x _ y _ => le_antisymm (hsymm x y) (hsymm y x), ?_⟩
  · refine le_antisymm ?_ bot_le
    have h := wdist_le D w (⟨ContinuousMap.const ℝ x, fun _ _ => hx⟩ : InteriorPath U)
    refine h.trans (iSup_le fun n => iSup_le fun t => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    have : length D (ContinuousMap.const ℝ x) (t i) (t (i + 1)) = 0 := by
      refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun _ => ?_) bot_le
      simp [hD.1 x hx]
    exact (congrArg _ this).trans (mul_zero _)
  · intro x _ y hy z _
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
    have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
    obtain ⟨p, p0, p1, hp⟩ := exists_path (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).1.ne hε2)
    obtain ⟨q, q0, q1, hq⟩ := exists_path (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).2.ne hε2)
    let r : C(ℝ, ℂ) := ⟨fun t => p.1 (min (2 * t) 1) + q.1 (max (2 * t - 1) 0) - y, by fun_prop⟩
    have hr1 : ∀ t ≤ (1 / 2 : ℝ), r t = p.1 (min (2 * t) 1) := by
      intro t ht
      have : max (2 * t - 1) 0 = 0 := max_eq_right (by linarith)
      simp [r, this, q0]
    have hr2 : ∀ t ≥ (1 / 2 : ℝ), r t = q.1 (max (2 * t - 1) 0) := by
      intro t ht
      have : min (2 * t) 1 = 1 := min_eq_right (by linarith)
      simp [r, this, p1]
    have hrU : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ U := by
      intro t ht
      rcases le_total t (1 / 2) with h | h
      · rw [hr1 t h]; exact p.2 _ ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
      · rw [hr2 t h]; exact q.2 _ ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
    have h := wdist_le D w (⟨r, hrU⟩ : InteriorPath U)
    have e0 : r 0 = x := by rw [hr1 0 (by norm_num)]; simpa using p0
    have e1 : r 1 = z := by rw [hr2 1 (by norm_num)]; norm_num; exact q1
    simp only [e0, e1] at h
    refine h.trans ((wl_split_le hD w (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) hrU).trans ?_)
    have h1 : wl D w r 0 (1 / 2) ≤ weightedLength D w p.1 := by
      refine (wl_congr (w' := w) (q := fun t => p.1 (min (2 * t) 1)) (fun s hs => hr1 s hs.2)
        fun s hs => by rw [hr1 s hs.2]).trans ?_
      refine (wl_comp_le D w p.1 (φ := fun t => min (2 * t) 1)
        (fun a b hab => min_le_min_right _ (by linarith)) (by fun_prop) 0 (1 / 2)).trans ?_
      exact wl_mono D w _ (by simp) (min_le_right _ _)
    have h2 : wl D w r (1 / 2) 1 ≤ weightedLength D w q.1 := by
      refine (wl_congr (w' := w) (q := fun t => q.1 (max (2 * t - 1) 0)) (fun s hs => hr2 s hs.1)
        fun s hs => by rw [hr2 s hs.1]).trans ?_
      refine (wl_comp_le D w q.1 (φ := fun t => max (2 * t - 1) 0)
        (fun a b hab => max_le_max_right _ (by linarith)) (by fun_prop) (1 / 2) 1).trans ?_
      exact wl_mono D w _ (le_max_right _ _) (by norm_num)
    refine (add_le_add (h1.trans hp.le) (h2.trans hq.le)).trans (le_of_eq ?_)
    rw [add_add_add_comm, ENNReal.add_halves]

end CriticalFK.P130
