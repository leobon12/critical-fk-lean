import CriticalFK.S06DefsEstimates

/-! P120: concatenation, reversal and restriction of paths for `S06.length`, and the
forced crossing of a separating circuit. Only a pseudo-distance on `U` is needed. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P120
open CriticalFK.S06

/-- The three clauses of `InteriorMetric` which the path calculus uses. -/
def SemiMetric (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) : Prop :=
  (∀ x ∈ U, D x x = 0) ∧ (∀ x ∈ U, ∀ y ∈ U, D x y = D y x) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x z ≤ D x y + D y z)

theorem semiMetric_of_interior {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : InteriorMetric U D) :
    SemiMetric U D := ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- `x` and `y` are joined inside `U` by a path of length at most `L`. -/
def Conn (D : ℂ → ℂ → ℝ≥0∞) (U : Set ℂ) (x y : ℂ) (L : ℝ≥0∞) : Prop :=
  ∃ p : InteriorPath U, p.1 0 = x ∧ p.1 1 = y ∧ length D p.1 0 1 ≤ L

theorem Conn.mono {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} {x y : ℂ} {L L' : ℝ≥0∞}
    (h : Conn D U x y L) (hL : L ≤ L') : Conn D U x y L' := by
  obtain ⟨p, h0, h1, h2⟩ := h
  exact ⟨p, h0, h1, h2.trans hL⟩

/-- Every finite partition of a subinterval gives a lower bound of the length. -/
theorem sum_le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : a ≤ t 0) (hn : t n ≤ b) :
    ∑ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1))) ≤ length D p a b := by
  let u : ℕ → ℝ := fun i => if i = 0 then a else if i ≤ n + 1 then t (i - 1) else b
  have hu0 : u 0 = a := by simp [u]
  have hu1 : ∀ i ≤ n, u (i + 1) = t i := by intro i hi; simp [u, hi]
  have hu2 : u (n + 2) = b := by simp [u]
  have hum : Monotone u := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hu0, hu1 0 (Nat.zero_le n)]; exact h0
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
      simp only [Nat.zero_add] at *
      rcases Nat.lt_trichotomy k n with hk | hk | hk
      · rw [hu1 k hk.le, hu1 (k + 1) hk]; exact ht (Nat.le_succ k)
      · subst hk; rw [hu1 k le_rfl, hu2]; exact hn
      · have h1 : u (k + 1) = b := by simp [u]; omega
        have h2 : u (k + 1 + 1) = b := by simp [u]; omega
        rw [h1, h2]
  have hle : ∑ i ∈ Finset.range (n + 2), D (p (u i)) (p (u (i + 1))) ≤ length D p a b := by
    unfold length
    exact le_iSup_of_le (n + 2) (le_iSup_of_le u (le_iSup_of_le hum
      (le_iSup_of_le hu0 (le_iSup_of_le hu2 le_rfl))))
  refine le_trans ?_ hle
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  refine le_trans (le_of_eq ?_) ((le_self_add).trans le_self_add)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [hu1 i hi.le, hu1 (i + 1) hi]

theorem Conn.symm {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} (hD : SemiMetric U D) {x y : ℂ} {L : ℝ≥0∞}
    (h : Conn D U x y L) : Conn D U y x L := by
  obtain ⟨p, h0, h1, h2⟩ := h
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨⟨fun t => p.1 (1 - t), by fun_prop⟩, fun t ht => p.2 _ (hin t ht)⟩,
    by simpa using h1, by simpa using h0, le_trans ?_ h2⟩
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun ht0 => iSup_le fun htn => ?_
  have hm : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨ht0 ▸ ht (Nat.zero_le i), htn ▸ ht hi⟩
  refine le_trans (le_of_eq ?_) (sum_le_length D p.1 n (fun i => 1 - t (n - i))
    (fun i j hij => by have := ht (Nat.sub_le_sub_left hij n); simp only; linarith)
    (by simp [htn]) (by simp [ht0]))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have e1 : n - 1 - i + 1 = n - i := by omega
  have e2 : n - 1 - i = n - (i + 1) := by omega
  simp only [ContinuousMap.coe_mk]
  rw [e1, e2]
  exact hD.2.1 _ (p.2 _ (hin _ (hm _ (by omega)))) _ (p.2 _ (hin _ (hm _ (by omega))))

/-- A piece of a path, in either direction, costs at most the whole path. -/
theorem conn_sub {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} (hD : SemiMetric U D) (p : InteriorPath U)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Conn D U (p.1 s) (p.1 t) (length D p.1 0 1) := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm hD
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.1, hs.1], by nlinarith [hr.2, ht.2]⟩
  refine ⟨⟨⟨fun r => p.1 (s + r * (t - s)), by fun_prop⟩, fun r hr => p.2 _ (hin r hr)⟩,
    by simp, by simp, ?_⟩
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun hu0 => iSup_le fun hun => ?_
  refine sum_le_length D p.1 n (fun i => s + u i * (t - s)) (fun i j hij => ?_) ?_ ?_
  · have := mul_le_mul_of_nonneg_right (hu hij) (sub_nonneg.mpr hst)
    simp only; linarith
  · simpa [hu0] using hs.1
  · simpa [hun] using ht.2

theorem Conn.trans {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} (hD : SemiMetric U D) {x y z : ℂ}
    {L M : ℝ≥0∞} (h : Conn D U x y L) (h' : Conn D U y z M) : Conn D U x z (L + M) := by
  obtain ⟨p, p0, p1, hp⟩ := h
  obtain ⟨q, q0, q1, hq⟩ := h'
  let r : C(ℝ, ℂ) := ⟨fun t => p.1 (min (2 * t) 1) + q.1 (max (2 * t - 1) 0) - y, by fun_prop⟩
  have hr1 : ∀ t ≤ (1 / 2 : ℝ), r t = p.1 (min (2 * t) 1) := by
    intro t ht
    have : max (2 * t - 1) 0 = 0 := max_eq_right (by linarith)
    simp [r, this, q0]
  have hr2 : ∀ t ≥ (1 / 2 : ℝ), r t = q.1 (max (2 * t - 1) 0) := by
    intro t ht
    have : min (2 * t) 1 = 1 := min_eq_right (by linarith)
    simp [r, this, p1]
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, max (2 * t - 1) 0 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  refine ⟨⟨r, fun t ht => ?_⟩, ?_, ?_, le_trans ?_ (add_le_add hp hq)⟩
  · rcases le_total t (1 / 2) with h | h
    · rw [hr1 t h]; exact p.2 _ (ha t ht)
    · rw [hr2 t h]; exact q.2 _ (hb t ht)
  · change r 0 = x
    rw [hr1 0 (by norm_num)]; simpa using p0
  · change r 1 = z
    rw [hr2 1 (by norm_num)]; norm_num; exact q1
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun hu0 => iSup_le fun hun => ?_
  have hm : ∀ i ≤ n, u i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨hu0 ▸ hu (Nat.zero_le i), hun ▸ hu hi⟩
  refine le_trans ?_ (add_le_add
    (sum_le_length D p.1 (a := 0) (b := 1) n (fun i => min (2 * u i) 1)
      (fun i j hij => min_le_min_right _ (by linarith [hu hij])) (by simp [hu0]) (min_le_right _ _))
    (sum_le_length D q.1 (a := 0) (b := 1) n (fun i => max (2 * u i - 1) 0)
      (fun i j hij => max_le_max_right _ (by linarith [hu hij])) (le_max_right _ _)
      (by simp only [hun]; norm_num)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have m1 := hm i hi.le
  have m2 := hm (i + 1) hi
  have h12 := hu (Nat.le_succ i)
  change D (r (u i)) (r (u (i + 1))) ≤ _
  rcases le_total (u (i + 1)) (1 / 2) with h | h
  · rw [hr1 _ h, hr1 _ (h12.trans h)]; exact le_self_add
  · rcases le_total (u i) (1 / 2) with h' | h'
    · rw [hr1 _ h', hr2 _ h]
      have e1 : min (2 * u (i + 1)) 1 = 1 := min_eq_right (by linarith)
      have e2 : max (2 * u i - 1) 0 = 0 := max_eq_right (by linarith)
      simp only [e1, e2, p1, q0]
      refine hD.2.2 _ (p.2 _ (ha _ m1)) _ ?_ _ (q.2 _ (hb _ m2))
      rw [← p1]; exact p.2 1 (by simp)
    · rw [hr2 _ h, hr2 _ h']; exact le_add_self

/-- The annulus of `windingCost`. -/
def ann (z : ℂ) (r : ℝ) : Set ℂ := {w | r < dist w z ∧ dist w z < 2 * r}

/-- A path from the inner disk to the outside of the annulus meets every separating circuit.
The circuit separates only from radius `3r`; the path is prolonged along rays. -/
theorem forced_crossing {z : ℂ} {r : ℝ} (c : InteriorPath (ann z r))
    (hc : Separates c.1 z (3 * r)) (k : C(ℝ, ℂ)) (h0 : dist (k 0) z ≤ r)
    (h1 : 2 * r ≤ dist (k 1) z) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, c.1 s = k t := by
  have hr : 0 < r := by have := c.2 0 (by simp); have := this.1; have := (c.2 0 (by simp)).2; linarith
  let f : ℝ → ℝ := fun t => min 1 (3 * t) + max 0 (3 * t - 2)
  let g : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1))
  let q : C(ℝ, ℂ) := ⟨fun t => z + (f t : ℂ) * (k (g t) - z), by
    have : Continuous f := by fun_prop
    have : Continuous g := by fun_prop
    fun_prop⟩
  have hq : ∀ t, dist (q t) z = |f t| * dist (k (g t)) z := by
    intro t
    simp [q, dist_eq_norm]
  obtain ⟨t, ht, s, hs, hst⟩ := hc q (by simp [q, f]) (by
    rw [hq]
    have e1 : f 1 = 2 := by norm_num [f]
    have e2 : g 1 = 1 := by norm_num [g]
    rw [e1, e2]; norm_num; linarith)
  have hin := c.2 s hs
  rw [hst] at hin
  have hin1 : r < |f t| * dist (k (g t)) z := by rw [← hq]; exact hin.1
  have hin2 : |f t| * dist (k (g t)) z < 2 * r := by rw [← hq]; exact hin.2
  rcases lt_or_ge t (1 / 3) with h | h
  · exfalso
    have e1 : f t = 3 * t := by
      simp only [f]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have e2 : g t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [e1, e2, abs_of_nonneg (by linarith [ht.1])] at hin1
    nlinarith [ht.1, dist_nonneg (x := k 0) (y := z)]
  · rcases le_or_gt t (2 / 3) with h' | h'
    · refine ⟨g t, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, s, hs, ?_⟩
      have e1 : f t = 1 := by
        simp only [f]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [hst]; simp [q, e1]
    · exfalso
      have e1 : f t = 3 * t - 1 := by
        simp only [f]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have e2 : g t = 1 := by
        simp only [g]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [e1, e2, abs_of_nonneg (by linarith)] at hin2
      nlinarith

/-- Two circuits and a connector whose ends lie well inside the one and well outside the other. -/
theorem circuits_join {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} (hD : SemiMetric U D)
    {z z' : ℂ} {r r' : ℝ} (hz : ann z r ⊆ U) (hz' : ann z' r' ⊆ U)
    (c : InteriorPath (ann z r)) (hc : Separates c.1 z (3 * r))
    (c' : InteriorPath (ann z' r')) (hc' : Separates c'.1 z' (3 * r'))
    (k : InteriorPath U) (h0 : dist (k.1 0) z ≤ r) (h1 : 2 * r ≤ dist (k.1 1) z)
    (h0' : 2 * r' ≤ dist (k.1 0) z') (h1' : dist (k.1 1) z' ≤ r')
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    Conn D U (c.1 s) (c'.1 s')
      (length D c.1 0 1 + length D k.1 0 1 + length D c'.1 0 1) := by
  obtain ⟨t, ht, a, ha, hta⟩ := forced_crossing c hc k.1 h0 h1
  obtain ⟨t', ht', a', ha', hta'⟩ := forced_crossing c' hc'
    ⟨fun u => k.1 (1 - u), by fun_prop⟩ (by simpa using h1') (by simpa using h0')
  have ht'' : 1 - t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  have e1 := conn_sub hD ⟨c.1, fun u hu => hz (c.2 u hu)⟩ hs ha
  have e2 := conn_sub hD k ht ht''
  have e3 := conn_sub hD ⟨c'.1, fun u hu => hz' (c'.2 u hu)⟩ ha' hs'
  simp only at e1 e3
  rw [hta] at e1
  rw [hta'] at e3
  exact (e1.trans hD e2).trans hD e3

theorem exists_circuit {D : ℂ → ℂ → ℝ≥0∞} {z : ℂ} {r : ℝ} {L : ℝ≥0∞}
    (h : windingCost D z r < L) : ∃ c : InteriorPath (ann z r), c.1 0 = c.1 1 ∧
      Separates c.1 z (3 * r) ∧ length D c.1 0 1 < L := by
  simp only [windingCost, iInf_lt_iff] at h
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3⟩

theorem exists_connector {D : ℂ → ℂ → ℝ≥0∞} {U A B : Set ℂ} {L : ℝ≥0∞}
    (h : setCost D U A B < L) : ∃ k : InteriorPath U, k.1 0 ∈ A ∧ k.1 1 ∈ B ∧
      length D k.1 0 1 < L := by
  simp only [setCost, iInf_lt_iff] at h
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3⟩

end CriticalFK.P120
