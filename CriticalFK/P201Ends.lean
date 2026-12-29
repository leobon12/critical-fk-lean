import CriticalFK.P201Phase

/-! P201: a branch of the tree of a phase system along which the values converge ends (as `P25Ends`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P201.Ps
open CriticalFK.P25
open CriticalFK.P25.Pm (bt bt_pos)
variable {p : Ps}

theorem stp_x {t : Ty} {s : Side} (h : (p.stp t s).k ≠ .P) : (p.stp t s).x = t.x := by
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases s <;> first | rfl | exact absurd rfl h

theorem stp_P {t : Ty} {s : Side} (h : (p.stp t s).k = .P) :
    (p.stp t s).x = p.v1 t.x ∨ (p.stp t s).x = p.v2 t.x := by
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases s <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by simp [stp])

/-- The value at a point where the left boundary has harmonic measure `α`. -/
def uv (p : Ps) (t : Ty) (α : ℝ) : ℝ := α * (p.yl t).1 + (1 - α) * (p.yl t).2

theorem uv_P {t : Ty} (h : t.k = .P) (α : ℝ) : p.uv t α = t.x := by
  obtain ⟨k, x⟩ := t
  obtain rfl : k = .P := h
  show α * x + (1 - α) * x = x
  ring

/-- A step inside a phase changes the value by a definite amount. -/
theorem in_phase {t : Ty} {s : Side} (ht : t.k ≠ .P) (h' : (p.stp t s).k ≠ .P) {α α' : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hx : t.x ∈ p.X)
    (hA : (t.k = .A1 ∨ t.k = .A2) → s = .left → α' ≤ α)
    (hB : (t.k = .B1 ∨ t.k = .B2) → s = .right → α ≤ α') :
    bt t α ≤ bt (p.stp t s) α' ∧
      bt t α * min (t.x - p.v1 t.x) (p.v2 t.x - t.x) ≤ |p.uv (p.stp t s) α' - p.uv t α| := by
  have hn := near_ht hx
  have hm1 := min_le_left (t.x - p.v1 t.x) (p.v2 t.x - t.x)
  have hm2 := min_le_right (t.x - p.v1 t.x) (p.v2 t.x - t.x)
  have hm0 : 0 < min (t.x - p.v1 t.x) (p.v2 t.x - t.x) :=
    lt_min (sub_pos.2 hn.1) (sub_pos.2 hn.2)
  obtain ⟨k, x⟩ := t
  obtain ⟨h0, h1⟩ := hα
  set d := min (x - p.v1 x) (p.v2 x - x) with hd
  simp only at hn hm1 hm2 hA hB
  rcases k <;> rcases s <;> first
    | exact absurd rfl ht
    | exact absurd rfl h'
    | skip
  · have h2 := hA (Or.inl rfl) rfl
    refine ⟨show 1 - α ≤ 1 - α' by linarith, ?_⟩
    refine le_trans ?_ (le_abs_self _)
    show (1 - α) * d ≤ (α' * x + (1 - α') * p.v2 x) - (α * x + (1 - α) * p.v1 x)
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hm1),
      mul_pos (show 0 < 1 - α' by linarith) (sub_pos.2 hn.2)]
  · have h2 := hA (Or.inr rfl) rfl
    refine ⟨show 1 - α ≤ 1 - α' by linarith, ?_⟩
    refine le_trans ?_ (neg_le_abs _)
    show (1 - α) * d ≤ -((α' * x + (1 - α') * p.v1 x) - (α * x + (1 - α) * p.v2 x))
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hm2),
      mul_pos (show 0 < 1 - α' by linarith) (sub_pos.2 hn.1)]
  · have h2 := hB (Or.inl rfl) rfl
    refine ⟨h2, ?_⟩
    refine le_trans ?_ (le_abs_self _)
    show α * d ≤ (α' * p.v2 x + (1 - α') * x) - (α * p.v1 x + (1 - α) * x)
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 hm1),
      mul_pos (show 0 < α' by linarith) (sub_pos.2 hn.2)]
  · have h2 := hB (Or.inr rfl) rfl
    refine ⟨h2, ?_⟩
    refine le_trans ?_ (neg_le_abs _)
    show α * d ≤ -((α' * p.v1 x + (1 - α') * x) - (α * p.v2 x + (1 - α) * x))
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 hm2),
      mul_pos (show 0 < α' by linarith) (sub_pos.2 hn.1)]

/-- **A branch along which the values converge ends.** -/
theorem ends {t : ℕ → Ty} {α : ℕ → ℝ} {s : ℕ → Side} (hα : ∀ n, α n ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ n, p.Vt (t n)) (hs : ∀ n, t (n + 1) = p.nx (t n) (s n))
    (hA : ∀ n, ((t n).k = .A1 ∨ (t n).k = .A2) → s n = .left → α (n + 1) ≤ α n)
    (hB : ∀ n, ((t n).k = .B1 ∨ (t n).k = .B2) → s n = .right → α n ≤ α (n + 1))
    {u : ℝ} (hu : Tendsto (fun n => p.uv (t n) (α n)) atTop (𝓝 u)) : ∃ n, p.Leaf (t n) := by
  by_contra! hno
  have hs' : ∀ n, t (n + 1) = p.stp (t n) (s n) := fun n => by
    rw [hs n]; exact ite_eq_right (hno n)
  have hx : ∀ n, (t n).x ∈ p.X := fun n => (hv n).nonleaf (hno n)
  have hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |p.uv (t m) (α m) - p.uv (t n) (α n)| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => by have := hN m hm n hn; rwa [Real.dist_eq] at this⟩
  by_cases hP : ∀ N, ∃ n ≥ N, (t n).k = .P
  · obtain ⟨N, hN⟩ := hC p.d p.hd
    obtain ⟨n, hn, hk⟩ := hP N
    have hex : ∃ m, n < m ∧ (t m).k = .P := by
      obtain ⟨m, hm, hk'⟩ := hP (n + 1); exact ⟨m, hm, hk'⟩
    classical
    set m := Nat.find hex with hm
    obtain ⟨hnm, hkm⟩ := Nat.find_spec hex
    have hmin : ∀ j, n < j → j < m → (t j).k ≠ .P := fun j h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
    have hchain : ∀ d, n + d < m → (t (n + d)).x = (t n).x := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have h1 := hmin (n + (d + 1)) (by omega) hd
        rw [← add_assoc, hs'] at h1 ⊢
        rw [stp_x h1, ih (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
    have h2 := hchain d (by omega)
    have h3 : (t m).x = p.v1 (t n).x ∨ (t m).x = p.v2 (t n).x := by
      have hk2 : (t m).k = .P := hkm
      rw [hd, hs'] at hk2 ⊢
      rw [← h2]; exact stp_P hk2
    have h4 := p.jump _ (hx n) _ (hx m) h3
    have h5 := hN m (hn.trans hnm.le) n hn
    rw [uv_P hkm, uv_P hk] at h5
    exact absurd h5 (not_lt.2 h4)
  · push Not at hP
    obtain ⟨N, hN⟩ := hP
    set x := (t N).x with hxN
    set d := min (x - p.v1 x) (p.v2 x - x) with hd
    have hd0 : 0 < d := lt_min (sub_pos.2 (near_ht (hx N)).1) (sub_pos.2 (near_ht (hx N)).2)
    have hb0 := bt_pos (hN N le_rfl) (hα N)
    have key : ∀ k, (t (N + k)).x = x ∧ bt (t N) (α N) ≤ bt (t (N + k)) (α (N + k)) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, le_rfl⟩
      | succ k ih =>
        have h1 := hN (N + (k + 1)) (by omega)
        rw [← add_assoc, hs'] at h1 ⊢
        have h2 := in_phase (hN (N + k) (by omega)) h1 (hα _) (hx _) (hA _) (hB _)
        exact ⟨(stp_x h1).trans ih.1, ih.2.trans h2.1⟩
    obtain ⟨M, hM⟩ := hC _ (mul_pos hb0 hd0)
    have h1 := hN (N + M + 1) (by omega)
    rw [hs'] at h1
    have h2 := (in_phase (hN (N + M) (by omega)) h1 (hα _) (hx _) (hA _) (hB _)).2
    rw [(key M).1, ← hs'] at h2
    have h3 := hM (N + M + 1) (by omega) (N + M) (by omega)
    have h4 := mul_le_mul_of_nonneg_right (key M).2 hd0.le
    linarith

end CriticalFK.P201.Ps
