import CriticalFK.P2185Defs

/-! P2185: `Fix` and `Slot` are open: a small move of the position moves the point on the ring by a multiple of it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 P598 P2067 P1645 P2114 P2069
open P1153 (path)

variable {v : SurfaceInput}

theorem frac_ev {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (σ : ℝ) : ∀ᶠ η : ℝ in 𝓝 0, 0 < c + σ * η ∧ c + σ * η < 1 := by
  have h : Tendsto (fun η : ℝ => c + σ * η) (𝓝 0) (𝓝 c) := by
    have : Continuous fun η : ℝ => c + σ * η := by fun_prop
    simpa using this.tendsto 0
  exact (h.eventually_const_lt h0).and (h.eventually_lt_const h1)

theorem move_ev (H σ : ℝ) {a b : ℝ} (h1 : a < H) (h2 : H < b) : ∀ᶠ η : ℝ in 𝓝 0, a < H + σ * η ∧ H + σ * η < b := by
  have h : Tendsto (fun η : ℝ => H + σ * η) (𝓝 0) (𝓝 H) := by
    have : Continuous fun η : ℝ => H + σ * η := by fun_prop
    simpa using this.tendsto 0
  exact (h.eventually_const_lt h1).and (h.eventually_lt_const h2)

/-- Direction in which the height grows with the position. -/
def dir (s : F14.Side) : ℝ := match s with
  | .left => -1
  | .right => 1

theorem dir_sq (s : F14.Side) : dir s * dir s = 1 := by cases s <;> simp [dir]

theorem fall_ev (s : F14.Side) (L : ℝ) {T r : ℝ} (h : r ≠ T) : ∀ᶠ η : ℝ in 𝓝 0, r + η ≠ T ∧ fall s L T (r + η) = fall s L T r + dir s * η := by
  have ht : Tendsto (fun η : ℝ => r + η) (𝓝 0) (𝓝 r) := by
    have : Continuous fun η : ℝ => r + η := by fun_prop
    simpa using this.tendsto 0
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [ht.eventually_lt_const h] with η h1
    refine ⟨h1.ne, ?_⟩
    cases s
    · simp only [fall, fallLeft, h, h1, ite_true, dir]; ring
    · simp only [fall, fallRight, not_lt.2 h.le, not_lt.2 h1.le, ite_false, dir]; ring
  · filter_upwards [ht.eventually_const_lt h] with η h1
    refine ⟨h1.ne', ?_⟩
    cases s
    · simp only [fall, fallLeft, not_lt.2 h.le, not_lt.2 h1.le, ite_false, dir]; ring
    · simp only [fall, fallRight, h, h1, ite_true, dir]; ring

theorem onKid_add (s : F14.Side) (a b H η : ℝ) : onKid s a b (H + dir s * η) = onKid s a b H + η := by
  cases s <;> simp only [onKid, dir] <;> ring

theorem Fix.open (hP : ∀ b p, nodeAt v b = some p → 0 < perimOf p) {b : S12.Address} {r : ℝ} {d : S12.Address} {c : ℝ} (h : Fix v b r d c) :
    ∃ σ : ℝ, ∀ᶠ η : ℝ in 𝓝 0, Fix v b (r + η) d (c + σ * η) := by
  induction h with
  | @blue p c h1 h2 h3 =>
    have := (hP _ _ h1).ne'
    refine ⟨(perimOf p)⁻¹, ?_⟩
    filter_upwards [frac_ev h2 h3 (perimOf p)⁻¹] with η h
    have := Fix.blue h1 h.1 h.2
    convert this using 1; field_simp
  | @red p c h1 h2 h3 =>
    have := (hP _ _ h1).ne'
    refine ⟨-(perimOf p)⁻¹, ?_⟩
    filter_upwards [frac_ev h2 h3 (-(perimOf p)⁻¹)] with η h
    have := Fix.red h1 h.1 h.2
    convert this using 1; field_simp; ring
  | @whole b n s τ L c h1 h2 h3 =>
    have hL : L ≠ 0 := by
      obtain ⟨⟨p', c, a1, a2, a3, -⟩, c', a6, -, a7⟩ := h1
      cases a2.symm.trans a6
      exact a7 ▸ a3.ne'
    refine ⟨dir s * L⁻¹, ?_⟩
    filter_upwards [frac_ev h2 h3 (dir s * L⁻¹)] with η h
    have := Fix.whole h1 h.1 h.2
    convert this using 1
    cases s <;> simp only [onRing, dir] <;> field_simp <;> ring
  | @old b p n s τ L r d c hp hn _ h2 h3 h4 h5 ih =>
    obtain ⟨σ, ih⟩ := ih
    refine ⟨σ, ?_⟩
    filter_upwards [ih, fall_ev s (perimOf p) h2, move_ev _ (dir s) h4 h5, move_ev _ (dir s) (sub_one_lt _) h3] with η a1 a2 a3 a4
    rw [← onKid_add, ← a2.2] at *
    exact .old hp hn a1 a2.1 a4.2 a3.1 a3.2
  | @new b p n s τ L m ρ M c hp hn hm h1 h2 h3 h4 h5 h6 =>
    have hM : M ≠ 0 := (alive_of hp hm).2.2.ne'
    refine ⟨-dir s * M⁻¹, ?_⟩
    filter_upwards [frac_ev h1 h2 (-dir s * M⁻¹), move_ev _ (dir s) h5 h6, move_ev _ (dir s) (sub_one_lt _) h4] with η a2 a3 a4
    have e : sideVal (path p) s ρ - c * M + dir s * η = sideVal (path p) s ρ - (c + -dir s * M⁻¹ * η) * M := by field_simp; ring
    rw [e] at a3 a4
    rw [← onKid_add, e]
    exact .new hp hn hm a2.1 a2.2 h3 a4.2 a3.1 a3.2

/-- The same for a level which is not yet taken. -/
theorem Slot.open (hP : ∀ b p, nodeAt v b = some p → 0 < perimOf p) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {s : F14.Side} {t : Cut} {H : ℝ} {d : S12.Address} {c : ℝ}
    (h : Slot v b p s t H d c) : ∃ σ : ℝ, ∀ᶠ η : ℝ in 𝓝 0, Slot v b p s t (H + η) d (c + σ * η) := by
  have turn : Tendsto (fun η : ℝ => dir s * η) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => dir s * η := by fun_prop
    simpa using this.tendsto 0
  rcases h with ⟨r, h3, h4, rfl, h5⟩ | ⟨m, ρ, M, h3, h4, h5, rfl, rfl, h6, h7⟩
  · obtain ⟨σ, ih⟩ := h3.open hP
    refine ⟨σ * dir s, ?_⟩
    filter_upwards [turn.eventually ih, turn.eventually (fall_ev s (perimOf p) h4), move_ev _ 1 (sub_one_lt _) h5] with η a1 a2 a3
    refine .inl ⟨_, by rw [mul_assoc]; exact a1, a2.1, ?_, by simpa using a3.2⟩
    rw [a2.2, ← mul_assoc, dir_sq, one_mul]
  · have hM : M ≠ 0 := (alive_of hp h3).2.2.ne'
    refine ⟨-M⁻¹, ?_⟩
    filter_upwards [frac_ev h4 h5 (-M⁻¹), move_ev _ 1 (sub_one_lt _) h7] with η a2 a3
    refine .inr ⟨m, ρ, M, h3, a2.1, a2.2, rfl, ?_, h6, by simpa using a3.2⟩
    field_simp; ring

end CriticalFK.P2185
