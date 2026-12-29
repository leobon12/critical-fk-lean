import CriticalFK.P2181Trace

/-! P2181, part 4: **equal traces give equal branches** (`same_of`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647

variable {P : ℕ → ℝ} {F G F' G' : ℕ → List (ℕ × ℕ)}

theorem sg_cases (σ : Bool) : sg σ = 1 ∨ sg σ = -1 := by cases σ <;> simp [sg]

theorem often_exists {N : ℕ} {q : ℕ → Fin N → Prop} (h : ∃ᶠ j in atTop, ∃ i, q j i) : ∃ i, ∃ᶠ j in atTop, q j i := by
  by_contra h0
  push Not at h0
  have : ∀ᶠ j in atTop, ∀ i, ¬ q j i := eventually_all.2 fun i => h0 i
  exact h (this.mono fun j hj ⟨i, hi⟩ => hj i hi)

theorem same_place {l : List (ℕ × ℕ)} (h : l.Pairwise fun a b => a.2 < b.2) {x z : ℕ × ℕ} (hx : x ∈ l) (hz : z ∈ l) (e : x.2 = z.2) : x = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  rw [List.pairwise_iff_getElem] at h
  rcases lt_trichotomy i k with q | q | q
  · exact absurd e (h i k hi hk q).ne
  · subst q; rfl
  · exact absurd e (h k i hk hi q).ne'

namespace Listed
variable {σ : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ}

theorem le (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (i : Fin N) : 0 ≤ l i ∧ l i ≤ r i := by
  constructor
  · refine ge_of_tendsto (R.lim_lo i) ?_
    filter_upwards [R.alive, hP.eventually_gt_atTop 0] with j h1 h2
    exact div_nonneg (by exact_mod_cast (h1 i).1) h2.le
  · refine le_of_tendsto_of_tendsto (R.lim_lo i) (R.lim_hi i) ?_
    filter_upwards [R.alive, hP.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast (h1 i).2.le) h2.le

/-- A place in a run with a given limit. -/
theorem place (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (i : Fin N) {φ : ℝ} (h1 : l i ≤ φ) (h2 : φ ≤ r i) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, lo i j ≤ d j ∧ (d j : ℤ) < hi i j) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) := by
  let e : ℕ → ℤ := fun j => max (lo i j) (min (hi i j - 1) ⌊φ * P j⌋)
  have hp := hP.eventually_gt_atTop 0
  have hinv : Tendsto (fun j => (1 : ℝ) / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have hfl : Tendsto (fun j => (⌊φ * P j⌋ : ℝ) / P j) atTop (𝓝 φ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun j => φ - 1 / P j) (h := fun _ => φ) (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [hp] with j hj
      rw [le_div_iff₀ hj, sub_mul, one_div, inv_mul_cancel₀ hj.ne']
      exact (Int.sub_one_lt_floor _).le
    · filter_upwards [hp] with j hj
      rw [div_le_iff₀ hj]; exact Int.floor_le _
  have he : Tendsto (fun j => (e j : ℝ) / P j) atTop (𝓝 φ) := by
    have h3 := (R.lim_lo i).max (((R.lim_hi i).sub hinv).min hfl)
    rw [sub_zero, min_eq_right h2, max_eq_right h1] at h3
    refine h3.congr' ?_
    filter_upwards [hp] with j hj
    simp only [e, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_one]
    rw [← max_div_div_right hj.le, ← min_div_div_right hj.le, sub_div]
  have al : ∀ᶠ j in atTop, lo i j ≤ e j ∧ e j < hi i j ∧ 0 ≤ e j := by
    filter_upwards [R.alive] with j hj
    have := hj i
    simp only [e]; omega
  refine ⟨fun j => (e j).toNat, al.mono fun j ⟨a, b, d⟩ => by rw [Int.toNat_of_nonneg d]; exact ⟨a, b⟩, he.congr' (al.mono fun j ⟨a, b, d⟩ => ?_)⟩
  have : (((e j).toNat : ℤ) : ℝ) = (e j : ℝ) := by rw [Int.toNat_of_nonneg d]
  rw [← this]; norm_cast

/-- The other place of a common slot. -/
theorem partner (R : Listed P F G σ lo hi c l r o) {i : Fin N} {d : ℕ → ℕ} {φ : ℝ} (h : ∀ᶠ j in atTop, lo i j ≤ d j ∧ (d j : ℤ) < hi i j)
    (hd : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ)) : ∃ b : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (b j) ∧ val σ (d j) (b j) = c i j) ∧
      Tendsto (fun j => (b j : ℝ) / P j) atTop (𝓝 (o i + sg σ * φ)) := by
  have al : ∀ᶠ j in atTop, 0 ≤ c i j + sg σ * d j := by filter_upwards [R.nat, h] with j h1 h2 using h1 i _ h2.1 h2.2
  refine ⟨fun j => (c i j + sg σ * d j).toNat, ?_, ((R.lim_c i).add (hd.const_mul _)).congr' (al.mono fun j hj => ?_)⟩
  · filter_upwards [R.hit, h, al] with j h1 h2 h3
    have h4 : (((c i j + sg σ * d j).toNat : ℕ) : ℤ) = c i j + sg σ * d j := Int.toNat_of_nonneg h3
    exact ⟨(h1 _ _).2 ⟨i, h2.1, h2.2, h4⟩, by unfold val; rw [h4]; ring⟩
  · have : (((c i j + sg σ * d j).toNat : ℤ) : ℝ) = ((c i j + sg σ * d j : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hj]
    rw [Int.cast_natCast] at this
    dsimp only
    rw [this]; push_cast; ring

theorem trace_iff (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) {φ v : ℝ} : Trace P F G φ v ↔ ∃ i, l i ≤ φ ∧ φ ≤ r i ∧ v = o i + sg σ * φ := by
  constructor
  · rintro ⟨d, b, h1, h2, h3⟩
    obtain ⟨i, hi⟩ := often_exists (q := fun j i => lo i j ≤ d j ∧ (d j : ℤ) < hi i j ∧ (b j : ℤ) = c i j + sg σ * d j)
      (h1.and R.hit |>.mono fun j ⟨a, b⟩ => (b _ _).1 a).frequently
    exact ⟨i, R.often hP h2 h3 hi⟩
  · rintro ⟨i, h1, h2, rfl⟩
    obtain ⟨d, h3, h4⟩ := R.place hP i h1 h2
    obtain ⟨b, h5, h6⟩ := R.partner h3 h4
    exact ⟨d, b, h5.mono fun j hj => hj.1, h4, h6⟩

/-- Inside of a long run. -/
theorem com (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (hF : Full P F) {i : Fin N} {φ : ℝ} (h1 : l i < φ) (h2 : φ < r i) : Com P F G σ (o i) φ := by
  obtain ⟨⟨L, hL⟩, hF⟩ := hF
  have hp := hP.eventually_gt_atTop 0
  have hinv : Tendsto (fun j => (1 : ℝ) / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have h0 := R.le hP i
  have hrL : r i ≤ L := by
    have hh : Tendsto (fun j => ((hi i j : ℝ) - 1) / P j) atTop (𝓝 (r i)) := by simpa [sub_div] using (R.lim_hi i).sub hinv
    refine le_of_tendsto_of_tendsto hh hL ?_
    filter_upwards [hp, hF, R.alive, R.hit, R.nat] with j a1 ⟨_, a2⟩ a3 a4 a5
    refine div_le_div_of_nonneg_right ?_ a1.le
    have a3 := a3 i
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi i j - 1 by omega)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a5 i (hi i j - 1) (by omega) (by omega))
    obtain ⟨v, hv, -⟩ := (a4 d b).2 ⟨i, by omega, by omega, by rw [← hb, ← hd]⟩
    have := a2 v d hv
    have : hi i j - 1 ≤ ((F j).length : ℤ) := by omega
    exact_mod_cast this
  refine ⟨L, hL, (l i + φ) / 2, (φ + r i) / 2, by linarith, by linarith, by linarith, by linarith, c i, R.lim_c i, ?_⟩
  filter_upwards [hp, (R.lim_lo i).eventually_lt_const (show l i < (l i + φ) / 2 by linarith), (R.lim_hi i).eventually_const_lt (show (φ + r i) / 2 < r i by linarith), R.hit, R.nat, R.sorted]
    with j a1 a2 a3 a4 a5 a6 a ha h3 h4
  rw [div_lt_iff₀ a1] at a2
  rw [lt_div_iff₀ a1] at a3
  have h5 : lo i j ≤ a.2 := by exact_mod_cast (a2.trans_le h3).le
  have h6 : (a.2 : ℤ) < hi i j := by exact_mod_cast h4.trans_lt a3
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a5 i _ h5 h6)
  obtain ⟨v, h7, h8⟩ := (a4 a.2 b).2 ⟨i, h5, h6, hb.symm⟩
  have : v = a.1 := congrArg Prod.fst (same_place a6 h7 ha rfl)
  subst this
  refine ⟨_, h8, rfl, ?_⟩
  change (b : ℤ) - sg σ * a.2 = _
  have hb : c i j + sg σ * a.2 = b := hb
  omega

end Listed
end CriticalFK.P2181
