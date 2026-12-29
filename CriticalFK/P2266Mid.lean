import CriticalFK.P2266Rim

/-! P2266, part 4, lists and limits. The slice F and the rim G have common slots on one interval, and the numbers differ there by a constant: d = c + K for lo ≤ c < hi and d < D (`mid_facts`).
If no two of the four ends have the same limit in a bad way, the interval is empty or long, and the three facts of `P2181.Gap6` hold. The direction is that of the rim, so the first slot of the rim is never a single common slot. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2266
open I01 P965 P1645 P1647 P2181
open P1648 hiding sg

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)} {lo hi K D : ℕ → ℤ} {l r κ L M : ℝ}

theorem lt_of_lim (hP : Tendsto P atTop atTop) {x y : ℕ → ℤ} {a b : ℝ} (hx : Tendsto (fun j => (x j : ℝ) / P j) atTop (𝓝 a)) (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 b)) (h : a < b) :
    ∀ᶠ j in atTop, x j < y j := by
  filter_upwards [hx.eventually_lt hy h, hP.eventually_gt_atTop 0] with j h1 h2
  rw [div_lt_div_iff_of_pos_right h2] at h1
  exact_mod_cast h1

theorem le_of_lim (hP : Tendsto P atTop atTop) {x y : ℕ → ℤ} {a b : ℝ} (hx : Tendsto (fun j => (x j : ℝ) / P j) atTop (𝓝 a)) (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 b)) (h : ∃ᶠ j in atTop, x j ≤ y j) :
    a ≤ b := by
  by_contra h1
  obtain ⟨j, h2, h3⟩ := (h.and_eventually (lt_of_lim hP hy hx (not_le.1 h1))).exists
  omega

/-- What is used of an interval of common slots. -/
structure Mid (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (lo hi K D : ℕ → ℤ) (l r κ L : ℝ) : Prop where
  low : Tendsto (fun j => (lo j : ℝ) / P j) atTop (𝓝 l)
  top : Tendsto (fun j => (hi j : ℝ) / P j) atTop (𝓝 r)
  shift : Tendsto (fun j => (K j : ℝ) / P j) atTop (𝓝 κ)
  size : Tendsto (fun j => (D j : ℝ) / P j) atTop (𝓝 L)
  len : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)
  hit : ∀ᶠ j in atTop, ∀ d c : ℕ, Hit (F j) (G j) d c ↔ lo j ≤ c ∧ (c : ℤ) < hi j ∧ (d : ℤ) = c + K j ∧ (d : ℤ) < D j
  up : ∀ᶠ j in atTop, 0 ≤ lo j ∧ hi j ≤ (G j).length
  num : ∀ᶠ j in atTop, ∀ a ∈ F j, ∀ b ∈ F j, a.2 = b.2 → a = b

namespace Mid
variable (H : Mid P F G lo hi K D l r κ L) (hP : Tendsto P atTop atTop)
include H hP

theorem place {d c : ℕ → ℕ} {φ v : ℝ} (h : ∃ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) (h1 : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ)) (h2 : Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v)) :
    v = φ - κ ∧ 0 ≤ φ ∧ l + κ ≤ φ ∧ φ ≤ r + κ ∧ φ ≤ L := by
  have h1' : Tendsto (fun j => (((d j : ℕ) : ℤ) : ℝ) / P j) atTop (𝓝 φ) := by simpa using h1
  have h2' : Tendsto (fun j => (((c j : ℕ) : ℤ) : ℝ) / P j) atTop (𝓝 v) := by simpa using h2
  have h3 := (h.and_eventually H.hit).mono fun j ⟨a, b⟩ => (b _ _).1 a
  have e : φ = v + κ := by
    refine tendsto_nhds_unique_of_frequently_eq h1' (h2'.add H.shift) (h3.mono fun j hj => ?_)
    rw [hj.2.2.1]; push_cast; ring
  have a1 := le_of_lim hP H.low h2' (h3.mono fun j hj => hj.1)
  have a2 := le_of_lim hP h2' H.top (h3.mono fun j hj => hj.2.1.le)
  have a3 := le_of_lim hP h1' H.size (h3.mono fun j hj => hj.2.2.2.le)
  have a4 : 0 ≤ φ := ge_of_tendsto h1 ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  exact ⟨by linarith, a4, by linarith, by linarith, a3⟩

theorem com {φ : ℝ} (h0 : 0 < φ) (h1 : l + κ < φ) (h2 : φ < r + κ) (h3 : φ < L) : Com P F G false (-κ) φ := by
  obtain ⟨α, a1, a2⟩ := exists_between (max_lt h0 h1)
  obtain ⟨β, b1, b2⟩ := exists_between (lt_min h2 h3)
  obtain ⟨a3, a4⟩ := max_lt_iff.1 a1
  obtain ⟨b3, b4⟩ := lt_min_iff.1 b2
  refine ⟨L, H.len, α, β, a3.le, a2, b1, b4, fun j => -K j, by simpa [neg_div] using H.shift.neg, ?_⟩
  have e1 := (H.low.add H.shift).eventually_lt_const a4
  have e2 := (H.top.add H.shift).eventually_const_lt b3
  have e3 := H.size.eventually_const_lt b4
  filter_upwards [H.hit, H.up, e1, e2, e3, H.num, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 k6 k7 a ha c1 c2
  rw [← add_div, div_lt_iff₀ k7] at k3
  rw [← add_div, lt_div_iff₀ k7] at k4
  rw [lt_div_iff₀ k7] at k5
  have g1 : lo j + K j < (a.2 : ℤ) := by exact_mod_cast k3.trans_le c1
  have g2 : (a.2 : ℤ) < hi j + K j := by exact_mod_cast c2.trans_lt k4
  have g3 : (a.2 : ℤ) < D j := by exact_mod_cast c2.trans_lt k5
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = a.2 - K j := ⟨((a.2 : ℤ) - K j).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨v, v1, v2⟩ := (k1 a.2 c).2 ⟨by omega, by omega, by omega, g3⟩
  obtain rfl : a.1 = v := congrArg Prod.fst (k6 a ha (v, a.2) v1 rfl)
  exact ⟨(a.1, c), v2, rfl, by simp only [Bool.false_eq_true, ite_false]; omega⟩

theorem vis {φ : ℝ} (hlt : max 0 (l + κ) < min (r + κ) L) (h0 : 0 ≤ φ) (h1 : l + κ ≤ φ) (h2 : φ ≤ r + κ) (h3 : φ ≤ L) : Vis P F G φ (φ - κ) := by
  intro ε hε
  have hc : φ ∈ closure (Ioo (max 0 (l + κ)) (min (r + κ) L)) := by rw [closure_Ioo hlt.ne]; exact ⟨max_le h0 h1, le_min h2 h3⟩
  obtain ⟨ψ, hψ, hd⟩ := Metric.mem_closure_iff.1 hc ε hε
  rw [dist_comm, Real.dist_eq] at hd
  obtain ⟨a1, a2⟩ := max_lt_iff.1 hψ.1
  obtain ⟨b1, b2⟩ := lt_min_iff.1 hψ.2
  refine ⟨false, -κ, ψ, H.com hP a1 a2 b1 b2, hd, ?_⟩
  simpa [sg, show -κ + ψ - (φ - κ) = ψ - φ by ring] using hd

/-- Every long run lies on the line. -/
theorem on (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : 0 ≤ φ ∧ l + κ ≤ φ ∧ φ ≤ r + κ ∧ φ ≤ L ∧ o + sg σ * φ = φ - κ := by
  obtain ⟨-, d, c, h1, h2, h3⟩ := com_hit hP hF h
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.place hP (h1.mono fun j h => h.1).frequently h2 h3
  exact ⟨a2, a3, a4, a5, a1⟩

theorem way (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : σ = false := by
  obtain ⟨φ', hne, h'⟩ := com_more h
  have e1 := (H.on hP hF h).2.2.2.2
  have e2 := (H.on hP hF h').2.2.2.2
  cases σ with
  | false => rfl
  | true =>
    simp only [sg, ite_true] at e1 e2
    push_cast at e1 e2
    exact absurd (by linarith) hne

/-- **The three facts.** -/
theorem facts (hF : Full P F) (hL : 0 < L) (hlr : (∀ᶠ j in atTop, hi j ≤ lo j) ∨ l < r) (h1 : l < r → l + κ ≠ L) (h2 : l < r → r + κ ≠ 0) : Facts P F G (Turn P F G) := by
  by_cases hlt : l < r ∧ max 0 (l + κ) < min (r + κ) L
  swap
  · refine off_facts hP hF ?_ fun _ h => h
    rcases hlr with h | h
    · filter_upwards [h, H.hit] with j a1 a2 d c a3
      have := (a2 _ _).1 a3; omega
    have h3 := not_lt.1 fun h' => hlt ⟨h, h'⟩
    have hs : Tendsto (fun j => ((lo j + K j : ℤ) : ℝ) / P j) atTop (𝓝 (l + κ)) := (H.low.add H.shift).congr fun j => by push_cast; ring
    have ht : Tendsto (fun j => ((hi j + K j : ℤ) : ℝ) / P j) atTop (𝓝 (r + κ)) := (H.top.add H.shift).congr fun j => by push_cast; ring
    have hz : Tendsto (fun j => (((0 : ℤ)) : ℝ) / P j) atTop (𝓝 0) := by simp
    rcases le_max_iff.1 h3 with h4 | h4
    · rcases min_le_iff.1 h4 with h5 | h5
      · filter_upwards [lt_of_lim hP ht hz (lt_of_le_of_ne h5 (h2 h)), H.hit] with j a1 a2 d c a3
        have := (a2 _ _).1 a3; omega
      · linarith
    · rcases min_le_iff.1 h4 with h5 | h5
      · linarith
      · filter_upwards [lt_of_lim hP H.size hs (lt_of_le_of_ne h5 (h1 h).symm), H.hit] with j a1 a2 d c a3
        have := (a2 _ _).1 a3; omega
  have hlt := hlt.2
  refine ⟨fun d c φ v h3 h4 h5 => ?_, ⟨fun d φ h3 h4 => .inl ?_, ?_⟩, fun σ o φ hc => ?_⟩
  · obtain ⟨rfl, a2, a3, a4, a5⟩ := H.place hP (h3.mono fun j h => h.1) h4 h5
    exact H.vis hP hlt a2 a3 a4 a5
  · obtain ⟨a1, a2, a3, a4, a5⟩ := H.place hP (c := fun _ => 0) (v := 0) h3 h4 (by simp)
    rw [a1]; exact H.vis hP hlt a2 a3 a4 a5
  · rintro φ ⟨-, M, h3, h4⟩
    exfalso
    -- the run would begin at the last slot of the rim
    have hM : r ≤ M := le_of_lim hP H.top (y := fun j => ((G j).length : ℤ)) (by simpa using h3) (H.up.mono fun j h => h.2).frequently
    obtain ⟨σ, o, ψ, a1, a2, a3⟩ := h4 (min (r + κ) L / 2) (by have := (le_max_left _ _).trans_lt hlt; linarith)
    obtain ⟨b1, b2, b3, b4, b5⟩ := H.on hP hF a1
    rw [b5] at a3
    rw [abs_lt] at a2 a3
    have := min_le_left (r + κ) L
    linarith
  · obtain rfl := H.way hP hF hc
    intro d c d' c' h3 h4 _
    filter_upwards [h3, h4, H.hit] with j a1 a2 a3
    have b1 := (a3 _ _).1 a1
    have b2 := (a3 _ _).1 a2
    simp only [val, sg, Bool.false_eq_true, ite_false]; omega

end Mid
end CriticalFK.P2266
