import CriticalFK.P1798
import CriticalFK.P2178Plan

/-! P2217, part 1: the clause `turn` of `P2178.Steps`. The slot number n of the rim of a caller, counted from the root, stands (n - source) mod perimeter behind the active slot, so it is this slot of the left side,
or from the other end a slot of the right side (`first_slot`); the numbers converge after division by the scale (`turn_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2217
open I01 S08 P1153 P1374 P1644 P2178
open P1798 (sg src first_ev start_lim ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf)

/-- The slot number m of a side, from the tip, as a height above the target. -/
theorem label_at (b : SlotFrame) (i : Fin 2) {m ℓ : ℕ} (h0 : 0 < m) (h1 : m ≤ (b.sideList (sg i)).length) (h : (b.sideList (sg i))[(b.sideList (sg i)).length - m]? = some ℓ) :
    (sideLabels b (sideName i))[m]? = some (ℓ,m) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change (((b.active :: (b.sideList (sg i)).reverse).zipIdx)[m + 1]?) = _
  rw [List.getElem?_zipIdx, List.getElem?_cons_succ, List.getElem?_reverse (by omega), show (b.sideList (sg i)).length - 1 - m = (b.sideList (sg i)).length - (m + 1) by omega, h]
  simp

/-- The converse. -/
theorem label_back (b : SlotFrame) (i : Fin 2) {m ℓ : ℕ} (h0 : 0 < m) (h1 : m ≤ (b.sideList (sg i)).length) (h : (sideLabels b (sideName i))[m]? = some (ℓ,m)) :
    (b.sideList (sg i))[(b.sideList (sg i)).length - m]? = some ℓ := by
  have h2 : (b.sideList (sg i)).length - m < (b.sideList (sg i)).length := by omega
  have h3 := label_at b i h0 h1 (List.getElem?_eq_getElem h2)
  rw [List.getElem?_eq_getElem h2]
  exact congrArg some (Prod.mk.inj (Option.some.inj (h3.symm.trans h))).1

/-- Numbers with the limits x, y have a difference with the limit x - y. -/
theorem sub_lim {P : ℕ → ℝ} {f g h : ℕ → ℕ} {x y : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 x)) (hg : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 y))
    (e : ∀ᶠ j in atTop, h j + g j = f j) : Tendsto (fun j => (h j : ℝ) / P j) atTop (𝓝 (x - y)) := by
  refine (hf.sub hg).congr' (e.mono fun j hj => ?_)
  rw [← sub_div, ← hj]; push_cast; ring

theorem add_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {f : ℕ → ℕ} {x : ℝ} (c : ℕ) (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 x)) : Tendsto (fun j => ((f j + c : ℕ) : ℝ) / P j) atTop (𝓝 x) := by
  have h := hf.add ((tendsto_const_nhds (x := (c : ℝ))).div_atTop hP)
  rw [add_zero] at h
  exact h.congr fun j => by push_cast; ring

theorem nat_lt {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {f g : ℕ → ℕ} {x y : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 x)) (hg : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 y))
    (h : x < y) (c : ℕ) : ∀ᶠ j in atTop, f j + c < g j :=
  (ev_lt hP (add_lim hP c hf) hg h).mono fun j h => by exact_mod_cast h

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {p : S12.PrimaryNode}

/-- **Slots of the whole rim are slots of the two sides at time 0.** -/
theorem turn_of (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) {x : ℝ} {k : Fin 2} {c : ℝ} (hx0 : 0 < x) (hx1 : x < perimOf p) (hO : OnSide p x k c)
    {n : ℕ → ℕ} (hn : Goes y n x) : ∃ n', Goes y n' c ∧ ∀ᶠ j in atTop, ∃ ℓ, RimAt y ω j a (n j) ℓ ∧ SlotAt y ω j a 0 k (n' j) ℓ := by
  have T := S.sam.typ
  have g := T.base
  have hP := g.scale
  obtain ⟨p', hp', hg⟩ := P964.present T.conv.good a
  cases hv.symm.trans hp'
  have m0 : Tendsto (fun j => (len y.primary ω a j 0 0 : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p 0 0)) := start_lim g hv hF hg.life_pos 0
  have m1 : Tendsto (fun j => (len y.primary ω a j 0 1 : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p 1 0)) := start_lim g hv hF hg.life_pos 1
  have fe := first_ev T hv
  set per : ℕ → ℕ := fun j => len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 with hper
  have pl : Tendsto (fun j => (per j : ℝ) / y.primary.scale j) atTop (𝓝 (perimOf p)) :=
    add_lim hP 2 ((m0.add m1).congr fun j => by push_cast; ring)
  have h0P : 0 < perimOf p := hx0.trans hx1
  set σ := sourceOf p with hσ
  have sl : Tendsto (fun j => (src y.primary ω a j : ℝ) / y.primary.scale j) atTop (𝓝 (σ * perimOf p)) := by
    have h1 := (P1697.source_lim' T a).mul pl
    have h2 : Tendsto (fun j => (src y.primary ω a j : ℝ) / y.primary.scale j - P560.sourceOf (P1697.tr y.primary ω j a) * ((per j : ℝ) / y.primary.scale j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
      filter_upwards [fe, hP.eventually_gt_atTop 0] with j ⟨c, z0, _, _, b1, b2, _⟩ hj
      rw [b1] at b2
      rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hj]
      exact div_le_div_of_nonneg_right b2 hj.le
    have h3 := h1.add h2
    rw [add_zero, hv] at h3
    exact h3.congr fun j => by ring
  have sle : ∀ᶠ j in atTop, src y.primary ω a j < per j := by
    filter_upwards [P1697.data_ev T a, fe] with j ⟨c, a1, _, _, _, a5, _⟩ ⟨c', z0, b1, _, b2, _⟩
    cases a1.symm.trans b1
    have : src y.primary ω a j = c.sourceIndex := by simp [src, a1]
    rw [this]; exact a5.trans_eq b2
  have hσ0 : 0 ≤ σ * perimOf p := ge_of_tendsto sl ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have hσ1 : σ * perimOf p ≤ perimOf p := le_of_tendsto_of_tendsto sl pl (by
    filter_upwards [sle, hP.eventually_gt_atTop 0] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
  have np := nat_lt hP hn pl hx1 0
  -- the distance from the active slot
  set ρ := Int.fract (x / perimOf p - σ) * perimOf p with hρ
  have hy : (x / perimOf p - σ) * perimOf p = x - σ * perimOf p := by field_simp
  obtain ⟨r, hr, hre⟩ : ∃ r : ℕ → ℕ, Tendsto (fun j => (r j : ℝ) / y.primary.scale j) atTop (𝓝 ρ) ∧ ∀ᶠ j in atTop, r j < per j ∧ (src y.primary ω a j + r j) % per j = n j := by
    rcases lt_trichotomy (σ * perimOf p) x with h | h | h
    · have e : ρ = x - σ * perimOf p := by
        rw [hρ, Int.fract_eq_self.2 ⟨?_, ?_⟩, hy]
        · exact (pos_of_mul_pos_left (hy ▸ sub_pos.2 h) h0P.le).le
        · exact lt_of_mul_lt_mul_right (by rw [hy]; linarith) h0P.le
      have q := nat_lt hP sl hn h 0
      refine ⟨fun j => n j - src y.primary ω a j, e ▸ sub_lim hn sl (q.mono fun j h => by omega), ?_⟩
      filter_upwards [q, np] with j q1 q2
      refine ⟨by omega, ?_⟩
      rw [show src y.primary ω a j + (n j - src y.primary ω a j) = n j by omega, Nat.mod_eq_of_lt (by omega)]
    · exfalso
      have e : ρ = 0 := by
        have : x / perimOf p - σ = 0 := by
          have := hy; rw [h, sub_self] at this
          exact (mul_eq_zero.1 this).resolve_right h0P.ne'
        rw [hρ, this, Int.fract_zero, zero_mul]
      exact hO.1.ne' e
    · have e : ρ = x + perimOf p - σ * perimOf p := by
        have h1 : Int.fract (x / perimOf p - σ) = x / perimOf p - σ + 1 := by
          rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨?_, ?_⟩]
          · refine le_of_mul_le_mul_right ?_ h0P
            rw [zero_mul, add_mul, hy]; linarith
          · refine lt_of_mul_lt_mul_right ?_ h0P.le
            rw [add_mul, hy]; linarith
        rw [hρ, h1, add_mul, hy]; ring
      have q := nat_lt hP hn sl h 0
      have hs : Tendsto (fun j => ((n j + per j : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (x + perimOf p)) := (hn.add pl).congr fun j => by push_cast; ring
      refine ⟨fun j => n j + per j - src y.primary ω a j, e ▸ sub_lim hs sl (sle.mono fun j h => by omega), ?_⟩
      filter_upwards [q, sle] with j q1 q2
      refine ⟨by omega, ?_⟩
      rw [show src y.primary ω a j + (n j + per j - src y.primary ω a j) = n j + per j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have zl : Tendsto (fun _ : ℕ => ((0 : ℕ) : ℝ) / y.primary.scale 0) atTop (𝓝 0) := by simp
  have r0 : ∀ᶠ j in atTop, 0 < r j := by
    have h0 : Tendsto (fun j => (((fun _ => 0 : ℕ → ℕ) j : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 0) := by simp
    exact (nat_lt hP h0 hr hO.1 0).mono fun j h => by omega
  rcases hO.2 with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · change ρ < _ at h1
    change c = ρ at h2
    refine ⟨r, h2 ▸ hr, ?_⟩
    filter_upwards [fe, hre, r0, nat_lt hP hr m0 h1 0, np] with j ⟨d, z0, c1, c2, c3, _, c4, _⟩ ⟨q1, q2⟩ q3 q4 q5
    have hnb : n j < d.disk.boundary.length := by rw [c3]; omega
    have hl : (z0.frame.sideList (sg 0)).length = len y.primary ω a j 0 0 := by rw [P1798.sg_len, P1798.state_len c2]
    refine ⟨d.disk.boundary[n j], ⟨d, c1, List.getElem?_eq_getElem hnb⟩, z0, c2, label_at _ _ q3 (by omega) ?_⟩
    rw [hl, c4 _ (by omega), show src y.primary ω a j + len y.primary ω a j 0 0 - (len y.primary ω a j 0 0 - r j) = src y.primary ω a j + r j by omega, c3]
    exact (congrArg _ q2).trans (List.getElem?_eq_getElem hnb)
  · change _ < ρ at h1
    change c = _ - ρ at h2
    refine ⟨fun j => per j - r j, h2 ▸ sub_lim pl hr (hre.mono fun j h => by have := h.1; omega), ?_⟩
    filter_upwards [fe, hre, r0, nat_lt hP m0 hr h1 2, np] with j ⟨d, z0, c1, c2, c3, _, _, c4⟩ ⟨q1, q2⟩ q3 q4 q5
    have hnb : n j < d.disk.boundary.length := by rw [c3]; omega
    have hl : (z0.frame.sideList (sg 1)).length = len y.primary ω a j 0 1 := by rw [P1798.sg_len, P1798.state_len c2]
    have hpj : per j = len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 := rfl
    refine ⟨d.disk.boundary[n j], ⟨d, c1, List.getElem?_eq_getElem hnb⟩, z0, c2, label_at _ _ (by omega) (by omega) ?_⟩
    rw [hl, c4 _ (by omega), show src y.primary ω a j + len y.primary ω a j 0 0 + 2 + (len y.primary ω a j 0 1 - (per j - r j)) = src y.primary ω a j + r j by omega, c3]
    exact (congrArg _ q2).trans (List.getElem?_eq_getElem hnb)

end CriticalFK.P2217
#print axioms CriticalFK.P2217.turn_of
