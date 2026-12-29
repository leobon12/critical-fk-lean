import CriticalFK.P2124Shape
import CriticalFK.P1192Chain

/-! P2124: labels of a window of the old rim on a disk: their lowest and highest place, and convergence of all numbers of a cut. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2124
open I01 P564 P1192

/-- The place on the disk (perimeter j) of the slot r of the old rim. -/
def putAt (α β γ : ℤ) (j r : ℕ) : ℝ := if α ≤ r ∧ (r : ℤ) < β then ((r + γ : ℤ) : ℝ) / j else 1

/-- The two ends which are read from the labels. -/
theorem ends_read {m : EntryMode} {α β γ : ℤ} {j ρ : ℕ} {r : ℕ → ℕ} (hm : ∀ k, m.2.2.1 k = .inr (putAt α β γ j (r k)))
    (hr : ∀ i < ρ, ∃ k, r k = i) (h0 : 0 ≤ α) (h1 : α + 2 ≤ β) (h2 : β ≤ ρ) (h3 : 0 ≤ α + γ) (h4 : β + γ ≤ j) :
    |(fixedExtra m).2.1 - ((α + γ : ℤ) : ℝ) / j| ≤ 1 / j ∧ |(fixedExtra m).2.2 - ((β + γ : ℤ) : ℝ) / j| ≤ 1 / j := by
  have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : (0 : ℤ) < j)
  have hin : ∀ q : ℕ, α ≤ q → (q : ℤ) < β → putAt α β γ j q = ((q + γ : ℤ) : ℝ) / j ∧ ((q + γ : ℤ) : ℝ) / j < 1 ∧
      ((α + γ : ℤ) : ℝ) / j ≤ ((q + γ : ℤ) : ℝ) / j ∧ ((q + γ : ℤ) : ℝ) / j ≤ ((β + γ : ℤ) : ℝ) / j := fun q a b => by
    refine ⟨ite_eq_left ⟨a, b⟩, ?_, ?_, ?_⟩
    · rw [div_lt_one hj]
      have : (q + γ : ℤ) < j := by omega
      exact_mod_cast this
    · gcongr
    · gcongr
  have hα : ((α + γ : ℤ) : ℝ) / j ≤ 1 := by
    rw [div_le_one hj]
    have : (α + γ : ℤ) ≤ j := by omega
    exact_mod_cast this
  have hα0 : 0 ≤ ((α + γ : ℤ) : ℝ) / j := div_nonneg (by exact_mod_cast h3) hj.le
  have low : ∀ k, ((α + γ : ℤ) : ℝ) / j ≤ P1192.lowLabel (m.2.2.1 k) := fun k => by
    rw [hm]
    simp only [P1192.lowLabel]
    split_ifs with h
    · by_cases hq : α ≤ r k ∧ (r k : ℤ) < β
      · rw [(hin _ hq.1 hq.2).1]; exact (hin _ hq.1 hq.2).2.2.1
      · rw [putAt, ite_eq_right hq]; exact hα
    · exact hα
  have high : ∀ k, labelOr 0 (m.2.2.1 k) ≤ ((β + γ : ℤ) : ℝ) / j := fun k => by
    have hβ : 0 ≤ ((β + γ : ℤ) : ℝ) / j := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ β + γ)) hj.le
    rw [hm]
    simp only [labelOr]
    split_ifs with h
    · by_cases hq : α ≤ r k ∧ (r k : ℤ) < β
      · rw [(hin _ hq.1 hq.2).1]; exact (hin _ hq.1 hq.2).2.2.2
      · rw [putAt, ite_eq_right hq] at h; exact absurd h (lt_irrefl _)
    · exact hβ
  constructor
  · obtain ⟨k, hk⟩ := hr (α + 1).toNat (by omega)
    have hk' : (r k : ℤ) = α + 1 := by rw [hk]; omega
    have h5 := hin (r k) (by omega) (by omega)
    have h6 : P1192.lowLabel (m.2.2.1 k) = ((α + γ : ℤ) : ℝ) / j + 1 / j := by
      have h7 : 0 < ((r k + γ : ℤ) : ℝ) / j := div_pos (by exact_mod_cast (by omega : (0 : ℤ) < r k + γ)) hj
      rw [hm, h5.1]
      simp only [P1192.lowLabel]
      rw [ite_eq_left ⟨h7, h5.2.1⟩, hk']
      push_cast; ring
    have h8 : (fixedExtra m).2.1 ≤ ((α + γ : ℤ) : ℝ) / j + 1 / j := h6 ▸ ciInf_le ⟨_, by rintro _ ⟨k, rfl⟩; exact low k⟩ k
    have h9 : ((α + γ : ℤ) : ℝ) / j ≤ (fixedExtra m).2.1 := le_ciInf low
    rw [abs_le]
    constructor <;> linarith [one_div_pos.2 hj]
  · obtain ⟨k, hk⟩ := hr (β - 1).toNat (by omega)
    have hk' : (r k : ℤ) = β - 1 := by rw [hk]; omega
    have h5 := hin (r k) (by omega) (by omega)
    have h6 : labelOr 0 (m.2.2.1 k) = ((β + γ : ℤ) : ℝ) / j - 1 / j := by
      rw [hm, h5.1]
      simp only [labelOr]
      rw [ite_eq_left h5.2.1, hk']
      push_cast; ring
    have h8 : ((β + γ : ℤ) : ℝ) / j - 1 / j ≤ (fixedExtra m).2.2 := h6 ▸ le_ciSup (f := fun k => labelOr 0 (m.2.2.1 k)) ⟨_, by rintro _ ⟨k, rfl⟩; exact high k⟩ k
    have h9 : (fixedExtra m).2.2 ≤ ((β + γ : ℤ) : ℝ) / j := ciSup_le high
    rw [abs_le]
    constructor <;> linarith [one_div_pos.2 hj]

/-! ### Limit data -/

/-- One jump of a sweep in the limit: number of the request, side, sign, size; for a jump down also how far the side went below its
start before it, and how far after it (all over P). -/
structure Spot where
  piece : ℕ
  side : F14.Side
  up : Bool
  size : ℝ
  low : ℝ
  land : ℝ

/-- Distance from the active slot to the old arc, along a side, at the start. -/
def outer (g : EntryFrame) : F14.Side → ℝ
  | .left => g.start * g.size
  | .right => (1 - g.stop) * g.size

/-- The first old slot which is left before the jump. -/
def Spot.edge (sp : Spot) (g : EntryFrame) : ℝ := max (outer g sp.side) sp.low

def childLo (g : EntryFrame) (sp : Spot) : ℝ := match sp.side with
  | .left => g.lo + (sp.edge g - outer g .left) / (g.slope * g.size)
  | .right => g.hi - (sp.land - outer g .right) / (g.slope * g.size)
def childHi (g : EntryFrame) (sp : Spot) : ℝ := match sp.side with
  | .left => g.lo + (sp.land - outer g .left) / (g.slope * g.size)
  | .right => g.hi - (sp.edge g - outer g .right) / (g.slope * g.size)
def childStart (g : EntryFrame) (sp : Spot) : ℝ := match sp.side with
  | .left => 1 - (sp.land - sp.edge g) / sp.size
  | .right => 0

/-- Limit data of the disk which is cut off by the jump sp of a sweep which starts at g. -/
def childFrame (k : Option ℕ × ℕ) (g : EntryFrame) (sp : Spot) : EntryFrame :=
  if sp.up = true then ⟨true, true, true, k, sp.size, [], 0, 1, 0, 1⟩ else
    if sp.land ≤ sp.edge g then ⟨true, true, false, k, sp.size, [], 0, 1, 0, 1⟩ else
      ⟨true, false, false, k, sp.size, g.pool, childLo g sp, childHi g sp, childStart g sp, g.slope * g.size / sp.size⟩

/-- Convergence of the numbers of a cut. `a` = place of the old arc on the rim, `t` = its place on the boundary. -/
structure Numbers (g : EntryFrame) (sp : Spot) (P : ℕ → ℝ) (ρ W a n t d j : ℕ → ℕ) (l : ℕ → ℤ) : Prop where
  scale : Tendsto P atTop atTop
  per : Tendsto (fun i => (W i : ℝ) / P i) atTop (𝓝 g.size)
  lo : Tendsto (fun i => (a i : ℝ) / ρ i) atTop (𝓝 g.lo)
  hi : Tendsto (fun i => ((a i + n i : ℕ) : ℝ) / ρ i) atTop (𝓝 g.hi)
  start : Tendsto (fun i => (t i : ℝ) / W i) atTop (𝓝 g.start)
  slope : Tendsto (fun i => (ρ i : ℝ) / W i) atTop (𝓝 g.slope)
  size : Tendsto (fun i => (j i : ℝ) / P i) atTop (𝓝 sp.size)
  low : Tendsto (fun i => (d i : ℝ) / P i) atTop (𝓝 sp.low)
  land : Tendsto (fun i => (l i : ℝ) / P i) atTop (𝓝 sp.land)
  fits : ∀ i, t i + n i ≤ W i

section
variable {g : EntryFrame} {sp : Spot} {P : ℕ → ℝ} {ρ W a n t d j : ℕ → ℕ} {l : ℕ → ℤ}

theorem ratio (hP : Tendsto P atTop atTop) {u v : ℕ → ℝ} {A B : ℝ} (hu : Tendsto (fun i => u i / P i) atTop (𝓝 A))
    (hv : Tendsto (fun i => v i / P i) atTop (𝓝 B)) (hB : B ≠ 0) : Tendsto (fun i => u i / v i) atTop (𝓝 (A / B)) := by
  refine (hu.div hv hB).congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem times {u v : ℕ → ℝ} {A B : ℝ} (hu : Tendsto (fun i => u i / v i) atTop (𝓝 A))
    (hv : Tendsto (fun i => v i / P i) atTop (𝓝 B)) (hB : B ≠ 0) : Tendsto (fun i => u i / P i) atTop (𝓝 (A * B)) := by
  refine (hu.mul hv).congr' ?_
  filter_upwards [hv.eventually_ne hB] with i hi
  have : v i ≠ 0 := fun h => hi (by rw [h, zero_div])
  field_simp

theorem Numbers.whole (N : Numbers g sp P ρ W a n t d j l) (h1 : 0 < g.size) :
    Tendsto (fun i => (ρ i : ℝ) / P i) atTop (𝓝 (g.slope * g.size)) := times N.slope N.per h1.ne'

theorem small (hP : Tendsto P atTop atTop) (r : ℝ) : Tendsto (fun i => r / P i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP

theorem Numbers.away (N : Numbers g sp P ρ W a n t d j l) (h1 : 0 < g.size) (h2 : 0 < g.slope) (h3 : 0 ≤ g.start)
    (s : F14.Side) : Tendsto (fun i => (outOf (t i) (n i) (W i) s : ℝ) / P i) atTop (𝓝 (outer g s)) := by
  have ht := times N.start N.per h1.ne'
  have hr := N.whole h1
  have hn : Tendsto (fun i => (n i : ℝ) / P i) atTop (𝓝 ((g.hi - g.lo) * (g.slope * g.size))) := by
    refine times ((N.hi.sub N.lo).congr fun i => ?_) hr (mul_pos h2 h1).ne'
    push_cast; ring
  cases s with
  | left =>
    have h5 : 0 ≤ g.start * g.size := mul_nonneg h3 h1.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun i => (t i : ℝ) / P i) (g := fun i => (t i : ℝ) / P i - 1 / P i) ?_ ht ?_ ?_
    · simpa only [sub_zero, outer] using ht.sub (small N.scale 1)
    all_goals
      filter_upwards [N.scale.eventually_gt_atTop 0] with i hi
      simp only [outOf]
    · rw [← sub_div]
      gcongr
      have : t i ≤ (max (t i) 1 - 1) + 1 := by omega
      have : (t i : ℝ) ≤ ((max (t i) 1 - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    · gcongr; omega
  | right =>
    have h5 : outer g .right = g.size - (g.start * g.size + (g.hi - g.lo) * (g.slope * g.size)) := by
      simp only [outer, EntryFrame.stop]; ring
    rw [h5]
    refine (N.per.sub (ht.add hn)).congr fun i => ?_
    simp only [outOf]
    rw [Nat.cast_sub (N.fits i)]
    push_cast; ring

theorem Numbers.brink (N : Numbers g sp P ρ W a n t d j l) (h1 : 0 < g.size) (h2 : 0 < g.slope) (h3 : 0 ≤ g.start) :
    Tendsto (fun i => ((max (outOf (t i) (n i) (W i) sp.side) (d i) : ℕ) : ℝ) / P i) atTop (𝓝 (sp.edge g)) := by
  refine ((N.away h1 h2 h3 sp.side).max N.low).congr' ?_
  filter_upwards [N.scale.eventually_gt_atTop 0] with i hi
  rw [Nat.cast_max, max_div_div_right hi.le]

/-- **Ends and shift of the cut converge.** -/
theorem Numbers.cuts (N : Numbers g sp P ρ W a n t d j l) (h1 : 0 < g.size) (h2 : 0 < g.slope) (h3 : 0 ≤ g.start) (h5 : 0 < sp.size) :
    let p0 := fun i => max (outOf (t i) (n i) (W i) sp.side) (d i)
    Tendsto (fun i => (cutLo (a i) (t i) (W i) (p0 i) (l i) sp.side : ℝ) / ρ i) atTop (𝓝 (childLo g sp)) ∧
    Tendsto (fun i => (cutHi (a i) (t i) (W i) (p0 i) (l i) sp.side : ℝ) / ρ i) atTop (𝓝 (childHi g sp)) ∧
    Tendsto (fun i => ((cutLo (a i) (t i) (W i) (p0 i) (l i) sp.side + cutShift (a i) (t i) (W i) (j i) (l i) sp.side : ℤ) : ℝ) / j i) atTop
      (𝓝 (childStart g sp)) ∧
    Tendsto (fun i => ((cutHi (a i) (t i) (W i) (p0 i) (l i) sp.side + cutShift (a i) (t i) (W i) (j i) (l i) sp.side : ℤ) : ℝ) / j i) atTop
      (𝓝 (childStart g sp + (sp.land - sp.edge g) / sp.size)) ∧
    Tendsto (fun i => (ρ i : ℝ) / j i) atTop (𝓝 (g.slope * g.size / sp.size)) := by
  intro p0
  have hr := N.whole h1
  have hR : g.slope * g.size ≠ 0 := (mul_pos h2 h1).ne'
  have ht := times N.start N.per h1.ne'
  have he : Tendsto (fun i => (p0 i : ℝ) / P i) atTop (𝓝 (sp.edge g)) := N.brink h1 h2 h3
  have ha := times N.lo hr hR
  have hb := times N.hi hr hR
  have hn : Tendsto (fun i => (n i : ℝ) / P i) atTop (𝓝 ((g.hi - g.lo) * (g.slope * g.size))) := by
    refine times ((N.hi.sub N.lo).congr fun i => ?_) hr hR
    push_cast; ring
  have h0 := small N.scale 1
  have hs := h5.ne'
  have two : ∀ {u : ℕ → ℝ} {A : ℝ}, Tendsto (fun i => u i / P i) atTop (𝓝 (A * (g.slope * g.size))) → Tendsto (fun i => u i / ρ i) atTop (𝓝 A) :=
    fun h => by simpa [mul_div_cancel_right₀ _ hR] using ratio N.scale h hr hR
  have three : ∀ {u : ℕ → ℝ} {A : ℝ}, Tendsto (fun i => u i / P i) atTop (𝓝 (A * sp.size)) → Tendsto (fun i => u i / j i) atTop (𝓝 A) :=
    fun h => by simpa [mul_div_cancel_right₀ _ hs] using ratio N.scale h N.size hs
  have hstop : g.stop = g.start + g.slope * (g.hi - g.lo) := rfl
  refine ⟨two ?_, two ?_, three ?_, three ?_, ratio N.scale hr N.size hs⟩
  all_goals
    cases hsd : sp.side
    all_goals simp only [childLo, childHi, childStart, cutLo, cutHi, cutShift, hsd, outer, hstop]
  · have := (((ha.add he).sub ht).add h0)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · have := (((N.per.sub N.land).add ha).sub ht)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · have := (((ha.add N.land).sub ht).add h0)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · have := (((N.per.sub he).add ha).sub ht)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · have := ((N.size.sub N.land).add he)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · refine ((tendsto_const_nhds (x := (0 : ℝ))).congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · ring
  · refine (N.size.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
  · have := (N.land.sub he)
    refine (this.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · push_cast; ring
    · field_simp; ring
end

end CriticalFK.P2124
