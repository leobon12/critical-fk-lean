import CriticalFK.P432Tgt
import CriticalFK.P432Marks
import CriticalFK.P291Totals
import MoT.S16C2C

/-! P432, part 8 (geometry): the piece may be read in any chart; the right piece of `c` over the point 1 ends when `c` enters the domain of the line; the
opening of the first left piece of `Z` is at -1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open CriticalFK.P431 (mv mv_inj inv_mv mv_inv mv_half mv_image mv_cont mv_chart mv_pole mv_one mv_real mv_zero mvH view_pole view_zero view_pt)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-- A chart of the closed half-plane is determined by its values inside and on the real line. -/
theorem closed_cases {z : Sph} (hz : z ∈ closure half) : z = pole ∨ (∃ w ∈ H, z = pt w) ∨ ∃ t : ℝ, z = realPt t := by
  rcases N5_3Fin.closed_half_cases hz with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · rcases (show 0 ≤ w.im from hw).eq_or_lt with h | h
    · exact Or.inr (Or.inr ⟨w.re, congrArg pt (Complex.ext rfl (by simpa using h.symm))⟩)
    · exact Or.inr (Or.inl ⟨w, h, rfl⟩)

namespace Tgt
variable {X c Z : Curve} {p : Piece} {v t t₂ : ℝ} (T : Tgt X c Z p v t t₂)
include T

/-- **Another description of the piece.** -/
theorem rechart {p' : Piece} (hp' : Pc X .left p') (hU : p'.U = p.U) : ∃ v', Tgt X c Z p' v' t t₂ := by
  obtain ⟨α, hα, k1, k2, -, -, -⟩ :=
    determined (goodWalls_chord (c := fun _ => X) T.gX.1 (outwards T.gX) _) T.hp hp' hU.symm pole_notMem_half
  have hpole : p'.F pole = p.F pole := by
    have ha := determined (goodWalls_chord (c := fun _ => X) T.gX.1 (outwards T.gX) _) T.hp hp' hU.symm pole_notMem_half
    obtain ⟨-, -, -, -, -, -, eb⟩ := ha
    rw [(inn hp').1.2.2, (inn T.hp).1.2.2, eb]
  have hv := T.hv
  refine ⟨α * v, T.gX, T.gc, T.gZ, hp', mul_pos hα hv, ?_, T.ht, T.ht₂, T.e1.trans hpole.symm, T.e2, ?_, T.off⟩
  · rw [show -(α * v) = α * (-v) by ring, ← k2]; exact T.hm
  · rw [T.e3]
    refine MoT.S16C2.map_congr' fun z hz => ?_
    show p.F (S41.viewSphere v z) = p'.F (S41.viewSphere (α * v) z)
    rcases closed_cases (T.gZ.2.2.2 hz) with rfl | ⟨w, hw, rfl⟩ | ⟨x, rfl⟩
    · rw [view_pole, view_pole, k2]; congr 2; ring
    · have hw0 : w ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hw))
      rw [view_pt _ hw0, view_pt _ hw0, k1 _ (view_half hv hw).1]
      congr 2; push_cast; ring
    · rcases eq_or_ne x 0 with rfl | hx
      · rw [real_zero, view_zero, view_zero, hpole]
      · rw [view_real hx, view_real hx, k2]; congr 2; ring

/-- The outer time of -1 in `p`, and what it says about the contacts of `X`: a contact with the left ray before `t` is in (-1,0]. -/
theorem early {u y : ℝ} (hu : u ∈ Ico 0 t) (e : X.run u = realPt (-y)) : y < 1 := by
  by_contra hy
  have hy : 1 ≤ y := not_lt.1 hy
  obtain ⟨Y, mY, hY⟩ := ray_run .left
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans T.ht.2.le⟩
  have hs : X.run u ∈ shore .left := by rw [e, real_shore]; simp only [Side.sign]; linarith
  obtain ⟨w, hw, ew⟩ := ray_time hs
  have h0 := (out T.hp).2.2.2.2.2.2.1
  have h7 := (out T.hp).2.2.2.2.2.2.2 v T.hv
  have hk : p.u .left v ∈ Ioo (p.a .left) (p.b .left) := h0 ▸ mem_image_of_mem _ (show v ∈ Ioi (0 : ℝ) from T.hv)
  have hk' : p.u .left v ∈ Ioo (0 : ℝ) 1 := ⟨(times T.hp .left).1.trans_lt hk.1, hk.2.trans_le (times T.hp .left).2.2⟩
  have e1 : Y (p.u .left v) = 1 := by
    rw [(hY _ hk').2] at h7
    have h9 : p.F (realPt (-v)) = realPt (-Y (p.u .left v)) := by simpa [Side.sign] using h7
    have := real_inj (h9.symm.trans T.hm); linarith
  have hw' : w ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => ?_⟩
    · rw [← h, ray_zero, e, ← real_zero] at ew; have := real_inj ew; linarith
    · rw [h, ray_one, e] at ew; exact real_ne_pole _ ew.symm
  have e2 : Y w = y := by
    rw [(hY _ hw').2, e] at ew
    have := real_inj ew
    have h9 : Side.left.sign * Y w = -Y w := by simp [Side.sign]
    linarith
  have h1 : p.a .left < w := by
    refine hk.1.trans_le (not_lt.1 fun h => ?_)
    have := mY hw' hk' h
    rw [e1, e2] at this; linarith
  have h2 : p.a .right < u := (contact T.gX (S13G.time_a T.hp _) huI (S13G.time_a T.hp _) hw (marks T.hp).1 ew.symm).2 h1
  exact gap T.gX T.hp ⟨h2, by rw [show p.b Side.left.opp = t from T.time_eq]; exact hu.2⟩ hs

/-- **The right piece of `c` over the point 1** ends at the time `t₁`. -/
theorem over_one {t₁ : ℝ} {θ : ℝ → ℝ} (N : Nest (Phi p v) Z c t₁ θ) (hN : ∀ u ∈ Ico 0 t₁, ∃ u' ∈ Ico 0 t, c.run u = bv (X.run u'))
    (h1 : (1 : ℝ) ∉ c.realTrace) : ∃ q, Pc c .right q ∧ q.b .left = t₁ ∧ ∃ x > 0, q.F (realPt x) = realPt 1 := by
  obtain ⟨q, hq, x, hx, ex⟩ := P291.cover_outer (s := .right) T.gc (v := 1) (by show 0 < Side.right.sign * 1; simp [Side.sign]) h1
  have hq : Pc c .right q := hq
  have hx : 0 < x := hx
  have ex : q.F (realPt x) = realPt 1 := by simpa [Side.sign] using ex
  refine ⟨q, hq, ?_, x, hx, ex⟩
  obtain ⟨Y, mY, hY⟩ := ray_run .right
  have hk : q.u .right x ∈ Ioo (q.a .right) (q.b .right) := (out hq).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)
  have hk' : q.u .right x ∈ Ioo (0 : ℝ) 1 := ⟨(times hq .right).1.trans_lt hk.1, hk.2.trans_le (times hq .right).2.2⟩
  have e1 : Y (q.u .right x) = 1 := by
    have h7 := (out hq).2.2.2.2.2.2.2 x hx
    rw [(hY _ hk').2] at h7
    have h9 : q.F (realPt x) = realPt (Y (q.u .right x)) := by simpa [Side.sign] using h7
    exact (real_inj (h9.symm.trans ex))
  -- a contact with the right ray at the point `y`, time `u`
  have key : ∀ {u y : ℝ}, u ∈ Icc (0 : ℝ) 1 → 0 < y → c.run u = realPt y → ∃ w ∈ Ioo (0 : ℝ) 1, c.run u = (rayCurve .right).run w ∧ Y w = y := by
    intro u y hu hy e
    have hs : c.run u ∈ shore .right := by rw [e, real_shore]; simpa [Side.sign] using hy.le
    obtain ⟨w, hw, ew⟩ := ray_time hs
    have hw' : w ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => ?_⟩
      · rw [← h, ray_zero, e, ← real_zero] at ew; exact hy.ne (real_inj ew)
      · rw [h, ray_one, e] at ew; exact real_ne_pole _ ew.symm
    refine ⟨w, hw', ew.symm, ?_⟩
    rw [(hY _ hw').2, e] at ew
    simpa [Side.sign] using real_inj ew
  obtain ⟨y₁, hy₁, ey⟩ := T.phi_zero
  have et : c.run t₁ = realPt y₁ := by rw [← N.zero, ← N.run 0 ⟨le_rfl, zero_le_one⟩, show Z.run 0 = pt 0 from T.gZ.2.1, ey]
  have htI : t₁ ∈ Icc (0 : ℝ) 1 := ⟨N.t0.le, N.t1.le⟩
  obtain ⟨w₁, hw₁, ew₁, eY₁⟩ := key htI (by linarith) et
  have hlt : q.u .right x < w₁ := by
    by_contra h
    have := mY.monotoneOn hw₁ hk' (not_lt.1 h)
    rw [e1, eY₁] at this; linarith
  have ha : q.a .left < t₁ := (contact (s := .right) T.gc (S13G.time_a hq .left) htI (S13G.time_a hq _) ⟨hw₁.1.le, hw₁.2.le⟩ (marks hq).1 ew₁).2 (hk.1.trans hlt)
  have hb : q.b .left ≤ t₁ := not_lt.1 fun h => gap (s := .right) T.gc hq ⟨ha, h⟩ N.right
  refine le_antisymm hb (not_lt.1 fun h => ?_)
  -- an earlier end would be a contact of `X` beyond -1
  have hbI := S13G.time_b hq .left
  obtain ⟨u', hu', eu⟩ := hN _ ⟨hbI.1, h⟩
  have hb1 : q.b .right < 1 := by
    refine lt_of_le_of_ne (times hq .right).2.2 fun h' => ?_
    have h2 := (marks hq).2
    rw [h', ray_one] at h2
    have h3 := T.gc.1 hbI ⟨zero_le_one, le_rfl⟩ (h2.trans T.gc.2.2.1.symm)
    have : q.b .left = 1 := h3
    linarith [N.t1]
  have hbm : q.b .right ∈ Ioo (0 : ℝ) 1 := ⟨hk'.1.trans hk.2, hb1⟩
  have eb : c.run (q.b .left) = realPt (Y (q.b .right)) := by
    have := (marks hq).2
    rw [(hY _ hbm).2] at this
    simpa [Side.sign, Side.opp] using this
  have hY1 : 1 < Y (q.b .right) := by rw [← e1]; exact mY hk' hbm hk.2
  set y := Y (q.b .right)
  have eX : X.run u' = realPt (-(y / (y - 1))) := by
    have h2 : mv (c.run (q.b .left)) = X.run u' := by rw [eu]; exact mv_inv _
    rw [← h2, eb, mv_real hY1.ne']; congr 1
    rw [show 1 - y = -(y - 1) by ring, div_neg]
  have := T.early hu' eX
  rw [div_lt_one (by linarith)] at this
  linarith

/-- **The opening of the first left piece of `Z`** is at -1: the opening of `p`. -/
theorem first_mark {t₁ : ℝ} {θ : ℝ → ℝ} (N : Nest (Phi p v) Z c t₁ θ) (hN : ∀ u ∈ Ico 0 t₁, ∃ u' ∈ Ico 0 t, c.run u = bv (X.run u'))
    {q r : Piece} (hr : Pc c .left r) (hra : r.a .right < t₁) {y : ℝ} (hy : 0 < y) {g : ℝ} (hg : 0 < g) (e : Phi p v (q.F (realPt (-y))) = r.F (pt 0))
    (eg : q.F (realPt (-y)) = realPt (-g)) : g = 1 := by
  have haI := S13G.time_a hr .right
  have e1 : r.F (pt 0) = c.run (r.a .right) := (inn hr).1.2.1
  obtain ⟨u', hu', eu⟩ := hN _ ⟨haI.1, hra⟩
  have hu'I : u' ∈ Icc (0 : ℝ) 1 := ⟨hu'.1, hu'.2.le.trans T.ht.2.le⟩
  have e2 : p.F (S41.viewSphere v (realPt (-g))) = X.run u' := by
    refine bv_inj ?_
    rw [← eu, ← e1, ← e, eg]; rfl
  have hs : X.run u' ∈ shore .left := by
    have h1 : c.run (r.a .right) ∈ shore .left := mark_a (s := .left) hr
    have h2 : mv (c.run (r.a .right)) = X.run u' := by rw [eu]; exact mv_inv _
    rw [← h2]
    rcases shore_cases h1 with h3 | ⟨a, ha, h3⟩
    · exfalso
      have := T.gc.1 haI ⟨zero_le_one, le_rfl⟩ (h3.trans T.gc.2.2.1.symm)
      linarith [N.t1]
    · have ha : a ≤ 0 := by simpa [Side.sign] using ha
      rw [h3, mv_real (by linarith), real_shore]
      have : 0 ≤ (-a) / (1 - a) := div_nonneg (by linarith) (by linarith)
      simp only [Side.sign]; rw [neg_div] at this; linarith
  rw [view_real (by linarith : -g ≠ 0)] at e2
  have e3 : -v - v / -g = v / g - v := by rw [div_neg]; ring
  rw [e3] at e2
  have hv := T.hv
  rcases lt_trichotomy g 1 with h | h | h
  · exfalso
    have h1 : 0 < v / g - v := by
      have : v < v / g := by rw [lt_div_iff₀ hg]; nlinarith
      linarith
    have h2 := (inn T.hp).2.2.2.2.2.2.2 _ h1
    have h3 : p.u .right (v / g - v) ∈ Ioo (p.a .right) (p.b .right) := (inn T.hp).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show _ ∈ Ioi (0 : ℝ) from h1)
    have h4 : p.F (realPt (v / g - v)) = X.run (p.u .right (v / g - v)) := by simpa [Side.sign, Side.opp] using h2
    exact gap T.gX T.hp h3 (h4 ▸ e2 ▸ hs)
  · exact h
  · exfalso
    have h1 : v / g < v := div_lt_self hv h
    have h0 : 0 < v / g := div_pos hv hg
    obtain ⟨ρ, -, e4, -, -, h5⟩ := T.left_val (y := v - v / g) (by linarith)
    rw [show -(v - v / g) = v / g - v by ring, e2] at e4
    exact h5 (e4 ▸ ⟨u', hu'I, rfl⟩)

end Tgt
end CriticalFK.P432
