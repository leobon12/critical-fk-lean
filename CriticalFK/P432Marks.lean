import CriticalFK.P432Move

/-! P432, part 3 (geometry): the times and the charts of the pieces which correspond, and the first left piece. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {W c : Curve} {s : Side} {p q : Piece} {Φ : SphereMap} {t' : ℝ} {θ : ℝ → ℝ}

theorem mark_a (hp : Pc W s p) : W.run (p.a s.opp) ∈ shore s := by rw [(marks hp).1]; exact ray_mem_shore s (time_a hp s)
theorem mark_b (hp : Pc W s p) : W.run (p.b s.opp) ∈ shore s := by rw [(marks hp).2]; exact ray_mem_shore s (time_b hp s)

namespace Nest
variable (N : Nest Φ W c t' θ)
include N

theorem run_a (hq : Pc W s q) : Φ (q.F (pt 0)) = c.run (θ (q.a s.opp)) := by
  rw [(inn hq).1.2.1]; exact N.run _ (time_a hq _)
theorem run_b (hq : Pc W s q) : Φ (q.F pole) = c.run (θ (q.b s.opp)) := by
  rw [(inn hq).1.2.2]; exact N.run _ (time_b hq _)

/-- The last time. -/
theorem time_b (hq : Pc W s q) (hp : Pc c s p) (h : ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp)) :
    p.b s.opp = θ (q.b s.opp) := by
  obtain ⟨q0, q1, q2⟩ := times hq s.opp
  obtain ⟨t, ht⟩ := exists_between q1
  have hbI : q.b s.opp ∈ Icc (0 : ℝ) 1 := S13G.time_b hq _
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨q0.trans ht.1.le, ht.2.le.trans q2⟩
  have h1 := h t ht
  have h2 : θ t < θ (q.b s.opp) := N.mono htI hbI ht.2
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, e⟩ := N.surj (show p.b s.opp ∈ Icc t' 1 from ⟨(N.mem htI).1.trans h1.2.le, (S13G.time_b hp _).2⟩)
    have h3 : t < b := (N.mono.lt_iff_lt htI hb).1 (by rw [e]; exact h1.2)
    have h4 := (N.con s b ⟨htI.1.trans_lt h3, hb.2⟩).1 (by rw [e]; exact mark_b hp)
    have h5 : q.b s.opp ≤ b := not_lt.1 fun h6 => gap N.gW hq ⟨ht.1.trans h3, h6⟩ h4
    -- the converse inequality comes from the other contact
    have h6 : c.run (θ (q.b s.opp)) ∈ shore s := (N.con s _ ⟨htI.1.trans_lt ht.2, hbI.2⟩).2 (mark_b hq)
    exact not_lt.1 fun h7 => gap N.gc hp ⟨h1.1.trans h2, h7⟩ h6
  · obtain ⟨b, hb, e⟩ := N.surj (show p.b s.opp ∈ Icc t' 1 from ⟨(N.mem htI).1.trans h1.2.le, (S13G.time_b hp _).2⟩)
    have h3 : t < b := (N.mono.lt_iff_lt htI hb).1 (by rw [e]; exact h1.2)
    have h4 := (N.con s b ⟨htI.1.trans_lt h3, hb.2⟩).1 (by rw [e]; exact mark_b hp)
    have h5 : q.b s.opp ≤ b := not_lt.1 fun h6 => gap N.gW hq ⟨ht.1.trans h3, h6⟩ h4
    rw [← e]; exact N.mono.monotoneOn hbI hb h5

/-- The first time, for every piece but the first left one. -/
theorem time_a (hq : Pc W s q) (hp : Pc c s p) (h : ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp))
    (hs : s = .right ∨ 0 < q.a s.opp) : p.a s.opp = θ (q.a s.opp) := by
  obtain ⟨q0, q1, q2⟩ := times hq s.opp
  obtain ⟨t, ht⟩ := exists_between q1
  have haI : q.a s.opp ∈ Icc (0 : ℝ) 1 := S13G.time_a hq _
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨q0.trans ht.1.le, ht.2.le.trans q2⟩
  have h1 := h t ht
  have h2 : θ (q.a s.opp) < θ t := N.mono haI htI ht.1
  have h6 : c.run (θ (q.a s.opp)) ∈ shore s := by
    rcases q0.eq_or_lt with h0 | h0
    · rcases hs with rfl | hs
      · rw [← h0, N.zero]; exact N.right
      · exact absurd h0 hs.ne
    · exact (N.con s _ ⟨h0, haI.2⟩).2 (mark_a hq)
  have h7 : θ (q.a s.opp) ≤ p.a s.opp := not_lt.1 fun h7 => gap N.gc hp ⟨h7, h2.trans h1.2⟩ h6
  refine le_antisymm ?_ h7
  obtain ⟨a, ha, e⟩ := N.surj (show p.a s.opp ∈ Icc t' 1 from ⟨(N.mem haI).1.trans h7, (S13G.time_a hp _).2⟩)
  have h3 : a < t := (N.mono.lt_iff_lt ha htI).1 (by rw [e]; exact h1.1)
  rw [← e]
  refine N.mono.monotoneOn ha haI (not_lt.1 fun h5 => ?_)
  exact gap N.gW hq ⟨h5, h3.trans ht.2⟩ ((N.con s a ⟨q0.trans_lt h5, ha.2⟩).1 (by rw [e]; exact mark_a hp))

/-- The first left piece begins before `t'`. -/
theorem first_a (hq : Pc W .left q) (hp : Pc c .left p) (h : ∀ t ∈ Ioo (q.a .right) (q.b .right), θ t ∈ Ioo (p.a .right) (p.b .right))
    (h0 : q.a .right = 0) : p.a .right < t' := by
  by_contra hn
  have hmem : p.a .right ∈ Icc t' 1 := ⟨not_lt.1 hn, (S13G.time_a hp _).2⟩
  obtain ⟨a, ha, e⟩ := N.surj hmem
  have hm : c.run (p.a .right) ∈ shore .left := mark_a (s := .left) hp
  rcases ha.1.eq_or_lt with h1 | h1
  · rw [← e, ← h1, N.zero] at hm; exact N.left hm
  · obtain ⟨-, q1, q2⟩ := times hq .right
    have hs := (N.con .left a ⟨h1, ha.2⟩).1 (by rw [e]; exact hm)
    rcases lt_or_ge a (q.b .right) with h2 | h2
    · exact gap (s := .left) N.gW hq ⟨h0 ▸ h1, h2⟩ hs
    · obtain ⟨t, ht⟩ := exists_between q1
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨h0 ▸ ht.1.le, ht.2.le.trans q2⟩
      have := (N.mono.lt_iff_lt ha htI).1 (by rw [e]; exact (h t ht).1)
      linarith [ht.2]

theorem dom_p (hU : p.U = Φ '' q.U) (hq : Pc W s q) : pole ∉ p.U := by
  rw [hU]; exact fun h => N.dom_pole (image_mono ((piece_sub hq).trans sdiff_subset) h)

/-- **The chart**, for every piece but the first left one: the same up to a dilation. -/
theorem chart_eq (hq : Pc W s q) (hp : Pc c s p) (hU : p.U = Φ '' q.U)
    (h : ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp)) (hs : s = .right ∨ 0 < q.a s.opp) :
    ∃ α : ℝ, 0 < α ∧ ∀ z ∈ H, p.F (pt z) = Φ (q.F (pt (α * z))) := by
  have h0 : p.F (pt 0) = (Φ ∘ q.F) (realPt 0) := by
    rw [real_zero, (inn hp).1.2.1, N.time_a hq hp h hs]; exact (N.run_a hq).symm
  have h1 : p.F pole = (Φ ∘ q.F) pole := by rw [(inn hp).1.2.2, N.time_b hq hp h]; exact (N.run_b hq).symm
  obtain ⟨α, hα, k, -⟩ := chart_marks (hp.2 .left).1 (hU ▸ N.chart_q hq) (N.dom_p hU hq) (N.inj_q hq) h0 h1
  exact ⟨α, hα, fun z hz => by rw [k z hz]; simp⟩

/-- **The chart of the first left piece**: the point `x` of its right bank at the time `t'` goes to 0. -/
theorem chart_first (hq : Pc W .left q) (hp : Pc c .left p) (hU : p.U = Φ '' q.U)
    (h : ∀ t ∈ Ioo (q.a .right) (q.b .right), θ t ∈ Ioo (p.a .right) (p.b .right)) (h0 : q.a .right = 0) :
    ∃ α x : ℝ, 0 < α ∧ 0 < x ∧ p.u .right x = t' ∧ ∀ z ∈ H, p.F (pt z) = Φ (q.F (pt (α * (z - x)))) := by
  have hi := N.inj_q hq
  have G := N.chart_q hq
  have hpi := piece_inj N.gc hp
  have h1 : p.F pole = (Φ ∘ q.F) pole := by
    rw [(inn hp).1.2.2]; exact (congrArg c.run (N.time_b (s := .left) hq hp h)).trans (N.run_b hq).symm
  obtain ⟨y, hy, ey⟩ := closure_image G (hU ▸ closure_chart (hp.2 .left).1 (z := pt 0) (real_zero ▸ real_closed 0))
  have hyh : y ∉ half := fun hh => by
    have h2 : p.F (pt 0) ∈ p.U := by rw [hU, ← ey]; exact ⟨_, (hq.2 .left).1.1.1.2.2.1.mapsTo hh, rfl⟩
    exact (piece_sub hp h2).2 ⟨_, S13G.time_a hp .right, (inn hp).1.2.1.symm⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℝ, y = realPt m := by
    rcases Lib.N5_3Fin.closed_half_cases hy with rfl | ⟨w, hw, rfl⟩
    · exact absurd (hpi (real_zero ▸ real_closed 0) pole_closed (ey.symm.trans h1.symm)) (OnePoint.coe_ne_infty _)
    · have h0 : w.im = 0 := le_antisymm (not_lt.1 fun h1 => hyh ⟨w, h1, rfl⟩) hw
      exact ⟨w.re, congrArg pt (Complex.ext rfl (by simpa using h0))⟩
  obtain ⟨α, hα, k1, k2⟩ := chart_marks (hp.2 .left).1 (hU ▸ G) (N.dom_p hU hq) hi ey.symm h1
  have ht' : t' ∈ Ioo (p.a .right) (p.b .right) := by
    refine ⟨N.first_a hq hp h h0, ?_⟩
    obtain ⟨-, q1, q2⟩ := times hq .right
    obtain ⟨t, ht⟩ := exists_between q1
    exact (N.mem ⟨h0 ▸ ht.1.le, ht.2.le.trans q2⟩).1.trans_lt (h t ht).2
  obtain ⟨x, hx, ex⟩ : t' ∈ p.u .right '' Ioi 0 := (inn hp).2.2.2.2.2.2.1 ▸ ht'
  have hx : 0 < x := hx
  have e1 : p.F (realPt x) = c.run t' := by
    have := (inn hp).2.2.2.2.2.2.2 x hx
    rw [show Side.left.opp.sign * x = x by simp [Side.sign, Side.opp]] at this
    rw [this]; exact congrArg c.run ex
  have e2 : (Φ ∘ q.F) (realPt 0) = c.run t' := by
    rw [real_zero, ← N.zero, ← h0]; exact N.run_a hq
  have e3 : α * x + m = 0 := real_inj (hi (real_closed _) (real_closed _) ((k2 x).symm.trans (e1.trans e2.symm)))
  refine ⟨α, x, hα, hx, ex, fun z hz => ?_⟩
  rw [k1 z hz]
  show Φ (q.F _) = _
  congr 3
  have : m = -(α * x) := by linarith
  rw [this]; push_cast; ring

/-- **Every later piece of `c` comes from a piece of `W`.** -/
theorem back (hp : Pc c s p) (hb : t' < p.b s.opp) : ∃ q, Pc W s q ∧ p.U = Φ '' q.U ∧
    ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨p0, p1, p2⟩ := times hp s.opp
  obtain ⟨r, hr⟩ := exists_between (max_lt hb p1)
  have hr1 : t' < r := (le_max_left _ _).trans_lt hr.1
  have hr2 : p.a s.opp < r := (le_max_right _ _).trans_lt hr.1
  obtain ⟨t, ht, rfl⟩ := N.surj (show r ∈ Icc t' 1 from ⟨hr1.le, hr.2.le.trans p2⟩)
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, N.zero] at hr1; exact absurd hr1 (lt_irrefl _)
    · exact h
  have h1 : W.run t ∉ shore s := fun h => gap N.gc hp ⟨hr2, hr.2⟩ ((N.con s t ⟨ht0, ht.2⟩).2 h)
  obtain ⟨q, hq, hqt⟩ := (chord_iff N.gW ht).1 h1
  obtain ⟨p', hp', hU, h2⟩ := N.piece hq
  have e : p.U = p'.U := overlap N.gc hp hp' s.opp ⟨hr2, hr.2⟩ (h2 t hqt)
  obtain ⟨-, -, -, -, -, ea, eb⟩ :=
    determined (goodWalls_chord (c := fun _ => c) N.gc.1 (outwards N.gc) _) hp hp' e pole_notMem_half
  exact ⟨q, hq, e.trans hU, by rw [ea, eb]; exact h2⟩

/-- The first left piece of `W` exists. -/
theorem exists_first (h : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, W.run t ∉ shore .left) : ∃ q, Pc W .left q ∧ q.a .right = 0 := by
  obtain ⟨ε, hε, h⟩ := h
  set t := min (ε / 2) (1 / 2) with ht
  have t0 : 0 < t := lt_min (by linarith) (by norm_num)
  have t1 : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have t2 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨q, hq, hqt⟩ := (chord_iff (s := .left) N.gW ⟨t0.le, t2⟩).1 (h t ⟨t0, t1⟩)
  refine ⟨q, hq, le_antisymm (not_lt.1 fun h1 => ?_) (S13G.time_a hq .right).1⟩
  exact h _ ⟨h1, hqt.1.trans t1⟩ (mark_a (s := .left) hq)

end Nest
end CriticalFK.P432
