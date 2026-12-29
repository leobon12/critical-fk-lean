import CriticalFK.P1647Defs
import CriticalFK.P1647Tops
import CriticalFK.P1647Record

/-! P1647: whether the active slot of one cut is an old slot at another cut settles. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P1153 P1374 P965 P1644

theorem fixed_true {f : ℕ → Prop} (h : ∀ᶠ j in atTop, f j) : Fixed f := ⟨True, h.mono fun _ hj => eq_true hj⟩
theorem fixed_false {f : ℕ → Prop} (h : ∀ᶠ j in atTop, ¬ f j) : Fixed f := ⟨False, h.mono fun _ hj => eq_false hj⟩

/-- **The tops settle.** -/
theorem TopsFixed_of (hT : S48.TreeExists) (hF : S48.FanTheorem) : TopsFixed := by
  intro Ω _ p hp hm h
  filter_upwards [set3_ae hT hF hp hm] with z S hadm n t u s ht hu
  have g := S.ready.base
  by_cases hc : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j z.1) n = some c
  swap
  · refine fixed_false ((not_frequently.1 hc).mono fun j hj => ?_)
    rintro ⟨y, -, hy, -⟩
    exact hj (P1311.state_caller (by rw [hy]; rfl))
  have hc' := P1513.persist g n hc
  obtain ⟨a, v, hv, hf⟩ := follow g n hc'
  have hV := hadm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc' hV ht
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc' hV hu
  by_cases ho : ∃ᶠ j in atTop, f j < f' j
  swap
  · refine fixed_false ?_
    filter_upwards [not_frequently.1 ho, hc', e, e'] with j r1 ⟨c, r0⟩ r2 r3
    rintro ⟨z1, w1, h1, h2, h3⟩
    rw [r2.1] at h1; rw [r3.1] at h2
    rcases (not_lt.1 r1).lt_or_eq with q | q
    · have h0 : 0 < (mosaicTrace (p.finite j z.1) n).length := by omega
      exact active_gone r0 q h2 h1 ((mem_boundary (valid_state r0 h0 h1)).2 (.inr (.inr ⟨_, _, h3⟩)))
    · rw [q] at h2
      cases h1.symm.trans h2
      exact absurd h3 (by simp)
  have ho := P1513.order_persist g hv C.fin C'.fin ho
  have hFi := S.fine a v hv
  -- the comparison in terms of lengths
  have low : ∀ᶠ j in atTop, OldTop (p.finite j z.1) (p.scale j) h z.2 n t u s → Rec p z.1 a f f' (num s) j := by
    filter_upwards [ho, hc', hf, e, e'] with j r1 ⟨c, r0⟩ rf r2 r3
    rintro ⟨z1, w1, h1, h2, h3⟩ i i1 i2
    rw [r2.1] at h1; rw [r3.1] at h2
    obtain ⟨k, hk⟩ : ∃ k, f' j = k + 1 := ⟨f' j - 1, by omega⟩
    have h0 : 0 < (mosaicTrace (p.finite j z.1) n).length := by omega
    have q := top_low r0 h0 (l := f j) (k := k) (by omega) h1 (hk ▸ h2) h3
    have q' := q.trans_le (low_le (x := p.finite j z.1) (n := n) i1 (show i ≤ k by omega) s)
    rw [← sideLen_eq h2, P1644.sideLen_eq r0 rf (by omega), P1644.sideLen_eq r0 rf (by omega)] at q'
    exact q'
  by_cases hr : ∃ᶠ j in atTop, Rec p z.1 a f f' (num s) j
  swap
  · exact fixed_false (by filter_upwards [low, not_frequently.1 hr] with j r1 r2 r3 using r2 (r1 r3))
  obtain ⟨I, h0, hI, k1, k2⟩ := rec_jump g hv hFi C C' ho (num s) hr
  rcases rec_settle g hv hFi C C'.lt h0 hI k2 (num s) with k3 | k3
  · refine fixed_false ?_
    filter_upwards [low, k1, k2, k3] with j r1 r2 r3 r4 r5
    obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := z.1) (a := a) f I (num s)
    obtain ⟨q1, q2, q3⟩ := hi j r3
    have := r1 r5 (i j) q1 (by omega)
    rw [r2] at this
    exact r4 (q3 ▸ this)
  · refine fixed_true ?_
    filter_upwards [k1, k2, k3, hc', hf, e, e'] with j r1 r2 r3 ⟨c, r0⟩ rf r4 r5
    have hl : I j + 1 ≤ (mosaicTrace (p.finite j z.1) n).length := r1 ▸ r5.2
    obtain ⟨z1, h1⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 r4.2)
    obtain ⟨y1, h2⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 (show I j ≤ _ by omega))
    obtain ⟨w1, h3⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 hl)
    refine ⟨z1, w1, by rw [r4.1]; exact h1, by rw [r5.1, r1]; exact h3, ?_⟩
    refine low_top r0 (by omega) r2 h1 h2 h3 ?_ ?_
    · rw [low_mn r0 rf (by omega) s, ← sideLen_eq h3, P1644.sideLen_eq r0 rf hl]; exact r3.1
    · rw [← sideLen_eq h3, ← sideLen_eq h2, P1644.sideLen_eq r0 rf hl, P1644.sideLen_eq r0 rf (by omega)]; exact r3.2

end CriticalFK.P1647
#print axioms CriticalFK.P1647.TopsFixed_of
