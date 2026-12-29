import CriticalFK.P1674Limit
import CriticalFK.P1645Equal
import CriticalFK.P1647Fixed

/-! P1821: three statements of the plans P1645 and P1647 at one sample and one choice of the marks (the proofs of
`P1674.Gap1_of`, `P1645.equal_of`, `P1647.TopsFixed_of`, which use only `P1644.Set3`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01 S08 P965 P1153 P1374 P1644 P1645

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

section
open P1674
theorem lows_at (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) :
    (∀ t, IsCut h n t → GoodSpec (path v) (specOf (mosaicRequests h) m t)) ∧
    ∀ s t u, IsCut h n t → IsCut h n u →
      Tendsto (fun j => (lowAt (fun j => p.finite j ω) p.scale h m n t u s j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u)) := by
  have g := S.ready.base
  refine ⟨fun t ht => (fit_all S hv hf hadm ht).choose_spec.2.1, fun s t u ht hu => ?_⟩
  obtain ⟨f, C, -, e⟩ := fit_all S hv hf hadm ht
  obtain ⟨f', C', -, e'⟩ := fit_all S hv hf hadm hu
  have ev : ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j := by
    filter_upwards [call_ev g hv, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
    simp only [lowAt, r1.1, r2.1]
    rw [low_mn (r.trans r0) r r2.2 s]
  have goal : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u)) := by
    by_cases hlt : ∃ᶠ j in atTop, f' j < f j
    · have h1 := P1513.order_persist g hv C'.cut.fin C.cut.fin hlt
      rw [limLow, wrong_order g hv C C' h1 s]
      refine tendsto_const_nhds.congr' (h1.mono fun j hj => ?_)
      have : mn p ω a f f' (num s) j = 0 := by
        refine Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_))
        rintro k ⟨i, h3, h4, -⟩
        omega
      simp [this]
    · exact win_limit g hv (S.fine a v hv) C C' ((not_frequently.1 hlt).mono fun j hj => not_lt.1 hj) s
  exact goal.congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
end

theorem same_at (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    (s : F14.Side) (t u : MosaicTime) (ht : IsCut h n t) (hu : IsCut h n u) :
    (limLow h m (path v) s t u = 0 → Fixed (lowAt (fun j => p.finite j ω) p.scale h m n t u s)) ∧
    ∀ t' u', IsCut h n t' → IsCut h n u' → limLow h m (path v) s t u = limLow h m (path v) s t' u' →
      Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t u s j - lowAt (fun j => p.finite j ω) p.scale h m n t' u' s j := by
  have g := S.ready.base
  have hlim := (lows_at S hadm hv hf).2 s
  have F := S.fine a v hv
  -- a window has a positive limit
  have pos : ∀ {t u f f' x y}, IsCut h n t → IsCut h n u → Win p ω a v f f' x y →
      (∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j) →
      0 < limLow h m (path v) s t u ∧ Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u)) := by
    intro t u f f' x y ht hu W ev
    have h1 : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u)) :=
      (hlim t u ht hu).congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
    obtain ⟨l0, hm', h2⟩ := mn_limit g hv F W (num s)
    exact ⟨tendsto_nhds_unique h2 h1 ▸ hm', h1⟩
  have zero : ∀ {t u}, IsCut h n t → IsCut h n u → (∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = 0) →
      limLow h m (path v) s t u = 0 := fun ht hu ev =>
    tendsto_nhds_unique (hlim _ _ ht hu) (tendsto_const_nhds.congr' (ev.mono fun j hj => by simp [hj]))
  refine ⟨fun h0 => ?_, fun t' u' ht' hu' he => ?_⟩
  · rcases window_or S hv hf hadm ht hu s with ev | ⟨f, f', x, y, W, ev⟩
    · exact ⟨0, ev⟩
    · exact absurd h0 (pos ht hu W ev).1.ne'
  · rcases window_or S hv hf hadm ht hu s with ev | ⟨f, f', x, y, W, ev⟩ <;>
      rcases window_or S hv hf hadm ht' hu' s with ev' | ⟨f₂, f₂', x₂, y₂, W₂, ev'⟩
    · exact ⟨0, by filter_upwards [ev, ev'] with j q1 q2; simp only [q1, q2, sub_self]⟩
    · exact absurd (he ▸ zero ht hu ev) (pos ht' hu' W₂ ev').1.ne'
    · exact absurd (he ▸ zero ht' hu' ev') (pos ht hu W ev).1.ne'
    · have l1 := (pos ht hu W ev).2
      have l2 := (pos ht' hu' W₂ ev').2
      rw [← he] at l2
      refine ⟨0, ?_⟩
      filter_upwards [ev, ev', not_frequently.1 (no_less g hv F W W₂ (num s) l1 l2), not_frequently.1 (no_less g hv F W₂ W (num s) l2 l1)]
        with j q1 q2 q3 q4
      simp only [q1, q2]
      omega

section
open P1647
theorem tops_at (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) (n : S12.Address) (t u : MosaicTime) (s : F14.Side)
    (ht : IsCut h n t) (hu : IsCut h n u) : Fixed fun j => OldTop (p.finite j ω) (p.scale j) h m n t u s := by
  have g := S.ready.base
  by_cases hc : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c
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
    · have h0 : 0 < (mosaicTrace (p.finite j ω) n).length := by omega
      exact active_gone r0 q h2 h1 ((mem_boundary (valid_state r0 h0 h1)).2 (.inr (.inr ⟨_, _, h3⟩)))
    · rw [q] at h2
      cases h1.symm.trans h2
      exact absurd h3 (by simp)
  have ho := P1513.order_persist g hv C.fin C'.fin ho
  have hFi := S.fine a v hv
  -- the comparison in terms of lengths
  have low : ∀ᶠ j in atTop, OldTop (p.finite j ω) (p.scale j) h m n t u s → Rec p ω a f f' (num s) j := by
    filter_upwards [ho, hc', hf, e, e'] with j r1 ⟨c, r0⟩ rf r2 r3
    rintro ⟨z1, w1, h1, h2, h3⟩ i i1 i2
    rw [r2.1] at h1; rw [r3.1] at h2
    obtain ⟨k, hk⟩ : ∃ k, f' j = k + 1 := ⟨f' j - 1, by omega⟩
    have h0 : 0 < (mosaicTrace (p.finite j ω) n).length := by omega
    have q := top_low r0 h0 (l := f j) (k := k) (by omega) h1 (hk ▸ h2) h3
    have q' := q.trans_le (low_le (x := p.finite j ω) (n := n) i1 (show i ≤ k by omega) s)
    rw [← sideLen_eq h2, P1644.sideLen_eq r0 rf (by omega), P1644.sideLen_eq r0 rf (by omega)] at q'
    exact q'
  by_cases hr : ∃ᶠ j in atTop, Rec p ω a f f' (num s) j
  swap
  · exact fixed_false (by filter_upwards [low, not_frequently.1 hr] with j r1 r2 r3 using r2 (r1 r3))
  obtain ⟨I, h0, hI, k1, k2⟩ := rec_jump g hv hFi C C' ho (num s) hr
  rcases rec_settle g hv hFi C C'.lt h0 hI k2 (num s) with k3 | k3
  · refine fixed_false ?_
    filter_upwards [low, k1, k2, k3] with j r1 r2 r3 r4 r5
    obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) f I (num s)
    obtain ⟨q1, q2, q3⟩ := hi j r3
    have := r1 r5 (i j) q1 (by omega)
    rw [r2] at this
    exact r4 (q3 ▸ this)
  · refine fixed_true ?_
    filter_upwards [k1, k2, k3, hc', hf, e, e'] with j r1 r2 r3 ⟨c, r0⟩ rf r4 r5
    have hl : I j + 1 ≤ (mosaicTrace (p.finite j ω) n).length := r1 ▸ r5.2
    obtain ⟨z1, h1⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 r4.2)
    obtain ⟨y1, h2⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 (show I j ≤ _ by omega))
    obtain ⟨w1, h3⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome r0 hl)
    refine ⟨z1, w1, by rw [r4.1]; exact h1, by rw [r5.1, r1]; exact h3, ?_⟩
    refine low_top r0 (by omega) r2 h1 h2 h3 ?_ ?_
    · rw [low_mn r0 rf (by omega) s, ← sideLen_eq h3, P1644.sideLen_eq r0 rf hl]; exact r3.1
    · rw [← sideLen_eq h3, ← sideLen_eq h2, P1644.sideLen_eq r0 rf hl, P1644.sideLen_eq r0 rf (by omega)]; exact r3.2
end

end CriticalFK.P1821
