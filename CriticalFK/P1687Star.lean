import CriticalFK.P1687Strict
import CriticalFK.P1689Grow

/-! P1687: **the length after a designated bridge is at no bounded distance from an early reading**, and the target of a bridge child is at no bounded
distance from a reading of its parent. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P965 P1153 P1374 P1513 P1645 P1647 P1644
open P1680 (Parent Parts lowsAt Cancels start_low)
open P1681 (Word Piece evalW numSum Legit Clock Atom)
open P143 (Val)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- All that is used of one sample and one choice of marks. -/
structure Spot (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  env : Env p ω h m
  s0 : P1680.Site p ω h m
  s1 : P1681.Site p ω h m
  s3 : Set3 p ω m

/-- The time is not later than the step in front of the jump number `i`. -/
def Early (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (t : MosaicTime) : Prop :=
  ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n (.beforeJump i) j

theorem early_start (i : ℕ) : Early p ω h m n i .start := .of_forall fun _ => Nat.zero_le _

/-- Side minima between two cuts in the right order are least lengths over a window. -/
theorem window_of (S : Spot p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n u j) (s : F14.Side) :
    ∃ f f' x y, Win p ω a v f f' x y ∧ (∀ᶠ j in atTop, stp p ω h m n t j = f j ∧ stp p ω h m n u j = f' j) ∧
      ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j := by
  have g := S.s3.ready.base
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
    filter_upwards [hf, call_ev g hv] with j h1 ⟨c, hc⟩ using ⟨c, h1.trans hc⟩
  have hV := S.env.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all S.s3 hv hf hc hV ht
  obtain ⟨f', y, C', e'⟩ := cut_all S.s3 hv hf hc hV hu
  refine ⟨f, f', x, y, ⟨C, C', ?_⟩, ?_, ?_⟩
  · filter_upwards [hle, e, e'] with j q1 q2 q3
    rw [← q2.1, ← q3.1]; exact q1
  · filter_upwards [e, e'] with j q2 q3 using ⟨q2.1, q3.1⟩
  · filter_upwards [hc, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
    simp only [lowAt, r1.1, r2.1]
    rw [low_mn r0 r r2.2 s]

/-- The limit is positive. -/
theorem lim_pos (S : Spot p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n u j) (s : F14.Side) :
    0 < lim h m v s t u := by
  obtain ⟨f, f', x, y, W, -, ev⟩ := window_of S hv hf ht hu hle s
  obtain ⟨μ, hμ, h2⟩ := mn_limit S.s3.ready.base hv (S.s3.fine a v hv) W (num s)
  have h3 := ((S.s0.lows n a v hv hf).2 s t u ht hu).congr' (f₂ := fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j)
    (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
  rw [show lim h m v s t u = μ from (tendsto_nhds_unique h2 h3).symm]; exact hμ

/-- **A side minimum over an earlier window has another limit** than the length after a designated bridge on this side. -/
theorem lim_ne (S : Spot p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {i : ℕ} {r : MosaicRequest}
    (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s < sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s)
    {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (eu : Early p ω h m n i u) :
    lim h m v s t u ≠ lim h m v s (.afterJump i) (.afterJump i) := by
  intro heq
  have g := S.s3.ready.base
  have F := S.s3.fine a v hv
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
    filter_upwards [hf, call_ev g hv] with j h1 ⟨c, hc⟩ using ⟨c, h1.trans hc⟩
  have hV := S.env.adm.mono fun j hj => hj.2.1
  have X0 := lim_pos S hv hf ca ca (.of_forall fun _ => le_rfl) s
  -- the jump
  have hsome : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome :=
    (S.env.set.legal.at hi).mono fun j hj' => by
      obtain ⟨k, hk, -⟩ := P1644.jump_ok hi ha hj hj'
      rw [hk]; rfl
  obtain ⟨I, τ, r0, r1, r2, r3⟩ := P1374.designated_limit g hv hf (P1311.Legal.positive (p := p) (ω := ω) (m := m) hV) hsome
  have eb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = I j := r3.mono fun j hj => by simp [stp, requestStep, hj]
  have ea : ∀ᶠ j in atTop, stp p ω h m n (.afterJump i) j = I j + 1 := r3.mono fun j hj => by simp [stp, requestStep, hj]
  have tn := (at_next r1 r2).tendsto g hv
  obtain ⟨f₂, f₂', x₂, y₂, W₂, es₂, ev₂⟩ := window_of S hv hf ca ca (.of_forall fun _ => le_rfl) s
  have hy : x₂ = τ := by
    refine NNReal.coe_injective (tendsto_nhds_unique (W₂.first.fin.tendsto g hv) (tn.congr' ?_))
    filter_upwards [es₂, ea] with j q1 q2; rw [← q1.1, q2]
  have hτ : (τ : ℝ≥0∞) < life v := hy ▸ W₂.first.lt
  obtain ⟨s', hne, hs'⟩ := other (num s)
  -- the side `s` jumps
  have lenq : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (I j) s = len p ω a j (I j) (num s) ∧
      sideLen (p.finite j ω) n (I j + 1) s = len p ω a j (I j + 1) (num s) := by
    obtain ⟨f₃, x₃, C₃, e₃⟩ := cut_all S.s3 hv hf hc hV ca
    filter_upwards [hc, hf, e₃, ea] with j ⟨c, q1⟩ q2 q3 q4
    have q5 : I j + 1 ≤ (mosaicTrace (p.finite j ω) n).length := by
      have := q3.2; rw [← q3.1] at this; rw [← q4]; exact this
    exact ⟨P1644.sideLen_eq q1 q2 (by omega) s, P1644.sideLen_eq q1 q2 q5 s⟩
  have hJ : J (sw v (num s)) τ := by
    obtain ⟨k, hk⟩ := jump_some r1
    rcases hs' k with rfl | rfl
    · exact hk
    · obtain ⟨j, q1, q2, q3, q4, q5⟩ := ((still g hv hτ r1 r2 hne hk).and (lenq.and (hs.and (eb.and ea)))).exists
      rw [q4, q5, q2.1, q2.2, q1] at q3
      exact absurd q3 (lt_irrefl _)
  -- the value after the jump
  have hX : lim h m v s (.afterJump i) (.afterJump i) = sw v (num s) τ := by
    refine tendsto_nhds_unique ((S.s0.lows n a v hv hf).2 s _ _ ca ca)
      ((lim_after g hv hτ r1 r2 le_rfl tn (.of_forall fun j => Nat.lt_succ_self _) (num s)).congr' ?_)
    filter_upwards [lenq, ea] with j q1 q2
    have q2 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.afterJump i) = I j + 1 := q2
    simp only [lowAt, q2]
    rw [low_self, q1.2, Int.cast_natCast]
  have v₂ : Val (sw v (num s)) τ (lim h m v s t u) := .inl (hX.symm.trans heq.symm)
  -- the window
  by_cases hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n u j
  swap
  · have q1 : ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = 0 := by
      rcases window_or S.s3 hv hf S.env.adm ht hu s with k | ⟨f, f', x, y, W, k⟩
      · exact k
      · refine absurd ?_ hle
        obtain ⟨f₁, x₁, C₁, e₁⟩ := cut_all S.s3 hv hf hc hV ht
        obtain ⟨f₁', y₁, C₁', e₁'⟩ := cut_all S.s3 hv hf hc hV hu
        by_contra hn
        have k1 : ∀ᶠ j in atTop, f₁' j < f₁ j := by
          refine P1513.order_persist g hv C₁'.fin C₁.fin ((not_eventually.1 hn).and_eventually (e₁.and e₁') |>.mono fun j ⟨q1, q2, q3⟩ => ?_)
          rw [← q2.1, ← q3.1]; exact not_le.1 q1
        obtain ⟨μ, hμ, k2⟩ := mn_limit g hv F W (num s)
        have k3 : ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = 0 := by
          filter_upwards [k1, e₁, e₁'] with j q1 q2 q3
          refine Int.natCast_eq_zero.2 (Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_)))
          rintro k ⟨i, h3, h4, -⟩
          rw [q2.1] at h3; rw [q3.1] at h4
          omega
        exact hμ.ne' (tendsto_nhds_unique k2 (tendsto_const_nhds.congr' (by
          filter_upwards [k, k3] with j q1 q2
          have : mn p ω a f f' (num s) j = 0 := by exact_mod_cast q1.symm.trans q2
          simp [this])))
    have q2 : lim h m v s t u = 0 := tendsto_nhds_unique ((S.s0.lows n a v hv hf).2 s t u ht hu)
      (tendsto_const_nhds.congr' (q1.mono fun j hj => by simp [hj]))
    exact X0.ne' (heq ▸ q2)
  obtain ⟨f, f', x, y, W, es, ev⟩ := window_of S hv hf ht hu hle s
  have hm : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (lim h m v s t u)) :=
    ((S.s0.lows n a v hv hf).2 s t u ht hu).congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
  obtain ⟨i₁, hi₁⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' (num s)
  have a₁ := W.le.mono hi₁
  have hU := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨θ, h', p1, p2, p3, p4, p5, -⟩ := P1644.seen g hv F W (num s) hU (hU (a₁.mono fun j h => h.1)) (hU (a₁.mono fun j h => h.2.1))
  obtain rfl : h' = lim h m v s t u := tendsto_nhds_unique (p5.congr' (hU (a₁.mono fun j h => by simp only [h.2.2]))) (hm.mono_left hU)
  have v₁ := p4.val g hv p3
  have before : ∀ᶠ j in atTop, i₁ j ≤ I j := by
    filter_upwards [a₁, es, eu, eb] with j q1 q2 q3 q4
    rw [q4, q2.2] at q3; exact q1.2.1.trans q3
  have hle : θ ≤ τ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto p4.time ((at_tendsto g hv r2).mono_left hU) (by
    filter_upwards [hU before, hU ((T_atTop g.scale).eventually_gt_atTop 0)] with j q1 q2
      using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le))
  rcases hle.lt_or_eq with hlt | rfl
  · rcases special g hv F W hs' hm p1 p2 p3 v₁ with w | w
    · exact F θ τ _ hτ ⟨num s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨hlt, w, v₂⟩))))⟩
    · exact w τ hτ hlt.ne' v₂
  · rcases p4.jump r1 I r2 with q | q
    · exact hJ (q.2.symm.trans (heq.trans hX))
    · obtain ⟨j, q1, q2⟩ := (q.1.and (hU before)).exists
      omega

theorem dec_low {s : F14.Side} {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) :
    Dec p ω h m n (lowAt (fun j => p.finite j ω) p.scale h m n t u s) [(1, .low n t u s)] [] [(1, s, t, u)] 0 fun _ => 0 :=
  ⟨by simp [Clock, ht, hu], (Seen.low (s := s) ht hu).congr (.of_forall fun j => by simp [evalW, Atom.num, lowAt]), by simp,
    .of_forall fun j => by simp [evalW, Atom.num, numSum, lowAt], by simp [ht, hu],
    .of_forall fun j => by simp [lowsAt, evalW, Atom.num, lowAt], .inl ⟨0, .of_forall fun _ => rfl⟩⟩

theorem sum_list {c : List (ℤ × F14.Side × MosaicTime × MosaicTime)} {t : F14.Side → ℝ} {d : ℤ}
    (H : Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => lim h m v (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2) t d)
    (s : F14.Side) {x : ℝ} (hx : x ≠ 0) :
    (c.map fun q => if q.2.1 = s ∧ lim h m v q.2.1 q.2.2.1 q.2.2.2 = x then q.1 else 0).sum = if x = t s then d else 0 := by
  rw [← H s x hx, Finset.sum_filter, ← Fin.sum_univ_fun_getElem]; rfl

/-- **The length after a designated bridge is at no bounded distance from an early reading.** -/
theorem star (S : Spot p ω h m) (hn : Here p ω n) {i : ℕ} {r : MosaicRequest}
    (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s < sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s)
    {y : ℕ → ℤ} (hy : Old p ω h m n (Early p ω h m n i) y) :
    ¬ Fixed fun j => (sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s : ℤ) - y j := by
  intro hfix
  obtain ⟨a, v, hv, hf⟩ := follow S.s3.ready.base n hn
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  obtain ⟨w, l, c, f, r', D, hc⟩ := hy.split S.s3.ready S.env.adm
  have D' := ((dec_low (p := p) (ω := ω) (m := m) (s := s) ca ca).sub S.s3.ready S.env.adm D).congr
    (y' := fun j => (sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s : ℤ) - y j) (.of_forall fun j => by simp only [lowAt]; rw [low_self])
  obtain ⟨-, d, H⟩ := strict S.s0 S.s1 D' hfix hv hf
  have H := sum_list H s (x := lim h m v s (.afterJump i) (.afterJump i)) (lim_pos S hv hf ca ca (.of_forall fun _ => le_rfl) s).ne'
  have h0 : lim h m v s (.afterJump i) (.afterJump i) ≠ sideVal (path v) s 0 := by
    rw [← start_low (h := h) (m := m)]
    exact (lim_ne S hv hf hi ha hj hs .start .start (early_start i)).symm
  rw [ite_eq_right h0] at H
  have H2 : ((c.map fun q => (-q.1, q.2)).map fun q => if q.2.1 = s ∧ lim h m v q.2.1 q.2.2.1 q.2.2.2 =
      lim h m v s (.afterJump i) (.afterJump i) then q.1 else 0).sum = 0 := by
    refine List.sum_eq_zero fun a ha' => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha'
    refine ite_eq_right ?_
    rintro ⟨q1, q2⟩
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨k1, k2⟩ := D.parts.cuts q' hq'
    dsimp only at q1 q2
    rw [q1] at q2
    exact lim_ne S hv hf hi ha hj hs k1 k2 (hc q' hq').2 q2
  rw [List.map_append, List.sum_append, H2] at H
  simp at H

theorem seen_up {y : ℕ → ℤ} (H : Seen false (fun j => p.finite j ω) p.scale h m n y) : KK p ω h m n y := by
  have key : ∀ {b : Bool} {n : S12.Address} {y : ℕ → ℤ}, Seen b (fun j => p.finite j ω) p.scale h m n y → b = false → KK p ω h m n y := by
    intro b n y H hb
    induction H with
    | const n c => exact .const n c
    | low h1 h2 => exact .low h1 h2
    | source n => exact .source n
    | sub _ _ a b => exact .sub a b
    | congr _ he a => exact .congr a he
    | up hr ha hj _ hb a => exact .up hr ha hj a hb
    | slice h0 => rw [hb] at h0; cases h0
    | blue h0 => rw [hb] at h0; cases h0
    | red h0 => rw [hb] at h0; cases h0
    | inner h0 => rw [hb] at h0; cases h0
  exact key H rfl

theorem P1647_trace (S : Spot p ω h m) (hn : Here p ω n) : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n).length := by
  have g := S.s3.ready
  obtain ⟨a, v, -, hf⟩ := follow g.base n hn
  obtain ⟨v, hv, hg⟩ := P964.present g.conv.good a
  filter_upwards [hf, (P872.present_ae (g.conv.node a)).2 v hv hg.life_pos] with j q1 ⟨c, hc, h1⟩
  rw [P1374.trace_same q1, requestTrace, show finiteCaller (p.finite j ω) a = some c from hc]
  exact h1

/-- The length of a bridge child is a reading of its parent. -/
theorem rim_up {n₁ : S12.Address} {e : MosaicTime → Prop} (g : Ready p ω m) (H : Parent p ω h m n₁ n) : Old p ω h m n e fun j => rimLen (p.finite j ω) n :=
  .up H (seen_up (H.rim g))

/-- The place of the target in terms of the source and the left side. -/
theorem target_eq (S : Spot p ω h m) (hn : Here p ω n) : ∃ κ : ℤ, (κ = 0 ∨ κ = 1) ∧ ∀ᶠ j in atTop,
    targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 - κ * rimLen (p.finite j ω) n := by
  have g := S.s3.ready
  have C := cls S.env.set n
  have kT := seen_target S.env.set hn
  have kL : KK p ω h m n fun j => (sideLen (p.finite j ω) n 0 .left : ℤ) := Seen.side n .left
  have kz : KK p ω h m n fun j => targetAt (p.finite j ω) n - (sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1) :=
    C.sub kT (C.addc (C.add (.source n) kL) 1)
  have key : ∃ κ : ℤ, (κ = 0 ∨ κ = 1) ∧ ∀ᶠ j in atTop, targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 - κ * rimLen (p.finite j ω) n := by
    have q1 := rim_ev g hn
    have two : ∀ᶠ j in atTop, targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 ∨
        targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 - rimLen (p.finite j ω) n := by
      filter_upwards [hn, P1647_trace S hn] with j ⟨c, hc⟩ h0
      obtain ⟨z, R, -⟩ := rim_of hc h0
      exact R.tgt
    rcases C.le (C.const 0) kz with k | k
    · refine ⟨0, .inl rfl, ?_⟩
      filter_upwards [two, k, q1] with j q2 q3 q4
      have := q4.1
      rcases q2 with q2 | q2 <;> omega
    · refine ⟨1, .inr rfl, ?_⟩
      filter_upwards [two, k] with j q2 q3
      rcases q2 with q2 | q2 <;> omega
  exact key

/-- **The target of a bridge child is at no bounded distance from a reading of its parent.** -/
theorem targ (S : Spot p ω h m) {n₁ : S12.Address} (H : Parent p ω h m n₁ n) {y : ℕ → ℤ} (hy : Old p ω h m n (fun _ => False) y) :
    ¬ Fixed fun j => targetAt (p.finite j ω) n - y j := by
  intro hfix
  have g := S.s3.ready
  have hn := H.here.2
  obtain ⟨a, v, hv, hf⟩ := follow g.base n hn
  obtain ⟨κ, -, hκ⟩ := target_eq S hn
  let z : ℕ → ℤ := fun j => y j - (sourceAt (p.finite j ω) n + 1 - κ * rimLen (p.finite j ω) n)
  have hz : Old p ω h m n (fun _ => False) z := by
    have C' := clsOld S.env.set n fun _ => False
    have q1 : ∀ k : ℕ, Old p ω h m n (fun _ => False) fun j => (k : ℤ) * rimLen (p.finite j ω) n := fun k => by
      induction k with
      | zero => exact C'.congr (C'.const 0) (.of_forall fun j => by simp)
      | succ k ih => exact C'.congr (C'.add ih (rim_up g H)) (.of_forall fun j => by push_cast; ring)
    have q2 : Old p ω h m n (fun _ => False) fun j => κ * rimLen (p.finite j ω) n := by
      obtain ⟨k, rfl | rfl⟩ := κ.eq_nat_or_neg
      · exact q1 k
      · exact C'.congr (C'.neg (q1 k)) (.of_forall fun j => by ring)
    exact C'.sub hy (C'.sub (C'.addc .source 1) q2)
  have hfix' : Fixed fun j => (sideLen (p.finite j ω) n 0 .left : ℤ) - z j := by
    obtain ⟨d, hd⟩ := hfix
    refine ⟨d, ?_⟩
    filter_upwards [hd, hκ] with j q1 q2
    rw [← q1, q2]; simp only [z]; ring
  obtain ⟨w, l, c, f, r', D, hc⟩ := hz.split g S.env.adm
  obtain rfl : c = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => (hc q hq).1
  have D' := ((dec_low (p := p) (ω := ω) (m := m) (n := n) (h := h) (s := .left) .start .start).sub g S.env.adm D).congr
    (y' := fun j => (sideLen (p.finite j ω) n 0 .left : ℤ) - z j) (.of_forall fun j => by simp only [P1680.start_side])
  obtain ⟨-, d, H⟩ := strict S.s0 S.s1 D' hfix' hv hf
  have pos := fun s => lim_pos S hv hf (t := .start) (u := .start) .start .start (.of_forall fun _ => le_rfl) s
  have e0 := fun s => start_low (h := h) (m := m) (path v) s
  have H1 := sum_list H .left (pos .left).ne'
  have H2 := sum_list H .right (pos .right).ne'
  rw [ite_eq_left (e0 _)] at H1 H2
  simp at H1 H2
  omega

end CriticalFK.P1687
