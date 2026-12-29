import CriticalFK.P2115Jump

/-! P2115: whether the active slot at a later cut is an old slot is the SAME in both sequences. In one sequence (`late_top`, from the proof of `P1649.Late.tops`): if it is old then the later cut is the step just
behind a designated jump. There the jump must be a bridge on this side, and the least length before it decides (`P1649.top_through`), which is an order of two marked heights. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1153 P1374 P1644 P1649
open P1645 (Here)

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {t u : MosaicTime}

/-- The time of a cut is legal. -/
theorem valid_time (L : Late p ω m h) (ht : IsCut h n t) : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
  have jump : ∀ {i r}, (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → ∀ t', (t' = .beforeJump i ∨ t' = .afterJump i) →
      ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t' := fun {i r} hr ha hj t' ht' => by
    filter_upwards [L.legal.at hr] with j hv
    obtain ⟨k, hk, -⟩ := jump_ok hr ha hj hv
    refine ⟨by rcases ht' with rfl | rfl <;> trivial, by rcases ht' with rfl | rfl <;> simp, fun i' hi' => ?_⟩
    obtain rfl : i = i' := by rcases ht' with rfl | rfl <;> simpa using hi'
    rw [hk]; rfl
  cases ht with
  | start => exact .of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (L.legal.at hi).mono fun j hj => hj.2.2.2.1
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (L.legal.at hi).mono fun j hj => hj.2.2.2.2.1
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (L.legal.at hi).mono fun j hj => hj.2.2.2.1
  | before hr ha hj => exact jump hr ha hj _ (.inl rfl)
  | after hr ha hj => exact jump hr ha hj _ (.inr rfl)

/-- A cut behind a jump is behind a jump of the same caller. -/
theorem after_own {i : ℕ} (L : Late p ω m h) (ht : IsCut h n (.afterJump i)) : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true := by
  obtain ⟨j, hj⟩ := (valid_time L ht).exists
  have h1 := hj.2.2 i (.inr rfl)
  unfold designatedStep at h1
  cases hr : (mosaicRequests h)[i]? with
  | none => rw [hr] at h1; simp at h1
  | some r =>
    rw [hr] at h1
    refine ⟨r, rfl, ?_⟩
    cases r <;> dsimp only at h1 <;> first
      | simp at h1
      | (split_ifs at h1 with h2
         · exact ⟨h2, rfl⟩
         · simp at h1)

/-- **An old active slot is found only behind a designated jump.** -/
theorem late_top (L : Late p ω m h) (hn : Here p ω n) (ht : IsCut h n t) (hu : IsCut h n u)
    (hlt : ∀ᶠ j in atTop, stp (fun j => p.finite j ω) p.scale h m n t j < stp (fun j => p.finite j ω) p.scale h m n u j) (s : F14.Side) (hno : ∀ i, u ≠ .afterJump i) :
    ∀ᶠ j in atTop, ¬ Top (p.finite j ω) n (stp (fun j => p.finite j ω) p.scale h m n t j) (stp (fun j => p.finite j ω) p.scale h m n u j) s := by
  have g := L.set.ready.base
  have hP := g.scale
  obtain ⟨a, v, hv, hf, hF, hc⟩ := L.node hn
  obtain ⟨f, a1, C, h1⟩ := hc t ht
  obtain ⟨f', a2, C', h2⟩ := hc u hu
  have hff : ∀ᶠ j in atTop, f j < f' j := by filter_upwards [h1, h2, hlt] with j a b c; rwa [a.1, b.1] at c
  suffices key : ∀ᶠ j in atTop, ¬ Top (p.finite j ω) n (f j) (f' j) s by
    filter_upwards [h1, h2, key] with j a b c; rwa [a.1, b.1]
  have hlen : ∀ {i : ℕ → ℕ}, (∀ᶠ j in atTop, i j ≤ (mosaicTrace (p.finite j ω) n).length) → ∀ᶠ j in atTop,
      sideLen (p.finite j ω) n (i j) s = len p ω a j (i j) (num s) := fun hi => by
    filter_upwards [hi, hn, hf] with j b1 ⟨c, b2⟩ b3 using P1644.sideLen_eq b2 b3 b1 s
  have h2' : ∀ᶠ j in atTop, f' j ≤ (mosaicTrace (p.finite j ω) n).length := h2.mono fun j h => h.2
  have hle : a1 ≤ a2 := by
    by_contra hn
    obtain ⟨j, h3, h4⟩ := (hff.and (lt_end g hv C'.fin C.fin (not_le.1 hn))).exists
    omega
  have W : Win p ω a v f f' a1 a2 := ⟨C, C', hff.mono fun _ h => h.le⟩
  obtain ⟨s', hne, hs⟩ := num_other s
  have tm : Tendsto (fun j => (f' j : ℝ) / T p j) atTop (𝓝 a2) := C'.fin.tendsto g hv
  have recd : ∀ {r : ℝ}, Tendsto (fun j => (len p ω a j (f' j) (num s) : ℝ) / p.scale j) atTop (𝓝 r) →
      (∃ᶠ j in atTop, Top (p.finite j ω) n (f j) (f' j) s) → a1 < a2 → P143.BackAt (sw v (num s)) a2 r := by
    intro r hr hq h12
    obtain ⟨r', h0, hr'⟩ := mn_limit g hv hF W (num s)
    have e : r' = r := by
      by_contra hne
      have h3 := (hr'.sub hr).eventually_ne (sub_ne_zero.2 hne)
      obtain ⟨j, h4, h5, h6, h7, ⟨c, h8⟩, h9, h10, h11⟩ := (hq.and_eventually (h3.and ((hlen h2').and (h2'.and (hn.and (hf.and (hff.and (L.alive hn)))))))).exists
      apply h5
      have h12 := low_mn (f := f) (f' := f') h8 h9 h7 s
      rw [h4.low h11 h10, h6] at h12
      rw [h12, sub_self]
    subst e
    exact ⟨a1, h12, fun w hw => above g hv hF W (num s) hr' hw.1 hw.2⟩
  by_cases h0 : G (path v) a2 = 0
  · have hlim := lim_flat g hv hF C'.lt h0 le_rfl tm (num s)
    have h12 : a1 < a2 := by
      refine lt_of_le_of_ne hle fun e => ?_
      subst e
      obtain ⟨j, hj⟩ := hff.exists
      exact absurd (C.same_flat C' h0 j) hj.ne
    by_contra hq
    exact C'.no_loc h0 ((bot_le).trans_lt h12) (num s) ⟨_, .inl rfl, .inl (recd hlim ((Filter.not_eventually.1 hq).mono fun _ h => not_not.1 h) h12)⟩
  · obtain ⟨I, hI⟩ := jump_at g hv C'.lt h0
    have tI : Tendsto (fun j => (I j : ℝ) / T p j) atTop (𝓝 a2) := at_tendsto g hv hI
    have lb := lim_before g hv C'.lt h0 hI le_rfl tI (.of_forall fun _ => le_rfl) (num s)
    rcases C'.at_jump g hv h0 hI with e | e
    · have h12 : a1 < a2 := by
        refine lt_of_le_of_ne hle fun e1 => ?_
        subst e1
        rcases C.at_jump g hv h0 hI with e2 | e2
        · obtain ⟨j, b1, b2, b3⟩ := (hff.and (e.and e2)).exists; omega
        · obtain ⟨j, b1, b2, b3⟩ := (hff.and (e.and e2)).exists; omega
      by_contra hq
      exact no_back hF hne hs C'.lt h0 (recd (lb.congr' (e.mono fun j hj => by dsimp only; rw [hj])) ((Filter.not_eventually.1 hq).mono fun _ h => not_not.1 h) h12)
    · -- just behind a jump of the limit: the cut would be behind a designated jump
      exfalso
      have hvt := valid_time L hu
      have hq' : P1374.Positive (mosaicRequests h) := L.legal.positive
      cases u with
      | start =>
        obtain ⟨j, b1⟩ := hlt.exists
        exact absurd b1 (Nat.not_lt_zero _)
      | stop => obtain ⟨j, hj⟩ := hvt.exists; exact hj.2.1 rfl
      | afterJump i => exact hno i rfl
      | beforeJump i =>
        obtain ⟨I', τ, -, r1, r2, r3⟩ := designated_limit g hv hf hq' (i := i) (hvt.mono fun j hj => hj.2.2 i (.inl rfl))
        have e' : ∀ᶠ j in atTop, f' j = I' j := by filter_upwards [h2, r3] with j q1 q2; rw [← q1.1]; simp [stp, requestStep, q2]
        have hτ : τ = a2 := by
          have := tendsto_nhds_unique (at_tendsto g hv r2) (tm.congr' (e'.mono fun j hj => by dsimp only; rw [hj]))
          exact NNReal.coe_injective this
        subst hτ
        obtain ⟨j, b1, b2, b3⟩ := (e.and (e'.and (hI.same g hv r2))).exists
        omega
      | mark lo hi k =>
        obtain ⟨j, hj⟩ := hvt.exists
        obtain ⟨b1, b2, b3, -⟩ := hj.1
        have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
        rw [Real.coe_toNNReal _ (b1.trans b3.le)] at h6
        have h7 : (a2 : ℝ) = mosaicTime m (.mark lo hi k) := tendsto_nhds_unique tm (h6.congr' (h2.mono fun j hj => by
          change _ = (f' j : ℝ) / T p j
          rw [← hj.1]; rfl))
        refine h0 ?_
        rw [show a2 = (mosaicTime m (.mark lo hi k)).toNNReal from by rw [← h7, Real.toNNReal_coe]]
        exact (L.set.ready.quiet lo hi k b2 a v hv).1

end one

namespace Duo
open P2069 (Tick)
variable {D : Duo} {n : Bool × ℕ → S12.Address} {t u : Bool × ℕ → ℕ}

/-- A cut of one side which is behind a jump, is it on both sides. -/
theorem cut_last (hn : D.Cal n) {τ : Tick} (h : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) {i : ℕ} (H : D.Jmp n i) {b : Bool} (e : ∀ᶠ j in (D.U : Filter ℕ), D.tick τ (b,j) = D.tick (.last i) (b,j)) :
    ∀ᶠ z in D.F, D.tick τ z = D.tick (.last i) z := by
  have hs : Settles D.F fun z => D.tick τ z = D.tick (.last i) z :=
    ((tick_le hn h H.ticks.2).and (tick_le hn H.ticks.2 h)).congr (.of_forall fun z => le_antisymm_iff)
  refine hs.resolve_right fun h1 => ?_
  have : NeBot (D.U : Filter ℕ) := D.U.neBot
  obtain ⟨j, a, b⟩ := (e.and (D.ev.1 h1 b)).exists
  exact b a

/-- **Old active slots agree.** -/
theorem tops (hn : D.Rd n) (ht : D.Cut n t) (hu : D.Cut n u) (hlt : ∀ᶠ z in D.F, t z < u z) (s : F14.Side) :
    Settles D.F fun z => Top (D.Z z).x (n z) (t z) (u z) s := by
  obtain ⟨τ, rfl, h1⟩ := id ht
  obtain ⟨τ', rfl, h2⟩ := id hu
  have hc := hn.1
  by_cases hJ : ∃ i, D.Jmp n i ∧ ∀ᶠ z in D.F, D.tick τ' z = D.tick (.last i) z
  swap
  · refine .inr (D.ev.2 fun b => ?_)
    have hc' := hc
    obtain ⟨i₀, k, r₀, hr₀, hk, rfl⟩ := hc'
    obtain ⟨t₁, a1, a2⟩ := tick_time b (side_tick h1 b)
    obtain ⟨u₁, a3, a4⟩ := tick_time b (side_tick h2 b)
    have L := (D.E b).late
    have hh := here hr₀ hk b
    have : NeBot (D.U : Filter ℕ) := D.U.neBot
    have o := (L.order hh a1 a3).resolve_right fun o => by
      obtain ⟨j, b1, b2, b3, b4⟩ := ((D.up o).and ((D.up a2).and ((D.up a4).and (D.ev.1 hlt b)))).exists
      refine b1 ?_
      dsimp only
      rw [← b2, ← b3]; exact b4
    have key := late_top L hh a1 a3 o s fun i hi => by
      subst hi
      obtain ⟨r, c1, c2, c3⟩ := after_own L a3
      have H : D.Jmp (D.name i₀ k) i := jmp_both hc (b := b) ⟨r, c1, c2, c3⟩
      refine hJ ⟨i, H, cut_last hc h2 H (b := b) ?_⟩
      filter_upwards [D.up a4, D.ev.1 (jump_ev hc H) b] with j d1 ⟨_, _, d2, _⟩
      exact d1.trans d2.symm
    filter_upwards [D.up key, D.up a2, D.up a4] with j b1 b2 b3
    change ¬ Top _ _ (((D.A b).stage j).tick τ) (((D.A b).stage j).tick τ') s
    rw [b2, b3]; exact b1
  obtain ⟨i, H, hi⟩ := hJ
  obtain ⟨c1, c2⟩ := H.cuts
  have J := jump_ev hc H
  have al := alive hc
  obtain ⟨r, hr, -, -⟩ := H (false,0)
  have hle : ∀ᶠ z in D.F, D.tick τ z ≤ D.tick (.first i) z := by
    filter_upwards [hlt, hi, J] with z a1 a2 ⟨a3, _⟩; omega
  have st : ∀ᶠ z in D.F, ∃ y, mosaicState (D.Z z).x (n z) (D.tick τ z) = some y := by
    filter_upwards [hle, al, J] with z a1 a2 ⟨_, _, _, c, y, e, _, _, _, _, _, a3, _⟩
    exact state_some a2 (a1.trans (List.getElem?_eq_some_iff.1 a3).1.le)
  -- the last step decides
  have thr : ∀ᶠ z in D.F, D.tick τ z < D.tick (.first i) z → (Top (D.Z z).x (n z) (D.tick τ z) (D.tick τ' z) s ↔ Top (D.Z z).x (n z) (D.tick (.first i) z) (D.tick (.last i) z) s ∧
      sideLen (D.Z z).x (n z) (D.tick (.last i) z) s < P965.low (D.Z z).x (n z) (D.tick τ z) (D.tick (.first i) z) s) := by
    filter_upwards [hi, J, al, st] with z a1 ⟨a2, _, _, c, y, e, _, _, _, _, a3, _⟩ a4 a5 h
    rw [a1, a2]; exact top_through a4 a5 ⟨y, a3⟩ h
  have no : (∀ᶠ z in D.F, ¬ Top (D.Z z).x (n z) (D.tick (.first i) z) (D.tick (.last i) z) s) → Settles D.F fun z => Top (D.Z z).x (n z) (D.tick τ z) (D.tick τ' z) s := fun h => by
    refine .inr ?_
    filter_upwards [h, thr, hle, hi] with z a1 a2 a3 a4 a5
    rcases a3.lt_or_eq with a6 | a6
    · exact a1 ((a2 a6).1 a5).1
    · rw [a4, a6] at a5; exact a1 a5
  rcases jump_kind hc H hr with ⟨-, σ, K⟩ | ⟨-, σ, K⟩
  · refine no ?_
    filter_upwards [K, J] with z a1 ⟨a2, _, _, c, y, e, a3, a4, a5, _, a6, a7, a8⟩ a9
    obtain ⟨runs, b1, b2⟩ := a1 y e a5
    obtain ⟨-, b3, b4, -⟩ := P1647.face_eats a3 a4 a6 a7 b1 (by omega)
    have := a9.lt
    rw [P1649.sideLen_eq a6, P1649.sideLen_eq a8] at this
    by_cases h0 : s = σ
    · subst h0; omega
    · rw [b4 s h0] at this; omega
  by_cases h0 : s = σ
  swap
  · refine no ?_
    filter_upwards [K, J] with z a1 ⟨a2, _, _, c, y, e, a3, a4, a5, _, a6, a7, a8⟩ a9
    obtain ⟨k, b1⟩ := a1 y e a5
    obtain ⟨-, -, b4, -⟩ := P1647.bridge_eats a3 a4 a6 a7 b1
    have := a9.lt
    rw [P1649.sideLen_eq a6, P1649.sideLen_eq a8, b4 s h0] at this; omega
  subst h0
  have yes : ∀ᶠ z in D.F, Top (D.Z z).x (n z) (D.tick (.first i) z) (D.tick (.last i) z) s := by
    filter_upwards [K, J] with z a1 ⟨a2, _, _, c, y, e, a3, a4, a5, a9, a6, a7, a8⟩
    obtain ⟨k, b1⟩ := a1 y e a5
    obtain ⟨-, b2, -, b4⟩ := bridge_frame a9 b1
    exact ⟨_, ⟨_, a8, rfl⟩, y, a6, by rw [P1649.sideLen_eq a8, b2]; exact b4⟩
  rcases tick_le hc H.ticks.1 h1 with o | o
  · refine .inl ?_
    filter_upwards [yes, o, hle, hi] with z a1 a2 a3 a4
    rw [a4, le_antisymm a3 a2]; exact a1
  have o' := o.mono fun _ h => not_le.1 h
  refine (hp_lt hn (hp_low hn c1 c2 (J.mono fun z h => by have := h.1; omega) s).1 (hp_low hn ht c1 hle s).2).congr ?_
  filter_upwards [thr, o', yes, al, J] with z a1 a2 a3 a4 a5
  rw [a1 a2, a3.low a4 (by have := a5.1; omega)]
  exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨a3, by exact_mod_cast h⟩⟩
end Duo
end CriticalFK.P2115
