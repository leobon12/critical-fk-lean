import CriticalFK.P1649Rim

/-! P1649: whether the active slot at a later cut is an old slot settles. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514 P1153 P1374 P1644
open P1645 (Here)

section finite
variable {x : PalmSample} {n : S12.Address} {l t u : ℕ} {s : F14.Side}

/-- The active slot at `u` is the entry of the side `s` at `t` at the height where that side ends at `u`. -/
def Top (x : PalmSample) (n : S12.Address) (t u : ℕ) (s : F14.Side) : Prop := ∃ v, IsA x n u v ∧ On x n t s (sideLen x n u s) v

theorem Top.lt (H : Top x n t u s) : sideLen x n u s < sideLen x n t s := H.choose_spec.2.len

theorem Top.low (H : Alive x n) (htu : t < u) (h : Top x n t u s) : P965.low x n t u s = sideLen x n u s := by
  obtain ⟨v, h1, h2⟩ := h; exact h1.low H htu h2

/-- If a side becomes much shorter by one step then the new active slot was on this side. -/
theorem top_of_drop (H : Alive x n) (hl : l < (mosaicTrace x n).length) (hd : sideLen x n (l + 1) s + 2 < sideLen x n l s) : Top x n l (l + 1) s := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨e, he⟩ : ∃ e, (mosaicTrace x n)[l]? = some e := ⟨_, List.getElem?_eq_getElem hl⟩
  obtain ⟨z, hz, hpe, -, -, hw⟩ := P872.step_data hc he
  rw [sideLen_eq hz, sideLen_eq hw] at hd
  cases hs : e.step with
  | bridge τ k =>
    obtain ⟨h1, h2, h3, h4⟩ := bridge_frame hpe hs
    by_cases hτ : s = τ
    · subst hτ
      exact ⟨_, ⟨_, hw, rfl⟩, z, hz, by rw [sideLen_eq hw, h2]; exact h4⟩
    · rw [h3 s hτ] at hd; omega
  | face τ runs =>
    exfalso
    have h := hpe.2.2.2.1
    rw [hs] at h
    simp only [lengthStep] at h
    split_ifs at h with h1
    have h := Option.some.inj h
    simp only [← P961.lengths_get, ← h] at h1 hd
    cases s <;> cases τ <;> simp only [SideLengths.set, SideLengths.get] at h1 hd <;> omega

/-- The last step decides: the slot is old at the state `l`, and below the least length before. -/
theorem top_through (H : Alive x n) (ht : ∃ z, mosaicState x n t = some z) (hz : ∃ z, mosaicState x n l = some z) (h : t < l) :
    Top x n t (l + 1) s ↔ Top x n l (l + 1) s ∧ sideLen x n (l + 1) s < P965.low x n t l s := by
  constructor
  · rintro ⟨v, h1, h2⟩
    have h3 := Bd.mid H h.le (Nat.le_succ l) (h2.bd H) (h1.bd H)
    have h4 : ¬ IsA x n l v := fun h4 => h4.gone H (Nat.lt_succ_self l) (h1.bd H)
    have h5 := ((h2.later H h hz).1.1 h3).resolve_right h4
    exact ⟨⟨v, h1, h2.new H h.le hz h5⟩, h5⟩
  · rintro ⟨⟨v, h1, h2⟩, h3⟩
    exact ⟨v, h1, (h2.old H h.le ht).2 h3⟩
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {t u : MosaicTime}

theorem num_other (s : F14.Side) : ∃ s' : Fin 2, num s ≠ s' ∧ ∀ i, i = num s ∨ i = s' := other (num s)

/-- **Old active slots settle.** -/
theorem Late.tops (L : Late p ω m h) (hn : Here p ω n) (ht : IsCut h n t) (hu : IsCut h n u)
    (hlt : ∀ᶠ j in atTop, stp (fun j => p.finite j ω) p.scale h m n t j < stp (fun j => p.finite j ω) p.scale h m n u j) (s : F14.Side) :
    Settles fun j => Top (p.finite j ω) n (stp (fun j => p.finite j ω) p.scale h m n t j) (stp (fun j => p.finite j ω) p.scale h m n u j) s := by
  have g := L.set.ready.base
  have hP := g.scale
  obtain ⟨a, v, hv, hf, hF, hc⟩ := L.node hn
  obtain ⟨f, a1, C, h1⟩ := hc t ht
  obtain ⟨f', a2, C', h2⟩ := hc u hu
  have hff : ∀ᶠ j in atTop, f j < f' j := by filter_upwards [h1, h2, hlt] with j a b c; rwa [a.1, b.1] at c
  suffices key : Settles fun j => Top (p.finite j ω) n (f j) (f' j) s from
    key.congr (by filter_upwards [h1, h2] with j a b; rw [a.1, b.1])
  have hlen : ∀ {i : ℕ → ℕ}, (∀ᶠ j in atTop, i j ≤ (mosaicTrace (p.finite j ω) n).length) → ∀ᶠ j in atTop,
      sideLen (p.finite j ω) n (i j) s = len p ω a j (i j) (num s) := fun hi => by
    filter_upwards [hi, hn, hf] with j b1 ⟨c, b2⟩ b3 using P1644.sideLen_eq b2 b3 b1 s
  have h2' : ∀ᶠ j in atTop, f' j ≤ (mosaicTrace (p.finite j ω) n).length := h2.mono fun j h => h.2
  have h1' : ∀ᶠ j in atTop, f j ≤ (mosaicTrace (p.finite j ω) n).length := h1.mono fun j h => h.2
  have hle : a1 ≤ a2 := by
    by_contra hn
    obtain ⟨j, h3, h4⟩ := (hff.and (lt_end g hv C'.fin C.fin (not_le.1 hn))).exists
    omega
  have W : Win p ω a v f f' a1 a2 := ⟨C, C', hff.mono fun _ h => h.le⟩
  obtain ⟨s', hne, hs⟩ := num_other s
  have tm : Tendsto (fun j => (f' j : ℝ) / T p j) atTop (𝓝 a2) := C'.fin.tendsto g hv
  -- if the slot is old infinitely often then the side has a record at the end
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
  · refine .inr ?_
    have hlim := lim_flat g hv hF C'.lt h0 le_rfl tm (num s)
    have h12 : a1 < a2 := by
      refine lt_of_le_of_ne hle fun e => ?_
      subst e
      obtain ⟨j, hj⟩ := hff.exists
      exact absurd (C.same_flat C' h0 j) hj.ne
    by_contra hq
    exact C'.no_loc h0 (zero_le'.trans_lt h12) (num s) ⟨_, .inl rfl, .inl (recd hlim ((Filter.not_eventually.1 hq).mono fun _ h => not_not.1 h) h12)⟩
  · obtain ⟨I, hI⟩ := jump_at g hv C'.lt h0
    have tI : Tendsto (fun j => (I j : ℝ) / T p j) atTop (𝓝 a2) := at_tendsto g hv hI
    have lb := lim_before g hv C'.lt h0 hI le_rfl tI (.of_forall fun _ => le_rfl) (num s)
    rcases C'.at_jump g hv h0 hI with e | e
    · refine .inr ?_
      have h12 : a1 < a2 := by
        refine lt_of_le_of_ne hle fun e1 => ?_
        subst e1
        rcases C.at_jump g hv h0 hI with e2 | e2
        · obtain ⟨j, b1, b2, b3⟩ := (hff.and (e.and e2)).exists; omega
        · obtain ⟨j, b1, b2, b3⟩ := (hff.and (e.and e2)).exists; omega
      by_contra hq
      exact no_back hF hne hs C'.lt h0 (recd (lb.congr' (e.mono fun j hj => by dsimp only; rw [hj])) ((Filter.not_eventually.1 hq).mono fun _ h => not_not.1 h) h12)
    · -- after the jump: the jump step decides
      have hI1 : ∀ᶠ j in atTop, I j + 1 ≤ (mosaicTrace (p.finite j ω) n).length := by filter_upwards [e, h2'] with j b1 b2; omega
      have la := lim_after g hv C'.lt h0 hI le_rfl (tm.congr' (e.mono fun j hj => by rw [hj])) (.of_forall fun j => Nat.lt_succ_self _) (num s)
      have l1 := hlen (i := fun j => I j) (hI1.mono fun j h => (Nat.le_succ _).trans h)
      have l2 := hlen (i := fun j => I j + 1) hI1
      have A : Settles fun j => Top (p.finite j ω) n (I j) (I j + 1) s := by
        rcases lt_trichotomy (Function.leftLim (sw v (num s)) a2) (sw v (num s) a2) with h3 | h3 | h3
        · refine .inr ?_
          filter_upwards [(la.sub lb).eventually (lt_mem_nhds (sub_pos.2 h3)), l1, l2, hP.eventually_gt_atTop 0] with j b1 b2 b3 b4 b5
          have b6 := b5.lt
          rw [b2, b3] at b6
          rw [← sub_div] at b1
          have b7 := (div_pos_iff_of_pos_right b4).1 b1
          have b8 : (len p ω a j (I j + 1) (num s) : ℝ) < len p ω a j (I j) (num s) := by exact_mod_cast b6
          linarith
        · refine .inr ?_
          filter_upwards [still_of g hv hne hs C'.lt h0 hI h3, l1, l2] with j b1 b2 b3 b5
          have b6 := b5.lt
          rw [b2, b3, b1] at b6
          exact lt_irrefl _ b6
        · refine .inl ?_
          have h4 := (lb.sub la).pos_mul_atTop (sub_pos.2 h3) hP
          filter_upwards [h4.eventually_gt_atTop 2, l1, l2, hP.eventually_gt_atTop 0, L.alive hn, hI1] with j b1 b2 b3 b4 b5 b6
          refine top_of_drop b5 b6 ?_
          rw [b2, b3]
          rw [← sub_div, div_mul_cancel₀ _ b4.ne'] at b1
          have : (len p ω a j (I j + 1) (num s) : ℝ) + 2 < len p ω a j (I j) (num s) := by linarith
          exact_mod_cast this
      have CI : P1644.Cut p ω a v I a2 := ⟨at_here h0 hI, C'.lt, fun h => absurd h h0⟩
      rcases end_order g hv C.fin CI.fin with o | o
      · -- the cut `t` is the jump step or earlier; which one settles
        rcases end_order g hv CI.fin C.fin with o' | o'
        · refine A.congr ?_
          filter_upwards [e, o, o', hff] with j b1 b2 b3 b4
          rw [b1, show f j = I j by omega]
        · have CJ : P1644.Cut p ω a v f' a2 := C'
          have hs1 := sharp_mn g hv hF C CI CJ CJ (num s)
          refine (A.and (sharp_settles hs1 1).not).congr ?_
          filter_upwards [e, o', hn, hf, hI1, L.alive hn, h2'] with j b1 b2 ⟨c, b3⟩ b4 b5 b6 b7
          have k1 := low_mn (f := f) (f' := I) b3 b4 ((Nat.le_succ _).trans b5) s
          have k2 := low_mn (f := f') (f' := f') b3 b4 b7 s
          rw [P965.low_self] at k2
          rw [← k1, ← k2, b1, top_through b6 (state_some b6 (b2.le.trans ((Nat.le_succ _).trans b5))) (state_some b6 ((Nat.le_succ _).trans b5)) b2]
          refine and_congr_right fun _ => ?_
          omega
      · obtain ⟨j, b1, b2, b3⟩ := (o.and (hff.and e)).exists; omega

end CriticalFK.P1649
