import CriticalFK.P1931PosRim2
import CriticalFK.P1931Help
import CriticalFK.P1927Edges

/-! P1931: `Rim` for both kinds, and all data of the helper for two stages with one record. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

section Neg
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (hs : Sizes e r P N F κ d Λ) (hb : Big e r P) {tw : Twins W W' e r P R} {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S)

theorem neg_anchor (hk : W.Ok e r P) (hs : Sizes e r P N F κ d Λ) (hb : Big e r P) (hp : e.kind = .negative) (A : Anch W e P δ₀ δ₁)
    (h1 : |δ₀ - N| ≤ N) (h2 : |δ₁ - N| ≤ N) : δ₀ = N ∧ δ₁ = N := by
  have D := used_data hk hb hp
  have dl := D.left
  have dr := D.right
  have a0 := A.slot₀
  have a1 := A.slot₁
  simp only [hp, reduceCtorEq, ite_false] at a0 a1
  have b0 := (D.anchor _ _ a0).2
  have b1 := (D.anchor _ _ a1).2
  have eN := hs.eN
  have eF := hs.eF
  have := hs.N0
  have := hs.far
  have ps := A.pos
  rw [abs_le] at h1 h2
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at b0 b1
  omega

include hs hb H in
theorem neg_rim (hd : Disjoint (W.near e r P) (W.far e r P)) (hp : e.kind = .negative) (hc : F - N + 2 ≤ c ∧ c ≤ F) (h0 : δ₀ = δ₀') (h1 : δ₁ = δ₁') : Rim W W' e r P c δ₀ δ₁ δ₀' δ₁' := by
  subst h0 h1
  have hk := tw.ok
  have hk' := tw.ok'
  have D := used_data hk hb hp
  have D' := used_data hk' hb hp
  have dl := D.left
  have dr := D.right
  have dl' := D'.left
  have dr' := D'.right
  have eF := hs.eF
  have eN := hs.eN
  have n1 := hs.N0
  have n2 := hs.far
  -- slots at one distance
  have key : ∀ k : ℤ, |k| ≤ F → ∀ s s', P1488.slotAt W.used (W.slot + k) = some s → P1488.slotAt W'.used (W'.slot + k) = some s' →
      V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s' := by
    intro k hk1 s s' h h'
    have hk2 := abs_le.1 hk1
    rw [slotAt_mk (i := (W.slot + k).toNat) (m := 0) (by omega) (by omega)] at h
    rw [slotAt_mk (i := (W'.slot + k).toNat) (m := 0) (by omega) (by omega)] at h'
    exact used_V hb H hp (k := k) (by omega) (by omega) (by omega) h h'
  refine ⟨by rw [used_blue hk hp, used_blue hk' hp]; exact tw.blue, fun k' h1 h2 s s' h h' => ?_, fun k' h1 h2 s s' h h' => ?_, fun k' h1 h2 s' h' => ?_⟩
  · rw [add_sub_cancel_right] at h
    exact key k' (by rw [abs_of_nonneg h1]; omega) s s' h h'
  · rw [add_sub_cancel_right] at h
    exact key k' (by rw [abs_of_nonpos h1]; omega) s s' h h'
  · have hq' : (0:ℤ) < W'.used.filling.1 := by omega
    obtain ⟨i, hi, m, e1, e2⟩ := slotAt_index (T := W'.used) (by omega) (W'.slot + k')
    by_cases h3 : (seamFar e P : ℤ) < |(i:ℤ) - W'.slot|
    · exact used_cls hb H hp hi (e2.symm.trans h') h3
    obtain ⟨s, hsd⟩ := slotAt_some (T := W.used) (by omega) (W.slot + ((i:ℤ) - W'.slot))
    have big : c ≤ (i:ℤ) - W'.slot ∨ (i:ℤ) - W'.slot ≤ -c := by
      rcases le_or_gt m 0 with h4 | h4
      · have : (W'.used.filling.1:ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq'.le h4
        left; omega
      · have : (W'.used.filling.1:ℤ) * 1 ≤ W'.used.filling.1 * m := mul_le_mul_of_nonneg_left (by omega) hq'.le
        right; omega
    have h3' := abs_le.1 (not_lt.1 h3)
    refine (key _ (eF ▸ not_lt.1 h3) s s' hsd ?_).toFar hd ?_
    · rw [slotAt_mk (i := i) (m := 0) hi (by ring), ← h', e2]
    · rcases big with h4 | h4
      · exact far_arc hs (by omega) (by omega) hsd
      · rw [← slotAt_shift (k := W.slot + ((i:ℤ) - W'.slot + W.used.filling.1)) (w := 1) (by ring)] at hsd
        exact far_arc hs (by omega) (by omega) hsd
end Neg

theorem step_blue (hk : W.Ok e r P) (x : ℕ) (hx : x ≤ W.trace.steps.length) : (W.main.state x).blue = W.disk.blue := by
  have b := (mainW hk).blues x hx
  rwa [main0 hk] at b

/-- The numbers of the two rings of two stages with one record. -/
theorem pos_nums {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (hs : Sizes e r P N F κ d Λ) (tw : Twins W W' e r P R) (hp : e.kind = .positive)
    (A : Anch W e P δ₀ δ₁) (A' : Anch W' e P δ₀' δ₁')
    (h0 : 100 * |δ₀ - N| ≤ 31 * N) (h1 : 100 * |δ₁ - N| ≤ 31 * N) (h0' : 100 * |δ₀' - N| ≤ 31 * N) (h1' : 100 * |δ₁' - N| ≤ 31 * N)
    (hc : 3 * c ≤ 3 * F - N ∧ 3 * F - N ≤ 3 * c + 2) {l l' : List ℕ} {g g' : ℕ} {side side' : F14.Side} {runs runs' : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
    {lk' : ℕ → Bool → TutteSide M'} {bse' : ℕ → TutteSide M'} {rt' : Bool → TutteSide M'}
    (H : RingOne W e P l g side runs lk bse rt) (H' : RingOne W' e P l' g' side' runs' lk' bse' rt') :
    PosNums l l' g g' (seamNear e P) (seamFar e P) δ₀ δ₁ δ₀' δ₁' c := by
  have hk := tw.ok
  have hk' := tw.ok'
  have C := chunks_of hp H.D.seam tw.reads tw.regular
  have C' := chunks_of hp H'.D.seam tw.reads' tw.regular
  have eN := hs.eN
  have eF := hs.eF
  have n1 := hs.N0
  have n2 := hs.far
  subst eN eF
  obtain ⟨p1, p2⟩ := anchor_pos H hk hp A C (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p1', p2'⟩ := anchor_pos H' hk' hp A' C' (by omega) (by omega) (by omega) (by omega)
  have d1 := H.D.room
  have d2 := H.D.room'
  have d1' := H'.D.room
  have d2' := H'.D.room'
  have e1 := tw.reads.seam hp
  rw [tw.reads'.seam hp, H.D.seam, H'.D.seam] at e1
  obtain ⟨u1, u2⟩ := Prod.ext_iff.1 (Option.some.inj e1)
  exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, C, C', congrArg (fun s : S20.SeamChunk => s.3) u1.symm, congrArg (fun s : S20.SeamChunk => s.3) u2.symm, p1, p2, p1', p2', ⟨A'.pos.1, A'.pos.2, by omega⟩, ⟨by omega, by omega⟩, ⟨h0, h1, h0', h1'⟩, hc⟩

theorem pos_rim {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (hs : Sizes e r P N F κ d Λ) (hb : Big e r P) (tw : Twins W W' e r P R) (hp : e.kind = .positive)
    (hq : 0 < W.used.filling.1) (hq' : 0 < W'.used.filling.1) (A : Anch W e P δ₀ δ₁) (A' : Anch W' e P δ₀' δ₁')
    (h0 : 100 * |δ₀ - N| ≤ 31 * N) (h1 : 100 * |δ₁ - N| ≤ 31 * N) (h0' : 100 * |δ₀' - N| ≤ 31 * N) (h1' : 100 * |δ₁' - N| ≤ 31 * N)
    (hc : 3 * c ≤ 3 * F - N ∧ 3 * F - N ≤ 3 * c + 2) : Rim W W' e r P c δ₀ δ₁ δ₀' δ₁' := by
  have hk := tw.ok
  have hk' := tw.ok'
  obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one hk hb hp
  obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one hk' hb hp
  have hbl : (W.main.state W.step).blue = (W'.main.state W'.step).blue :=
    ((step_blue hk _ (P1927.step_le hk)).trans tw.blue).trans (step_blue hk' _ (P1927.step_le hk')).symm
  have Q := pos_nums hs tw hp A A' h0 h1 h0' h1' hc H H'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have b1 : W.used.blue = !(W.main.state W.step).blue := H.R.bC
    have b2 : W'.used.blue = !(W'.main.state W'.step).blue := H'.R.bC
    rw [b1, b2, hbl]
  · exact pos_left hs hb hk hk' H H' Q hq hbl
  · exact pos_right hs hb hk hk' H H' Q hq hbl
  · exact pos_far hs hb hk hk' H H' Q hq' hbl

theorem HData.nums {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁') (hp : e.kind = .positive)
    {l l' : List ℕ} {g g' : ℕ} {side side' : F14.Side} {runs runs' : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
    {lk' : ℕ → Bool → TutteSide M'} {bse' : ℕ → TutteSide M'} {rt' : Bool → TutteSide M'}
    (H : RingOne W e P l g side runs lk bse rt) (H' : RingOne W' e P l' g' side' runs' lk' bse' rt') :
    PosNums l l' g g' (seamNear e P) (seamFar e P) δ₀ δ₁ δ₀' δ₁' c := by
  obtain ⟨-, -, a1, a2, a3, a4⟩ := anchors_near D.sizes D.one D.one' D.two
  have s1 := D.sizes.N0
  have s2 := D.sizes.κN
  have s3 := D.sizes.dN
  exact pos_nums D.sizes D.tw hp D.anch D.anch' (by omega) (by omega) (by omega) (by omega) D.hc H H'

/-- All data of the helper exist for large sizes. -/
theorem data_large {e : PassageCase} (he : e.regime.Valid) (hh : e.hasHelper = true) : ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
    ∀ (n n' : ℕ+) (M : ST1.Decorated n) (M' : ST1.Decorated n') (W : Stage M) (W' : Stage M') (R : PassageRecord), Twins W W' e r P R →
      Disjoint (W.near e r P) (W.far e r P) → ∃ N F κ d Λ c δ₀ δ₁ δ₀' δ₁', HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁' := by
  obtain ⟨L₁, H1⟩ := big_large he
  obtain ⟨L₂, H2⟩ := sizes_large he
  refine ⟨max L₁ L₂, fun r P hr hP n n' M M' W W' R tw hd => ?_⟩
  have hb := H1 r P ((le_max_left _ _).trans hr) ((le_max_left _ _).trans hP)
  obtain ⟨N, F, κ, d, Λ, hs, e1, e2, e3⟩ := H2 r P ((le_max_right _ _).trans hP) R hb tw.regular
  obtain ⟨δ₀, δ₁, δ₀', δ₁', A, A', T⟩ := htwo hh hs e3 tw
  have O := hone he hb hs e1 e2 e3 tw.ok
  have O' := hone he hb hs e1 e2 e3 tw.ok'
  obtain ⟨-, -, a1, a2, a3, a4⟩ := anchors_near hs O O' T
  have s1 := hs.N0
  have s2 := hs.κN
  have s3 := hs.dN
  have s4 := hs.Λ0
  have s5 := hs.far
  have hq := used_pos hs tw.ok (by have := O.wide; omega)
  have hq' := used_pos hs tw.ok' (by have := O'.wide; omega)
  refine ⟨N, F, κ, d, Λ, (3 * F - N)/3, δ₀, δ₁, δ₀', δ₁', tw, hb, hd, hs, ?_, by omega, O, O', T, A, A'⟩
  rcases tw.ok.kind with hp | hp
  · exact pos_rim hs hb tw hp hq hq' A A' (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨S, H, -⟩ := main_duo hb tw hd
    obtain ⟨b1, b2⟩ := neg_anchor tw.ok hs hb hp A (by omega) (by omega)
    obtain ⟨b3, b4⟩ := neg_anchor tw.ok' hs hb hp A' (by omega) (by omega)
    exact neg_rim hs hb H hd hp (by omega) (by omega) (by omega)

end CriticalFK.P1931
