import CriticalFK.P1931PosRim

/-! P1931: `Rim` for the kind `.positive`, put together. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ}

theorem same_side {T : EmbeddedDisk M} {k k' : ℤ} (h : k = k') {s s' : TutteSide M} (h1 : P1488.slotAt T k = some s) (h2 : P1488.slotAt T k' = some s') : s = s' := by
  subst h; exact Option.some.inj (h1.symm.trans h2)

theorem slotAt_shift {T : EmbeddedDisk M} {k k' w : ℤ} (h : k = k' + T.filling.1 * w) : P1488.slotAt T k = P1488.slotAt T k' := by
  rw [slotAt_sd, slotAt_sd, h, Int.add_mul_emod_self_left]

/-- Two triangles over inner bases with one bit look alike. -/
theorem ring_sim {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {side side' runs runs' l l' lk bse rt lk' bse' rt'} (h : RingD T C E side runs l lk bse rt)
    (h' : RingD T' C' E' side' runs' l' lk' bse' rt') (hb : T.blue = T'.blue) {i i' b c u u'} (hc : (wd l)[i]? = some c) (hc' : (wd l')[i']? = some c)
    (hu : lk i b = .inl u) (hu' : lk' i' b = .inl u') : Sim M M' u u' := by
  have h1 := h.occ hc hu
  have h2 := h'.occ hc' hu'
  have h3 := (h.bit hc hu).trans (h'.bit hc' hu').symm
  rw [hb, ← h2, decide_eq_decide] at h1
  refine ⟨?_, h1⟩
  by_cases a : P84.Occ M u <;> by_cases b : P84.Occ M' u' <;> cases hc : u.2 <;> cases hc' : u'.2 <;> simp_all

section Main
variable {l l' : List ℕ} {g g' : ℕ} {side side' : F14.Side} {runs runs' : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
  {lk' : ℕ → Bool → TutteSide M'} {bse' : ℕ → TutteSide M'} {rt' : Bool → TutteSide M'} {R : PassageRecord} {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ}
  (hs : Sizes e r P N F κ d Λ) (hb : Big e r P) (hk : W.Ok e r P) (hk' : W'.Ok e r P)
  (H : RingOne W e P l g side runs lk bse rt) (H' : RingOne W' e P l' g' side' runs' lk' bse' rt')
  (Q : PosNums l l' g g' (seamNear e P) (seamFar e P) δ₀ δ₁ δ₀' δ₁' c) (hq : 0 < W.used.filling.1) (hq' : 0 < W'.used.filling.1)
  (hbl : (W.main.state W.step).blue = (W'.main.state W'.step).blue)
include hs hb hk hk' H H' Q hq hq' hbl

local notation "VV" => V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P)
local notation "FarC" => Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P)

omit hs hb hq hq' in
/-- The copy of a triangle on an inner base of the upper chunk. -/
theorem upper_tr {m' : ℕ} (hm' : m' < l'.length) {t : ℕ} (ht : t < l'[m']) (h1 : g' ≤ m' + seamFar e P) (h2 : m' + seamNear e P ≤ g') {s'}
    (h' : P1488.slotAt W'.used (W'.slot + ((pre l' g' : ℤ) - (pre l' m' + t : ℕ))) = some s') :
    ∃ k s, k = pre l' g' - (pre l' m' + t : ℕ) + δ₀ - δ₀' ∧ k ≤ pre l g - pre l (g - seamFar e P) ∧ P1488.slotAt W.used (W.slot + k) = some s ∧ TR (RelS W W' e r P) s s' := by
  obtain ⟨j, hj, rfl, hm, ht0, e1, e2⟩ := Q.upper hm' ht h1 h2
  obtain ⟨u', hu', hs'⟩ := H'.inner hk' hm' ht false
  obtain ⟨u, hu, hs⟩ := H.inner hk hm ht0 false
  refine ⟨_, _, e1, by omega, hs, u, u', ?_, rfl, Option.some.inj (hs'.symm.trans h')⟩
  exact ⟨chunk_rel H.D.seam H'.D.seam false (by simp) (by simp) Q.up hj hm hm' ht0 ht hu hu',
    chunk_rel H.D.seam H'.D.seam false (by simp) (by simp) Q.up hj hm hm' ht0 ht (H.D.sm _ _ _ hu) (H'.D.sm _ _ _ hu'),
    ring_sim H.R H'.R hbl (at_run l _ hm t ht0).1 (at_run l' _ hm' t ht).1 (H.seam.1 hu).2 (H'.seam.1 hu').2⟩

omit hs hb hq hq' in
theorem lower_tr {m' : ℕ} (hm' : m' < l'.length) {t : ℕ} (ht : t < l'[m']) (h1 : g' + seamNear e P ≤ m') (h2 : m' ≤ g' + seamFar e P) {s'}
    (h' : P1488.slotAt W'.used (W'.slot + ((pre l' g' : ℤ) - (pre l' m' + t : ℕ))) = some s') :
    ∃ k s, k = pre l' g' - (pre l' m' + t : ℕ) + δ₁' - δ₁ ∧ pre l g - pre l (g + seamFar e P + 1) < k ∧ P1488.slotAt W.used (W.slot + k) = some s ∧ TR (RelS W W' e r P) s s' := by
  obtain ⟨j, hj, rfl, hm, ht0, e1, e2⟩ := Q.lower hm' ht h1 h2
  obtain ⟨u', hu', hs'⟩ := H'.inner hk' hm' ht false
  obtain ⟨u, hu, hs⟩ := H.inner hk hm ht0 false
  refine ⟨_, _, e1, by omega, hs, u, u', ?_, rfl, Option.some.inj (hs'.symm.trans h')⟩
  exact ⟨chunk_rel H.D.seam H'.D.seam true (by simp) (by simp) Q.down hj hm hm' ht0 ht hu hu',
    chunk_rel H.D.seam H'.D.seam true (by simp) (by simp) Q.down hj hm hm' ht0 ht (H.D.sm _ _ _ hu) (H'.D.sm _ _ _ hu'),
    ring_sim H.R H'.R hbl (at_run l _ hm t ht0).1 (at_run l' _ hm' t ht).1 (H.seam.1 hu).2 (H'.seam.1 hu').2⟩

omit H hk hs hq hq' Q hbl in
theorem mid_cls {m' : ℕ} (hm' : m' < l'.length) {t : ℕ} (ht : t < l'[m']) (h1 : g' < m' + seamNear e P) (h2 : m' < g' + seamNear e P) {s'}
    (h' : P1488.slotAt W'.used (W'.slot + ((pre l' g' : ℤ) - (pre l' m' + t : ℕ))) = some s') : ∃ u', bs M' u' = s' ∧ W'.Gap e r P u' := by
  obtain ⟨u', hu', hs'⟩ := H'.inner hk' hm' ht false
  exact ⟨u', Option.some.inj (hs'.symm.trans h'), mid_gap H'.D hm' ht hu' hb h1 h2⟩

omit hq' in
theorem pos_left (k' : ℤ) (h0 : 0 ≤ k') (hc : k' < c) (s : TutteSide M) (s' : TutteSide M') (h : P1488.slotAt W.used (W.slot + (k' + δ₀ - δ₀')) = some s)
    (h' : P1488.slotAt W'.used (W'.slot + k') = some s') : VV s s' := by
  obtain ⟨r1, r2, r3⟩ := Q.room
  have r4 := Q.room'
  obtain ⟨-, a2, a3⟩ := Q.reach'
  have e0 := Q.e₀
  have e0' := Q.e₀'
  have e1' := Q.e₁'
  have ps := Q.pos
  have q := pre_le l' (g' + seamNear e P)
  obtain ⟨m', hm', t, ht, hx⟩ := pre_find (l := l') (x := pre l' g' - k'.toNat) (by omega)
  have ek : k' = pre l' g' - (pre l' m' + t : ℕ) := by have := pre_mono l' (show g' - seamFar e P ≤ g' by omega); omega
  have b1 := pre_lt (l := l') (a := m') (b := g' + seamNear e P) (by omega)
  have b2 := pre_lt (l := l') (a := g' - seamFar e P) (b := m' + 1) (by rw [pre_succ hm']; omega)
  rw [ek] at h'
  rcases le_or_gt (m' + seamNear e P) g' with h1 | h1
  · obtain ⟨k, s₁, e2, -, h2, h3⟩ := upper_tr hk hk' H H' Q hbl hm' ht (by omega) h1 h'
    obtain rfl := same_side (by rw [e2, ek]) h2 h
    exact .inl h3
  · obtain ⟨u', h2, h3⟩ := mid_cls hb hk' H' hm' ht h1 b1 h'
    have b3 := pre_mono l' (show g' - seamNear e P ≤ m' by omega)
    have sm := Q.small
    have bg := Q.big
    have n1 := abs_le.1 (show |δ₀ - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
    have n2 := abs_le.1 (show |δ₀' - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
    exact .inr (.inl ⟨near_arc hs hq (by have := hs.eN; rw [abs_le]; omega) h, .inl ⟨u', h2, h3⟩⟩)

omit hq' in
theorem pos_right (k' : ℤ) (h0 : k' ≤ 0) (hc : -c < k') (s : TutteSide M) (s' : TutteSide M') (h : P1488.slotAt W.used (W.slot + (k' + δ₁' - δ₁)) = some s)
    (h' : P1488.slotAt W'.used (W'.slot + k') = some s') : VV s s' := by
  obtain ⟨r1, r2, r3⟩ := Q.room
  have r4 := Q.room'
  obtain ⟨-, a2, a3⟩ := Q.reach'
  have e1 := Q.e₁
  have e1' := Q.e₁'
  have ps := Q.pos
  have q := pre_le l' (g' + seamFar e P + 1)
  obtain ⟨m', hm', t, ht, hx⟩ := pre_find (l := l') (x := pre l' g' + (-k').toNat) (by omega)
  have ek : k' = pre l' g' - (pre l' m' + t : ℕ) := by omega
  have b1 := pre_lt (l := l') (a := m') (b := g' + seamFar e P + 1) (by omega)
  have b2 := pre_lt (l := l') (a := g') (b := m' + 1) (by rw [pre_succ hm']; omega)
  rw [ek] at h'
  rcases le_or_gt (g' + seamNear e P) m' with h1 | h1
  · obtain ⟨k, s₁, e2, -, h2, h3⟩ := lower_tr hk hk' H H' Q hbl hm' ht h1 (by omega) h'
    obtain rfl := same_side (by rw [e2, ek]) h2 h
    exact .inl h3
  · obtain ⟨u', h2, h3⟩ := mid_cls hb hk' H' hm' ht (by omega) h1 h'
    have b3 := pre_mono l' (show m' + 1 ≤ g' + seamNear e P by omega)
    rw [pre_succ hm'] at b3
    have sm := Q.small
    have bg := Q.big
    have n1 := abs_le.1 (show |δ₁ - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
    have n2 := abs_le.1 (show |δ₁' - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
    exact .inr (.inl ⟨near_arc hs hq (by have := hs.eN; rw [abs_le]; omega) h, .inl ⟨u', h2, h3⟩⟩)

omit hq in
theorem pos_far (k' : ℤ) (h1 : c ≤ k') (h2 : k' ≤ W'.used.filling.1 - c) (s' : TutteSide M') (h' : P1488.slotAt W'.used (W'.slot + k') = some s') : FarC s' := by
  obtain ⟨r1, r2, r3⟩ := Q.room
  have r4 := Q.room'
  obtain ⟨a1, a2, a3, a4⟩ := Q.reach
  have e0' := Q.e₀'
  have e1' := Q.e₁'
  have ps := Q.pos
  have bg := Q.big
  have sm := Q.small
  have hc := Q.hc
  have eN := hs.eN
  have eF := hs.eF
  have n1 := abs_le.1 (show |δ₀ - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
  have n2 := abs_le.1 (show |δ₀' - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
  have n3 := abs_le.1 (show |δ₁ - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
  have n4 := abs_le.1 (show |δ₁' - seamNear e P| ≤ 31 * seamNear e P / 100 by omega)
  have q := pre_le l (g + seamFar e P + 1)
  rw [H.R.sum] at q
  obtain ⟨m', hm', t, ht, w, hw⟩ := H'.place hq' k'
  have q' := pre_le l' (m'+1)
  rw [H'.R.sum, pre_succ hm'] at q'
  have q2 := pre_le l' g'
  rw [H'.R.sum] at q2
  rw [← slotAt_shift (k := W'.slot + (k' + W'.used.filling.1 * w)) (k' := W'.slot + k') (w := w) (by ring), ← hw] at h'
  -- the distance is at least `c`
  have big : c ≤ (pre l' g' : ℤ) - (pre l' m' + t : ℕ) ∨ (pre l' g' : ℤ) - (pre l' m' + t : ℕ) ≤ -c := by
    rcases le_or_gt 0 w with h3 | h3
    · have : (0:ℤ) ≤ W'.used.filling.1 * w := mul_nonneg (by omega) h3
      left; omega
    · have : (W'.used.filling.1:ℤ) * w ≤ W'.used.filling.1 * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      right; omega
  by_cases h3 : m' + seamFar e P < g' ∨ g' + seamFar e P < m'
  · obtain ⟨u', hu', hs'⟩ := H'.inner hk' hm' ht false
    exact .inl ⟨u', Option.some.inj (hs'.symm.trans h'), ⟨far_out H'.D hm' ht hu' hk' hb h3, far_out H'.D hm' ht (H'.D.sm _ _ _ hu') hk' hb h3⟩⟩
  rcases le_or_gt (m' + seamNear e P) g' with h4 | h4
  · obtain ⟨k, s, e2, e3, h5, h6⟩ := upper_tr hk hk' H H' Q hbl hm' ht (by omega) h4 h'
    have := pre_mono l' (show m' + 1 ≤ g' by omega)
    rw [pre_succ hm'] at this
    exact .inr ⟨s, h6, far_arc hs (by omega) (by omega) h5⟩
  rcases le_or_gt (g' + seamNear e P) m' with h5 | h5
  · obtain ⟨k, s, e2, e3, h6, h7⟩ := lower_tr hk hk' H H' Q hbl hm' ht h5 (by omega) h'
    have := pre_mono l' (show g' ≤ m' by omega)
    rw [← slotAt_shift (k := W.slot + (k + W.used.filling.1)) (w := 1) (by ring)] at h6
    exact .inr ⟨s, h7, far_arc hs (by omega) (by omega) h6⟩
  · have b1 := pre_mono l' (show g' - seamNear e P ≤ m' by omega)
    have b2 := pre_mono l' (show m' + 1 ≤ g' + seamNear e P by omega)
    rw [pre_succ hm'] at b2
    omega
end Main

end CriticalFK.P1931
