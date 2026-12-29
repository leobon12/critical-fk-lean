import CriticalFK.P1931Data
import CriticalFK.P1931Corner
import CriticalFK.P1927Loc

/-! P1931: the triangles of the ring in the first stage: the omitted middle is near, the omitted outer parts are far. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem seam_disk (hk : W.Ok e r P) {t : Flag n} (h : t ∈ W.seamFlags) : t ∈ W.disk.flags := by
  have w := mainW hk
  have key : ∀ {x}, x ≤ W.trace.steps.length → .inl t ∈ range (W.main.state x).dart → t ∈ W.disk.flags := by
    intro x hx h
    have := w.nest (Nat.zero_le x) hx h
    rw [main0 hk] at this
    exact (inl_flags hk.geo).2 this
  rcases (P1927.seam_iff hk).1 h with ⟨hA, h1⟩ | ⟨hA, h1⟩
  exacts [key hA.le h1.1, key le_rfl h1]

/-- A later run which is not empty. -/
theorem next_run {l : List ℕ} {a b : ℕ} (h : pre l a < pre l b) : ∃ d, a + d < b ∧ ∃ h' : a + d < l.length, 0 < l[a+d] := by
  have h1 : ∃ d, pre l a < pre l (a+d+1) := ⟨b - a, h.trans_le (pre_mono l (by have := pre_lt h; omega))⟩
  obtain ⟨h2, h3⟩ := Nat.find_spec h1, fun k => Nat.find_min h1 (m := k)
  generalize Nat.find h1 = d at h2 h3
  have h4 : pre l (a+d) ≤ pre l a := by
    rcases d with _ | d
    · exact le_rfl
    · exact not_lt.1 (h3 d (Nat.lt_succ_self d))
  have h5 : a + d < l.length := by
    by_contra h6
    rw [pre_all l (by omega : l.length ≤ a+d+1)] at h2
    rw [pre_all l (by omega : l.length ≤ a+d)] at h4
    omega
  refine ⟨d, ?_, h5, ?_⟩
  · by_contra h6
    have := pre_mono l (show b ≤ a + d by omega); omega
  · rw [pre_succ h5] at h2; omega

/-- An earlier one. -/
theorem prev_run {l : List ℕ} {a b : ℕ} (h : pre l a < pre l b) (hb : b ≤ l.length) : ∃ m₀ d, m₀ + d + 1 = b ∧ ∃ h' : m₀ < l.length, 0 < l[m₀] := by
  induction b with
  | zero => have := pre_lt h; omega
  | succ b ih =>
    by_cases h1 : 0 < l[b]'(by omega)
    · exact ⟨b, 0, by omega, by omega, h1⟩
    · rw [pre_succ (by omega)] at h
      obtain ⟨m₀, d, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨m₀, d+1, by omega, h3⟩

section Main
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁') (hp : e.kind = .positive)
  {l : List ℕ} {g : ℕ} {side : F14.Side} {runs : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
  (H : RingOne W e P l g side runs lk bse rt)
include D hp H

theorem ring_nums : 100 * ((pre l g : ℤ) - pre l (g - seamNear e P)) ≤ 131 * N ∧ 100 * ((pre l (g + seamNear e P) : ℤ) - pre l g) ≤ 131 * N ∧
    F - N + 4 ≤ pre l g - pre l (g - seamFar e P) ∧ F - N + 4 ≤ pre l (g + seamFar e P + 1) - pre l g ∧ pre l (g + seamNear e P) < pre l (g + seamFar e P + 1) := by
  have hs := D.sizes
  obtain ⟨-, -, a1, a2, -, -⟩ := anchors_near hs D.one D.one' D.two
  have C := chunks_of hp H.D.seam D.tw.reads D.tw.regular
  have n1 := hs.N0
  have n2 := hs.far
  have n3 := hs.κN
  have n4 := hs.dN
  have eN := hs.eN
  have eF := hs.eF
  have q1 := abs_le.1 (show |δ₀ - N| ≤ 31 * N / 100 by omega)
  have q2 := abs_le.1 (show |δ₁ - N| ≤ 31 * N / 100 by omega)
  subst eN eF
  obtain ⟨p1, p2⟩ := anchor_pos H D.tw.ok hp D.anch C (by omega) (by omega) (by omega) (by omega)
  have room := H.D.room
  have h1 := C.up (seamFar e P - seamNear e P) (by omega)
  have h2 := C.down (seamFar e P - seamNear e P + 1) le_rfl
  rw [show g - seamFar e P + (seamFar e P - seamNear e P) = g - seamNear e P by omega] at h1
  rw [show g + seamNear e P + (seamFar e P - seamNear e P + 1) = g + seamFar e P + 1 by omega] at h2
  have h1' := abs_le.1 (show |((pre l (g - seamNear e P) : ℤ) - pre l (g - seamFar e P)) - (seamFar e P - seamNear e P : ℕ)| ≤ seamNear e P / 1000 by omega)
  have h2' := abs_le.1 (show |((pre l (g + seamFar e P + 1) : ℤ) - pre l (g + seamNear e P)) - (seamFar e P - seamNear e P + 1 : ℕ)| ≤ seamNear e P / 1000 by omega)
  omega

omit hp in
/-- The slot of the disk in use at an inner place. -/
theorem inner_near {x : ℕ} (hx : x < W.used.filling.1) (h : |(pre l g : ℤ) - x| ≤ 2 * N - 2) : W.used.slotTrace ((W.used.filling.1 - x) % W.used.filling.1) ⊆ W.near e r P := by
  obtain ⟨z, hz⟩ := H.slot D.tw.ok
  obtain ⟨s, hs⟩ := sd_exists W.used (Nat.mod_lt (W.used.filling.1 - x) (by omega))
  rw [sd_trace hs]
  refine near_arc D.sizes (by omega) h ?_
  rcases Nat.eq_zero_or_pos x with rfl | h0
  · rw [Nat.sub_zero, Nat.mod_self] at hs
    rw [slotAt_mk (i := 0) (m := z) (by omega) (by push_cast; linarith)]; exact hs
  · rw [Nat.mod_eq_of_lt (by omega)] at hs
    rw [slotAt_mk (i := W.used.filling.1 - x) (m := z - 1) (by omega) (by push_cast [Nat.cast_sub hx.le]; linarith)]; exact hs

omit hp in
theorem inner_far' {x : ℕ} (hx : x < W.used.filling.1) (h : F - N + 2 ≤ (pre l g : ℤ) - x ∧ (pre l g : ℤ) - x ≤ W.used.filling.1 - (F - N + 2) ∨
    F - N + 2 ≤ (pre l g : ℤ) - x + W.used.filling.1 ∧ (pre l g : ℤ) - x ≤ - (F - N + 2)) : W.used.slotTrace ((W.used.filling.1 - x) % W.used.filling.1) ⊆ W.far e r P := by
  obtain ⟨z, hz⟩ := H.slot D.tw.ok
  obtain ⟨s, hs⟩ := sd_exists W.used (Nat.mod_lt (W.used.filling.1 - x) (by omega))
  rw [sd_trace hs]
  have e1 : P1488.slotAt W.used (W.slot + ((pre l g : ℤ) - x)) = some s := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [Nat.sub_zero, Nat.mod_self] at hs
      rw [slotAt_mk (i := 0) (m := z) (by omega) (by push_cast; linarith)]; exact hs
    · rw [Nat.mod_eq_of_lt (by omega)] at hs
      rw [slotAt_mk (i := W.used.filling.1 - x) (m := z - 1) (by omega) (by push_cast [Nat.cast_sub hx.le]; linarith)]; exact hs
  rcases h with h | h
  · exact far_arc D.sizes h.1 h.2 e1
  · rw [← slotAt_shift (k := W.slot + ((pre l g : ℤ) - x + W.used.filling.1)) (w := 1) (by ring)] at e1
    exact far_arc D.sizes h.1 (by omega) e1

/-- An outer base near the label. -/
theorem outer_near {m : ℕ} (h1 : g < m + seamNear e P) (h2 : m ≤ g + seamNear e P) : tutteSideTrace M (bse (basePos l m)) ⊆ W.near e r P := by
  have hk := D.tw.ok
  have hb := D.big
  have room := H.D.room
  have bn := hb.near
  have bg := hb.far
  obtain ⟨p1, p2, -⟩ := hk.past hp
  have cu := hk.cuts
  have cl := hk.clear (W.step+1) (fun _ => ⟨by omega, p1⟩) (fun h => by rw [hp] at h; cases h)
  have b1 := to_int cl.1
  obtain ⟨t, h3, -, j, hj, h4, h5⟩ := H.D.old m (by omega) (by omega) false
  obtain ⟨hi, h6⟩ := H.seam.1 h3
  rw [← (H.R.tri hi h6).2, ← sd_trace h4]
  exact ring_near hb hp (by omega) hj ⟨by omega, by omega⟩

theorem outer_far {m : ℕ} (hm : m < l.length) (h1 : m + seamFar e P ≤ g ∨ g + seamFar e P < m) : tutteSideTrace M (bse (basePos l m)) ⊆ W.far e r P := by
  have hk := D.tw.ok
  have w := mainW hk
  have hA := H.D.lt
  have hi := (List.getElem?_eq_some_iff.1 (at_base l m hm).1).1
  obtain ⟨u, hu⟩ := H.R.inl _ hi false
  have e1 := (H.R.tri hi hu).2
  have hw : W.Seam e (basePos l m) false u := H.seam.2 ⟨hi, hu⟩
  rw [← e1]
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have pos : 0 < (W.main.state W.step).filling.1 := (step_facts (w.geo _ hA.le) (w.step _ hA)).1.pos
    obtain ⟨s, hs⟩ := sd_exists _ pos
    obtain ⟨b', t, h1, h2⟩ := H.D.root.1 s hs
    rw [e1, ← (H.R.tri hi (H.seam.1 h1).2).2, h2, trace_flip, ← sd_trace hs]
    exact fun _ h => far_pinch (.inl h)
  · obtain ⟨j, hj, h2, -⟩ := H.R.outer m h0 hm
    obtain ⟨m', b', h3, h4, j', hj', h5, h6⟩ := H.D.new u (H.D.own _ _ _ hw).1 (e1 ▸ sd_mem h2)
    have h7 : m' = m := by
      have := (H.D.inj _ _ _ _ _ hw h3).1
      rcases lt_trichotomy m m' with h | h | h
      · have := basePos_lt h hm; omega
      · exact h.symm
      · have := basePos_lt h h4; omega
    subst h7
    rw [← sd_trace h5]
    exact ring_far hp hj' (by omega)

/-- **The omitted middle of the ring is near.** -/
theorem mid_near {i : ℕ} {b u} (h1 : basePos l (g - seamNear e P + 1) ≤ i) (h2 : i ≤ basePos l (g + seamNear e P)) (hu : W.Seam e i b u) :
    range (flagInclusion M.1.val u) ⊆ Near W e r P := by
  obtain ⟨hi, hu'⟩ := H.seam.1 hu
  refine flag_fat (seam_disk D.tw.ok (ring_seam D.tw.ok hu).1) ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := ring_nums D hp H
  have n1 := D.sizes.N0
  have room := H.D.room
  have room' := H.D.room'
  have q := H.R.sum
  have bn := D.big.near
  have q2 := pre_le l (g + seamFar e P + 1)
  obtain ⟨m, hm, rfl | ⟨t, ht, rfl⟩⟩ := pos_cases l hi
  · have h3 : g < m + seamNear e P := by
      by_contra h; have := basePos_lt (l := l) (show m < g - seamNear e P + 1 by omega) hm; omega
    have h4 : m ≤ g + seamNear e P := by
      by_contra h; have := basePos_lt (l := l) (show g + seamNear e P < m by omega) (by omega); omega
    have b1 := pre_mono l (show g - seamNear e P ≤ m by omega)
    have b2 := pre_mono l h4
    obtain ⟨d', -, h5⟩ := next_run (l := l) (a := m) (b := g + seamFar e P + 1) (by omega)
    exact H.R.corners_outer hm d' h5 (outer_near D hp H h3 h4) (inner_near D H (by omega) (by rw [abs_le]; omega)) hu'
  · have h3 : g < m + seamNear e P := by
      by_contra h
      have := basePos_mono l (show m + 1 ≤ g - seamNear e P + 1 by omega)
      rw [basePos_eq (show m + 1 ≤ l.length from hm), pre_succ hm] at this
      rw [basePos_eq hm.le] at h1; omega
    have h4 : m < g + seamNear e P := by
      by_contra h; have := basePos_mono l (show g + seamNear e P ≤ m by omega); omega
    have b1 := pre_mono l (show g - seamNear e P ≤ m by omega)
    have b2 := pre_mono l (show m + 1 ≤ g + seamNear e P by omega)
    rw [pre_succ hm] at b2
    exact H.R.corners_inner hm ht (outer_near D hp H h3 h4.le) (inner_near D H (by omega) (by rw [abs_le]; omega)) hu'

/-- **The omitted outer parts of the ring are far.** -/
theorem out_far {i : ℕ} {b u} (h1 : i ≤ basePos l (g - seamFar e P) ∨ basePos l (g + seamFar e P + 1) ≤ i) (hu : W.Seam e i b u) :
    range (flagInclusion M.1.val u) ⊆ Far W e r P := by
  obtain ⟨hi, hu'⟩ := H.seam.1 hu
  refine flag_fat (seam_disk D.tw.ok (ring_seam D.tw.ok hu).1) ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := ring_nums D hp H
  have n1 := D.sizes.N0
  have n2 := D.sizes.far
  have room := H.D.room
  have room' := H.D.room'
  have q := H.R.sum
  have bn := D.big.near
  have q2 := pre_le l (g + seamFar e P + 1)
  obtain ⟨m, hm, rfl | ⟨t, ht, rfl⟩⟩ := pos_cases l hi
  · rcases le_or_gt (m + seamFar e P) g with h3 | h3
    · have b1 := pre_mono l (show m ≤ g - seamFar e P by omega)
      obtain ⟨d', -, h5⟩ := next_run (l := l) (a := m) (b := g + seamFar e P + 1) (by omega)
      exact H.R.corners_outer hm d' h5 (outer_far D hp H hm (.inl h3)) (inner_far' D H (by omega) (by omega)) hu'
    · have h4 : g + seamFar e P < m := by
        by_contra h
        rcases h1 with h1 | h1
        · have := basePos_lt (l := l) (show g - seamFar e P < m by omega) (by omega); omega
        · have := basePos_lt (l := l) (show m < g + seamFar e P + 1 by omega) hm; omega
      have b1 := pre_mono l (show g + seamFar e P + 1 ≤ m by omega)
      have b2 := pre_le l m
      obtain ⟨m₀, d', rfl, h5⟩ := prev_run (l := l) (a := g) (b := m) (by omega) hm.le
      exact H.R.corners_outer_back d' hm h5 (outer_far D hp H hm (.inr h4)) (inner_far' D H (by omega) (by omega)) hu'
  · have b3 := pre_le l (m+1)
    rw [pre_succ hm] at b3
    rcases h1 with h1 | h1
    · have h3 : m + 1 ≤ g - seamFar e P := by
        by_contra h; have := basePos_mono l (show g - seamFar e P ≤ m by omega); omega
      have b1 := pre_mono l h3
      rw [pre_succ hm] at b1
      exact H.R.corners_inner hm ht (outer_far D hp H hm (.inl (by omega))) (inner_far' D H (by omega) (by omega)) hu'
    · have h3 : g + seamFar e P + 1 ≤ m := by
        by_contra h
        have := basePos_mono l (show m + 1 ≤ g + seamFar e P + 1 by omega)
        rw [basePos_eq (show m + 1 ≤ l.length from hm), pre_succ hm] at this
        rw [basePos_eq hm.le] at h1; omega
      have b1 := pre_mono l h3
      exact H.R.corners_inner hm ht (outer_far D hp H hm (.inr (by omega))) (inner_far' D H (by omega) (by omega)) hu'
end Main

end CriticalFK.P1931
