import CriticalFK.P1927Stage
import CriticalFK.P1927Word
import CriticalFK.P1927Nums

/-! P1927: the ring of the aperture (kind `.positive`): its triangles over the slots of the next polygon, with labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

theorem base_word' {w : List Bool} {l : List ℕ} (hw : w = wordOf l) (m : ℕ) (hm : m < l.length) : ∃ h : basePos l m < w.length,
    w[basePos l m] = true ∧ ct w true (basePos l m) = m := by subst hw; exact base_word l m hm

theorem base_place' {w : List Bool} {l : List ℕ} (hw : w = wordOf l) {i : ℕ} (hi : i < w.length) (h : w[i] = true) (hm : ct w true i < l.length) :
    i = basePos l (ct w true i) := by subst hw; exact base_place hi h hm

/-- The runs in the order of the corners. -/
def ord (side : F14.Side) (runs : List ℕ) : List ℕ := if side = .left then runs else runs.reverse

theorem ord_word (side : F14.Side) (runs : List ℕ) : runWord side runs = wordOf (ord side runs) := by
  cases side
  · rfl
  · rw [runWord_right]; rfl
theorem ord_length (side : F14.Side) (runs : List ℕ) : (ord side runs).length = runs.length := by
  cases side <;> simp [ord]

section One
variable {T C E : EmbeddedDisk M} {side : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (h : EmbeddedStep T (.face side runs) C E)
include hT h

/-- Slot `m - 1` of the ring disk in the next polygon. -/
theorem ring_slot {D : EmbeddedDisk M} (hr : EmbeddedReroot D E (ringRoot side runs.length E.filling.1)) (hper : E.filling.1 + 2 = T.filling.1 + runs.length)
    (hp : 0 < T.filling.1) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < runs.length) :
    ∃ j < E.filling.1, sd E j = sd D (m-1) ∧ (side = .left ∧ j + 1 = m ∨ side = .right ∧ (m + 1 < runs.length ∧ j + runs.length = E.filling.1 + m + 1 ∨ m + 1 = runs.length ∧ j = 0)) := by
  obtain ⟨-, a2, -, a3⟩ := reroot_sd hr
  cases side
  · refine ⟨m-1, by omega, ?_, .inl ⟨rfl, by omega⟩⟩
    rw [a3 (m-1) (by omega)]; simp only [ringRoot, ite_true, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega)]
  · by_cases g : m + 1 = runs.length
    · refine ⟨0, by omega, ?_, .inr ⟨rfl, .inr ⟨g, rfl⟩⟩⟩
      obtain ⟨j, b1, b2⟩ := right_ring_sd (by omega) hr (i := 0) (by omega)
      rw [b1]; congr 1; omega
    · refine ⟨E.filling.1 + m + 1 - runs.length, by omega, ?_, .inr ⟨rfl, .inl ⟨by omega, by omega⟩⟩⟩
      obtain ⟨j, b1, b2⟩ := right_ring_sd (by omega) hr (i := E.filling.1 + m + 1 - runs.length) (by omega)
      rw [b1]; congr 1; omega

/-- A new slot of the next polygon is the base of a ring triangle at the place of an outer base. -/
theorem ring_new {t : Flag n} (ht : Own T E t) (hb : bs M t ∈ range E.dart) : ∃ m b, 1 ≤ m ∧ m < runs.length ∧
    P1488.RingFlag T C side runs (basePos (ord side runs) m) b t ∧ ∃ j < E.filling.1, sd E j = some (bs M t) ∧
      (side = .left ∧ j + 1 = m ∨ side = .right ∧ (m + 1 < runs.length ∧ j + runs.length = E.filling.1 + m + 1 ∨ m + 1 = runs.length ∧ j = 0)) := by
  have k := (step_facts hT h).1
  have dj := (child_sub hT h).2
  rcases own_cases hT h ht with h1 | ⟨side', runs', i, b, e, h1⟩
  · exact (disjoint_left.1 dj (has_seam k.gC h1).2 hb).elim
  · cases e
    obtain ⟨D, rt, lk, hr, h2, h3⟩ := ring_at hT h
    obtain ⟨hi, h4⟩ := (h3 i b t).1 h1
    have h5 := (h2.tri h4).2.1
    have rE := (reroot_sd hr).1
    cases hw : (runWord side runs)[(⟨i,hi⟩ : Fin _)] with
    | false =>
      have h6 := h2.baseC ⟨i,hi⟩ hw
      rw [h5] at h6
      exact (disjoint_left.1 dj (sd_mem h6) hb).elim
    | true =>
      have h7 := ct_lt hw
      rw [h2.countT] at h7
      dsimp only at h7
      have h8 := base_place' (ord_word side runs) hi hw (by rw [ord_length]; exact h7)
      by_cases h0 : ct (runWord side runs) true i = 0
      · have h6 := h2.base0 ⟨i,hi⟩ hw h0
        rw [h5] at h6
        exact (h2.rtE true (by rw [← rE, ← h6]; exact hb)).elim
      · have h6 := h2.baseE ⟨i,hi⟩ hw h0
        rw [h5] at h6
        have hper := h2.per
        rw [← (reroot_sd hr).2.1] at hper
        obtain ⟨j, hj, h9, h10⟩ := ring_slot hT h hr hper k.pos (Nat.one_le_iff_ne_zero.2 h0) h7
        exact ⟨_, b, Nat.one_le_iff_ne_zero.2 h0, h7, h8 ▸ h1, j, hj, h9.trans h6, h10⟩

theorem ring_old {m : ℕ} (h1 : 1 ≤ m) (hm : m < runs.length) (b : Bool) : ∃ t, P1488.RingFlag T C side runs (basePos (ord side runs) m) b t ∧
    ((∃ u, tutteNext M (.inl t) = .inl u) ↔ b = true) ∧
    ∃ j < E.filling.1, sd E j = some (bs M t) ∧
      (side = .left ∧ j + 1 = m ∨ side = .right ∧ (m + 1 < runs.length ∧ j + runs.length = E.filling.1 + m + 1 ∨ m + 1 = runs.length ∧ j = 0)) := by
  obtain ⟨D, rt, lk, hr, h2, h3⟩ := ring_at hT h
  obtain ⟨hi, hw, hc⟩ := base_word' (ord_word side runs) m (by rw [ord_length]; exact hm)
  obtain ⟨t, ht⟩ := h2.inl (⟨_, hi⟩, b)
  have h6 := h2.baseE ⟨_, hi⟩ hw (by dsimp only; omega)
  rw [(h2.tri ht).2.1] at h6
  dsimp only at h6
  rw [hc] at h6
  have hper := h2.per
  rw [← (reroot_sd hr).2.1] at hper
  obtain ⟨j, hj, h9, h10⟩ := ring_slot hT h hr hper (step_facts hT h).1.pos h1 hm
  exact ⟨t, (h3 _ _ _).2 ⟨hi, ht⟩, by rw [(h2.tri ht).2.2]; exact ⟨fun h => h.trans hw, fun h => h.trans hw.symm⟩, j, hj, h9.trans h6, h10⟩

/-- The active edge of a ring step: inside of it is the ring triangle at the place 0, all other slots stay. -/
theorem ring_root (hr1 : 0 < runs.length) : (∀ s, sd T 0 = some s → ∃ b t, P1488.RingFlag T C side runs (basePos (ord side runs) 0) b t ∧ bs M t = tutteFlip M s) ∧
    ∀ j < T.filling.1, 1 ≤ j → ∀ s, sd T j = some s → s ∈ range E.dart := by
  obtain ⟨D, rt, lk, hr, h2, h3⟩ := ring_at hT h
  obtain ⟨hi, hw, hc⟩ := base_word' (ord_word side runs) 0 (by rw [ord_length]; exact hr1)
  refine ⟨fun s hs => ?_, fun j hj h1 s hs => ?_⟩
  · obtain ⟨t, ht⟩ := h2.inl (⟨_, hi⟩, true)
    have h6 := h2.base0 ⟨_, hi⟩ hw hc
    rw [(h2.tri ht).2.1] at h6
    refine ⟨true, t, (h3 _ _ _).2 ⟨hi, ht⟩, ?_⟩
    rw [h2.root.zero] at hs; cases hs
    rw [h6]; exact (h2.root.flip false).symm
  · have := h2.outer (j-1) (by omega)
    rw [show j - 1 + 1 = j by omega, hs] at this
    rw [(reroot_sd hr).1]; exact sd_mem this.symm
end One

theorem to_int {e : PassageCase} {P : ℝ} {z : ℤ} (h : (e.regime.exterior : ℝ)*P < (z:ℝ)) : ext e P < z := Int.floor_lt.2 h
theorem to_int_abs {e : PassageCase} {P : ℝ} {z : ℤ} (h : (e.regime.exterior : ℝ)*P < |(z:ℝ)|) : ext e P < |z| :=
  Int.floor_lt.2 (by push_cast; exact h)

section Stage
variable {W : Stage M} {e : PassageCase} {r P : ℝ}

/-- What is known of the aperture of a ring. -/
structure RingData (W : Stage M) (e : PassageCase) (P : ℝ) (l : List ℕ) (g : ℕ) : Prop where
  seam : W.trace.seam W.step (W.label e) = (l, g)
  lt : W.step < W.trace.steps.length
  room : (seamFar e P : ℤ) + 3 ≤ g
  room' : (g:ℤ) + seamFar e P + 3 ≤ l.length
  /-- slots of the next polygon which the ring has made -/
  new : ∀ t, Own (W.main.state W.step) (W.main.state (W.step+1)) t → bs M t ∈ range (W.main.state (W.step+1)).dart →
    ∃ m b, W.Seam e (basePos l m) b t ∧ m < l.length ∧ ∃ j < (W.main.state (W.step+1)).filling.1, sd (W.main.state (W.step+1)) j = some (bs M t) ∧
      (W.trace.height (W.step+1) - j = W.label e + g - m ∨ j = 0 ∧ (g:ℤ) + seamFar e P + 1 < m)
  old : ∀ m : ℕ, (g:ℤ) - seamFar e P - 1 ≤ m → (m:ℤ) ≤ g + seamFar e P + 1 → ∀ b, ∃ t, W.Seam e (basePos l m) b t ∧ ((∃ u, tutteNext M (.inl t) = .inl u) ↔ b = true) ∧
    ∃ j < (W.main.state (W.step+1)).filling.1, sd (W.main.state (W.step+1)) j = some (bs M t) ∧ W.trace.height (W.step+1) - j = W.label e + g - m
  own : ∀ i b t, W.Seam e i b t → Own (W.main.state W.step) (W.main.state (W.step+1)) t ∧ .inl t ∉ range W.used.dart
  inj : ∀ i b i' b' t, W.Seam e i b t → W.Seam e i' b' t → i = i' ∧ b = b'
  root : (∀ s, sd (W.main.state W.step) 0 = some s → ∃ b t, W.Seam e (basePos l 0) b t ∧ bs M t = tutteFlip M s) ∧
    ∀ j < (W.main.state W.step).filling.1, 1 ≤ j → ∀ s, sd (W.main.state W.step) j = some s → s ∈ range (W.main.state (W.step+1)).dart
  sm : ∀ i b t, W.Seam e i b t → W.Seam e i (!b) (S03.seam M t)

theorem ring_data (hk : W.Ok e r P) (hb : Big e r P) (hp : e.kind = .positive) : ∃ l g, RingData W e P l g := by
  have w := walkOf (hk.drawn 0)
  have ew : W.drawn 0 = W.main := rfl
  rw [ew] at w
  have ln : W.main.trace = W.trace := rfl
  rw [ln] at w
  obtain ⟨p1, p2, p3⟩ := hk.past hp
  have c1 := hk.cuts
  have hA : W.step < W.trace.steps.length := by omega
  have i1 := p3 (W.step+1) (by omega) p1
  have cl := hk.clear (W.step+1) (fun _ => ⟨by omega, p1⟩) (fun h => by rw [hp] at h; cases h)
  have en := hk.ends W.step (.inl rfl) hA.le
  have b1 := to_int cl.1
  have b2 := to_int cl.2
  have b3 := to_int_abs en.1
  have b4 := to_int_abs en.2
  have bg := hb.far
  have bn := hb.near
  have hh := w.hs _ hA
  have hf := w.fs _ hA
  have st := w.step _ hA
  have q0 := w.per _ hA.le
  have q1 := w.per _ (show W.step + 1 ≤ _ from hA)
  have gT := w.geo _ hA.le
  obtain ⟨x, hx, hx'⟩ := stp_some hA
  have hs := hk.slot
  unfold SegmentTrace.Inside at p2 i1
  have used : W.used = W.main.child W.step := rfl
  have hmap : W.trace.steps[W.step]?.map Prod.fst = some (stp W.trace W.step) := by rw [hx, hx']; rfl
  clear hx hx'
  generalize hg : stp W.trace W.step = g at *
  rcases g with ⟨_ | _, q⟩ | ⟨side, runs⟩
  · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
    exact (p2 ⟨by omega, by omega⟩).elim
  · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
    exact (p2 ⟨by omega, by omega⟩).elim
  · have sm : ∀ {i b t}, W.Seam e i b t ↔ P1488.RingFlag (W.main.state W.step) W.used side runs i b t := by
      intro i b t
      constructor
      · rintro ⟨-, side', runs', h1, h2⟩
        rw [hmap] at h1; cases h1; exact h2
      · exact fun h => ⟨hp, side, runs, hmap, h⟩
    obtain ⟨g, h1, h2, h3, h4⟩ : ∃ g : ℕ, W.trace.seam W.step (W.label e) = (ord side runs, g) ∧ (seamFar e P : ℤ) + 3 ≤ g ∧ (g:ℤ) + seamFar e P + 3 ≤ runs.length ∧
        (side = .left ∧ W.trace.height (W.step+1) + 1 = W.label e + g ∨
          side = .right ∧ W.trace.floor (W.step+1) + runs.length - 2 = W.label e + g) := by
      unfold SegmentTrace.seam
      rw [hmap]
      cases side
      · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
        refine ⟨_, rfl, ?_, ?_, .inl ⟨rfl, ?_⟩⟩
        all_goals
          have : W.trace.height W.step ≤ W.label e := by by_contra h; exact p2 ⟨by omega, by omega⟩
          rw [abs_of_nonneg (by omega)] at b3
          omega
      · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
        refine ⟨_, rfl, ?_, ?_, .inr ⟨rfl, ?_⟩⟩
        all_goals
          have : W.label e ≤ W.trace.floor W.step := by by_contra h; exact p2 ⟨by omega, by omega⟩
          rw [abs_of_nonpos (by omega)] at b4
          omega
    refine ⟨ord side runs, g, h1, hA, h2, by rw [ord_length]; exact h3, fun t h5 h6 => ?_, fun m h5 h6 b => ?_, fun i b t h5 => ?_, fun i b i' b' t h5 h6 => ?_, ?_, fun i b t h5 => ?_⟩
    · obtain ⟨m, b, a1, a2, a3, j, a4, a5, a6⟩ := ring_new gT st h5 h6
      refine ⟨m, b, sm.2 a3, by rw [ord_length]; exact a2, j, a4, a5, ?_⟩
      rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
      · rcases a6 with ⟨-, a6⟩ | ⟨a6, -⟩
        · left; omega
        · cases a6
      · rcases a6 with ⟨a6, -⟩ | ⟨-, a6 | a6⟩
        · cases a6
        · left; omega
        · right; omega
    · obtain ⟨t, a3, a7, j, a4, a5, a6⟩ := ring_old gT st (m := m) (by omega) (by omega) b
      refine ⟨t, sm.2 a3, a7, j, a4, a5, ?_⟩
      rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
      · rcases a6 with ⟨-, a6⟩ | ⟨a6, -⟩
        · omega
        · cases a6
      · rcases a6 with ⟨a6, -⟩ | ⟨-, a6 | a6⟩
        · cases a6
        · omega
        · omega
    · exact ring_own gT st (sm.1 h5)
    · exact ring_inj gT st (sm.1 h5) (sm.1 h6)
    · obtain ⟨z1, z2⟩ := ring_root gT st (by omega)
      refine ⟨fun s hs' => ?_, z2⟩
      obtain ⟨b, t, z3, z4⟩ := z1 s hs'
      exact ⟨b, t, sm.2 z3, z4⟩
    · refine sm.2 ?_
      obtain ⟨D, rt, lk, hr, a2, a3⟩ := ring_at gT st
      obtain ⟨hi, a4⟩ := (a3 _ _ _).1 (sm.1 h5)
      exact (a3 _ _ _).2 ⟨hi, (a2.tri a4).1⟩
end Stage

end CriticalFK.P1927
