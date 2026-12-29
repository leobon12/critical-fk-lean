import CriticalFK.P1927Reads
import CriticalFK.P1927Ring

/-! P1927: the near and the far set of the first stage: steps, slots by their labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

/-- A base which is used by a step lies in the exposed piece or in the child. -/
theorem base_piece {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) {q} (h1 : .inr q ∈ range T.dart)
    (h2 : .inr q ∉ range E.dart) : tutteSideTrace M (.inr q) ⊆ expo T C E ∪ C.cell := by
  obtain ⟨a, ha⟩ := h1
  rcases (step_facts hT h).1.cover a with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨t, ht⟩ | ht
  · rw [← ha, ← hc]; exact (trace_cell C c).trans subset_union_right
  · exact (h2 ⟨c, hc.trans ha⟩).elim
  · rw [ha] at ht; cases ht
  · rw [← ha, ht]; exact fun x hx => .inl (.inl (.inr hx))

theorem own_trace {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (hE : DiskGeometry E) (h : EmbeddedStep T g C E) {t : Flag n} (ht : Own T E t) :
    tutteSideTrace M (bs M t) ⊆ expo T C E ∪ C.cell :=
  base_trace (own_piece hT h ht) (own_piece hT h (own_seam hT hE ht))

section Pieces
variable {W : Stage M} {e : PassageCase} {r P : ℝ}

theorem far_step {x : ℕ} (h : x ∈ W.farSteps e r) : expo (W.main.state x) (W.main.child x) (W.main.state (x+1)) ∪ (W.main.child x).cell ⊆ W.far e r P := by
  refine union_subset (fun y hy => ?_) fun y hy => ?_
  · exact .inl (.inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨x, h, hy⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (mem_iUnion₂.2 ⟨x, h, hy⟩))))))

theorem far_mem {x : ℕ} (hx : x < W.trace.steps.length) (h : x < W.base - outerCut e r false ∨ W.base + outerCut e r true ≤ x) (hne : x ≠ W.step) : x ∈ W.farSteps e r :=
  ⟨h.imp_right fun h => ⟨h, hx⟩, hne⟩

theorem far_last (h : W.step ≠ W.trace.steps.length) : W.main.last.cell ⊆ W.far e r P := fun y hy =>
  .inl (.inl (.inl (.inl (.inr (by rw [ite_eq_right h]; exact hy)))))
theorem far_rim : closure W.disk.cellᶜ ⊆ W.far e r P := subset_union_right
theorem far_pinch : (W.main.state W.step).slotTrace 0 ∪ (W.main.state (W.step+1)).slotTrace 0 ⊆ W.far e r P := fun _ hy => .inl (.inl (.inl (.inr hy)))
theorem far_tail {y : ℕ} (h1 : helperOuterCut e r ≤ y) (h2 : y < W.run.steps.length) :
    expo (W.inner.state y) (W.inner.child y) (W.inner.state (y+1)) ∪ (W.inner.child y).cell ⊆ W.far e r P := by
  refine union_subset (fun z hz => ?_) fun z hz => ?_
  · exact .inl (.inr (.inl (.inl (mem_iUnion₂.2 ⟨y, ⟨h1, h2⟩, hz⟩))))
  · exact .inl (.inr (.inl (.inr (mem_iUnion₂.2 ⟨y, ⟨h1, h2⟩, hz⟩))))
theorem far_inner_last : W.inner.last.cell ⊆ W.far e r P := fun _ hz => .inl (.inr (.inr hz))

theorem near_step {x : ℕ} (h1 : W.base - innerCut e r ≤ x) (h2 : x < W.base + innerCut e r) :
    expo (W.main.state x) (W.main.child x) (W.main.state (x+1)) ∪ (W.main.child x).cell ⊆ W.near e r P := by
  refine union_subset (fun z hz => ?_) fun z hz => ?_
  · exact .inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨x, ⟨h1, h2⟩, hz⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr (mem_iUnion₂.2 ⟨x, ⟨h1, h2⟩, hz⟩)))))
theorem near_inner {y : ℕ} (h1 : y < helperInner e r) :
    expo (W.inner.state y) (W.inner.child y) (W.inner.state (y+1)) ∪ (W.inner.child y).cell ⊆ W.near e r P := by
  refine union_subset (fun z hz => ?_) fun z hz => ?_
  · exact .inl (.inr (.inl (mem_iUnion₂.2 ⟨y, h1, hz⟩)))
  · exact .inl (.inr (.inr (mem_iUnion₂.2 ⟨y, h1, hz⟩)))

theorem band_real {P : ℝ} (hb : Big e r P) {z : ℤ} (h : |z| ≤ 2 * (osc e P + dsp e P)) : |(z:ℝ)| ≤ 2 * ((e.regime.v:ℝ)*P) := by
  have h1 : ((|z| : ℤ) : ℝ) ≤ ((2 * (osc e P + dsp e P) : ℤ) : ℝ) := by exact_mod_cast h
  have h2 : (osc e P : ℝ) ≤ (e.regime.v : ℝ)/5*P := Int.floor_le _
  have h3 : (dsp e P : ℝ) ≤ (e.regime.v : ℝ)/10*P := Int.floor_le _
  have h4 := hb.v0
  push_cast at h1
  linarith

/-- Slots of the two polygons at the inner cuts, near the tip labels. -/
theorem near_band (hk : W.Ok e r P) (hb : Big e r P) {x : ℕ} (hx : x = W.base - innerCut e r ∨ x = W.base + innerCut e r) {k : ℕ} (hk2 : k < (W.main.state x).filling.1)
    (h : |W.trace.height x - k - W.trace.height W.base| ≤ 2 * (osc e P + dsp e P) ∨ |W.trace.height x - k - W.trace.floor W.base| ≤ 2 * (osc e P + dsp e P)) :
    (W.main.state x).slotTrace k ⊆ W.near e r P := by
  have h1 := hb.inner
  have c := hk.cuts
  have h2 := hb.io₁
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rcases hx with rfl | rfl
    · exact fun z hz => near_step (e := e) (r := r) le_rfl (by omega) (.inl (.inl (.inr hz)))
    · refine fun z hz => near_step (e := e) (r := r) (x := W.base + innerCut e r - 1) (by omega) (by omega) (.inl (.inr ?_))
      rwa [show W.base + innerCut e r - 1 + 1 = W.base + innerCut e r by omega]
  · intro z hz
    have : z ∈ W.main.frontier x (W.main.tipBand W.base (2*((e.regime.v:ℝ)*P))) :=
      mem_iUnion₂.2 ⟨k, ⟨h0, hk2, .inl (h.imp (band_real hb) (band_real hb))⟩, hz⟩
    rcases hx with rfl | rfl
    · exact .inl (.inl (.inl (.inr (.inl this))))
    · exact .inl (.inl (.inl (.inr (.inr this))))

theorem near_band_inner (hb : Big e r P) {y : ℕ} (hx : y = 0 ∨ y = helperInner e r) {k : ℕ} (hk2 : k < (W.inner.state y).filling.1)
    (h : |W.run.height y - k - W.run.height 0| ≤ 2 * (osc e P + dsp e P) ∨ |W.run.height y - k - W.run.floor 0| ≤ 2 * (osc e P + dsp e P)) :
    (W.inner.state y).slotTrace k ⊆ W.near e r P := by
  have h1 := hb.helper
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rcases hx with rfl | rfl
    · exact fun z hz => near_inner (e := e) (r := r) (by omega) (.inl (.inl (.inr hz)))
    · refine fun z hz => near_inner (e := e) (r := r) (y := helperInner e r - 1) (by omega) (.inl (.inr ?_))
      rwa [show helperInner e r - 1 + 1 = helperInner e r by omega]
  · intro z hz
    have : z ∈ W.inner.frontier y (W.inner.tipBand 0 (2*((e.regime.v:ℝ)*P))) :=
      mem_iUnion₂.2 ⟨k, ⟨h0, hk2, .inl (h.imp (band_real hb) (band_real hb))⟩, hz⟩
    rcases hx with rfl | rfl
    · exact .inr (.inl this)
    · exact .inr (.inr this)

theorem far_real {P : ℝ} {z : ℤ} (h : (seamFar e P : ℤ) + 1 ≤ |z|) : (e.regime.D:ℝ)*P ≤ |(z:ℝ)| := by
  have h1 := Nat.lt_floor_add_one ((e.regime.D:ℝ)*P)
  have h2 : (((seamFar e P : ℤ) + 1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  unfold seamFar at h2
  linarith

theorem near_real {P : ℝ} {z : ℤ} (h0 : 0 < (e.regime.v:ℝ)*P) (h : |z| ≤ (seamNear e P : ℤ) - 1) : |(z:ℝ)| ≤ (e.regime.v:ℝ)*P := by
  have h1 := Nat.ceil_lt_add_one h0.le
  have h2 : ((|z| : ℤ) : ℝ) ≤ (((seamNear e P : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  unfold seamNear at h2
  linarith

/-- Slots of the polygon after a ring. -/
theorem ring_far (hp : e.kind = .positive) {j : ℕ} (hj : j < (W.main.state (W.step+1)).filling.1)
    (h : j = 0 ∨ W.trace.height (W.step+1) - j < W.label e - seamFar e P ∨ W.label e + seamFar e P ≤ W.trace.height (W.step+1) - j) :
    (W.main.state (W.step+1)).slotTrace j ⊆ W.far e r P := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact fun z hz => far_pinch (.inr hz)
  · intro z hz
    refine .inl (.inl (.inr (.inr ?_)))
    rw [ite_eq_left hp]
    refine mem_iUnion₂.2 ⟨j, ⟨h0, hj, ?_⟩, hz⟩
    rcases h with h | h | h
    · omega
    · refine .inl (far_real (z := W.trace.height (W.step+1) - j - W.label e) ?_)
      rw [abs_of_neg (by omega)]; omega
    · refine .inr (far_real (z := W.trace.height (W.step+1) - j + 1 - W.label e) ?_)
      rw [abs_of_nonneg (by omega)]; omega

theorem ring_near (hb : Big e r P) (hp : e.kind = .positive) {j : ℕ} (h0 : 1 ≤ j) (hj : j < (W.main.state (W.step+1)).filling.1)
    (h : W.label e - seamNear e P ≤ W.trace.height (W.step+1) - j ∧ W.trace.height (W.step+1) - j < W.label e + seamNear e P) :
    (W.main.state (W.step+1)).slotTrace j ⊆ W.near e r P := by
  intro z hz
  refine .inl (.inl (.inr (.inr ?_)))
  rw [ite_eq_left hp]
  refine mem_iUnion₂.2 ⟨j, ⟨h0, hj, ?_⟩, hz⟩
  have h1 := hb.v0
  have h2 := hb.small
  have h3 := hb.osc0
  have h4 := hb.dsp0
  by_cases h5 : W.trace.height (W.step+1) - j = W.label e - seamNear e P
  · refine .inr (near_real (z := W.trace.height (W.step+1) - j + 1 - W.label e) h1 ?_)
    rw [abs_le]; omega
  · refine .inl (near_real (z := W.trace.height (W.step+1) - j - W.label e) h1 ?_)
    rw [abs_le]; omega

/-- Slots of the disk in use far from the label. -/
theorem used_far (hb : Big e r P) {m : ℕ} (hm : m < W.used.filling.1) (h1 : (seamFar e P : ℤ) + 1 ≤ |(m:ℤ) - W.slot|) (h2 : (seamFar e P : ℤ) + 1 ≤ W.slot)
    (h3 : (W.slot : ℤ) + seamFar e P + 1 ≤ W.used.filling.1) : W.used.slotTrace m ⊆ W.far e r P := by
  intro z hz
  refine .inl (.inl (.inr (.inl ?_)))
  refine mem_iUnion₂.2 ⟨m, ⟨hm, ?_⟩, hz⟩
  have key : ∀ j : ℕ, seamFar e P + 1 ≤ j → ((e.regime.D:ℝ) - e.regime.v)*P ≤ (j:ℝ) := fun j hj => by
    have h4 := far_real (e := e) (P := P) (z := (j:ℤ)) (by rw [abs_of_nonneg (by omega)]; omega)
    have h5 := hb.v0
    rw [abs_of_nonneg (by positivity)] at h4
    push_cast at h4
    linarith
  refine key _ ?_
  rw [Nat.mod_eq_of_lt (show W.slot < W.used.filling.1 by omega), le_min_iff]
  rcases le_abs'.1 h1 with h4 | h4
  · constructor
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show W.slot + (W.used.filling.1 - m) = (W.slot - m) + W.used.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · constructor
    · rw [show m + (W.used.filling.1 - W.slot) = (m - W.slot) + W.used.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
end Pieces

section Slots
variable {W : Stage M} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P)
include hk

/-- Everything after the far steps. -/
theorem state_far {b : ℕ} (hA : W.step < W.trace.steps.length) (h1 : W.base + outerCut e r true ≤ b) (h2 : b ≤ W.trace.steps.length) (h3 : W.step < b) :
    (W.main.state b).cell ⊆ W.far e r P := by
  induction h2 using Nat.decreasingInduction with
  | self => rw [← last_state hk]; exact far_last hA.ne
  | of_succ b hb ih =>
    have e : (W.main.state b).cell = expo (W.main.state b) (W.main.child b) (W.main.state (b+1)) ∪ (W.main.child b).cell ∪ (W.main.state (b+1)).cell := (hk.drawn 0).2.2.2.1 b hb
    rw [e]
    exact union_subset (far_step (far_mem hb (.inr h1) (by omega))) (ih (by omega) (by omega))

theorem inner_far {b : ℕ} (h1 : helperOuterCut e r ≤ b) (h2 : b ≤ W.run.steps.length) : (W.inner.state b).cell ⊆ W.far e r P := by
  induction h2 using Nat.decreasingInduction with
  | self => rw [← last_inner hk]; exact far_inner_last
  | of_succ b hb ih =>
    have e : (W.inner.state b).cell = expo (W.inner.state b) (W.inner.child b) (W.inner.state (b+1)) ∪ (W.inner.child b).cell ∪ (W.inner.state (b+1)).cell := (hk.drawn 2).2.2.2.1 b hb
    rw [e]
    exact union_subset (far_tail h1 hb) (ih (by omega))

/-- Slots before the outer cut (for a ring: not after the ring) are far. -/
theorem far_before {x j : ℕ} {s} (hx : x ≤ W.base - outerCut e r false) (hA : x ≤ W.step) (hj : j < (W.main.state x).filling.1) (hs : sd (W.main.state x) j = some s) :
    tutteSideTrace M s ⊆ W.far e r P := by
  have w := mainW hk
  have c := hk.cuts
  rcases w.prov (Nat.zero_le x) (by omega) hj hs with ⟨y, -, h1, t, rfl, h2⟩ | ⟨i, h1, h2, -⟩
  · exact (own_trace (w.geo y (by omega)) (w.geo (y+1) (by omega)) (w.step y (by omega)) h2).trans (far_step (far_mem (by omega) (.inl (by omega)) (by omega)))
  · rw [main0 hk] at h1 h2
    rw [← sd_trace h2]
    exact (rim_closure hk.geo h1).trans far_rim

variable (hb : Big e r P)
include hb

/-- Between the ring and the outer cut: slots outside of the window are far. -/
theorem far_ring (hp : e.kind = .positive) {x j : ℕ} {s} (h1 : W.step < x) (hx : x ≤ W.base - outerCut e r false) (hj : j < (W.main.state x).filling.1)
    (hs : sd (W.main.state x) j = some s) (hL : W.trace.height x - j < W.label e - seamFar e P ∨ W.label e + seamFar e P ≤ W.trace.height x - j) :
    tutteSideTrace M s ⊆ W.far e r P := by
  have w := mainW hk
  have c := hk.cuts
  have cl := hk.clear x (fun _ => ⟨h1, hx⟩) (fun h => by rw [hp] at h; cases h)
  have b1 := to_int cl.1
  have b2 := to_int cl.2
  have bg := hb.far
  rcases w.prov (show W.step + 1 ≤ x from h1) (by omega) hj hs with ⟨y, h2, h3, t, rfl, h4⟩ | ⟨i, h2, h3, h4⟩
  · exact (own_trace (w.geo y (by omega)) (w.geo (y+1) (by omega)) (w.step y (by omega)) h4).trans (far_step (far_mem (by omega) (.inl (by omega)) (by omega)))
  · rw [← sd_trace h3]
    refine ring_far hp h2 ?_
    rcases h4 with ⟨rfl, rfl⟩ | ⟨-, h5, h6, h7⟩
    · exact .inr hL
    · rcases Nat.eq_zero_or_pos j with rfl | h8
      · have := h7 rfl; omega
      · have := h6 h8; omega

/-- After the outer cut, before a loss: slots outside of the window are far. -/
theorem far_loss (hp : e.kind = .negative) {x : ℕ} (h1 : W.base + outerCut e r true ≤ x) (hx : x ≤ W.step) {j : ℕ} {s} (hj : j < (W.main.state x).filling.1)
    (hs : sd (W.main.state x) j = some s) (hL : W.trace.height x - j < W.label e - seamFar e P - 1 ∨ W.label e + seamFar e P ≤ W.trace.height x - j) :
    tutteSideTrace M s ⊆ W.far e r P := by
  have w := mainW hk
  have D := used_data hk hb hp
  have dl := D.left
  have dr := D.right
  have dle := D.le
  induction hx using Nat.decreasingInduction generalizing j s with
  | self =>
    rcases D.back j hj s hs with ⟨m, h2, h3, h4⟩ | ⟨h2, h3 | h3⟩
    · rw [← sd_trace h3]
      refine used_far hb h2 ?_ (by omega) (by omega)
      rw [le_abs']; omega
    · obtain ⟨a, rfl⟩ := h3
      exact (trace_cell _ a).trans (state_far hk h2 (by omega) h2 (by omega))
    · rw [h3]; exact fun z hz => far_pinch (.inl hz)
  | of_succ x hx ih =>
    have hW : x < W.trace.steps.length := by omega
    have g := w.geo x hW.le
    have gE := w.geo (x+1) hW
    obtain ⟨q, rfl⟩ := sd_inr g hs
    have fs : x ∈ W.farSteps e r := far_mem hW (.inr h1) (by omega)
    by_cases hq : .inr q ∈ range (W.main.state (x+1)).dart
    · rcases behind_last gE hq with ⟨t, h2, h3⟩ | ⟨i, hi, h2⟩
      · exact (out_slot g (h2 ▸ hs) (w.nest (Nat.le_succ x) hW h3)).elim
      · rcases slot_from g (w.step x hW) hi h2 with ⟨⟨t, h3, h4⟩, -⟩ | ⟨i', h3, h4, h5, h6⟩
        · exact (out_slot g (h3 ▸ hs) h4.1).elim
        · cases sd_inj g hj h4 hs h5
          have e1 := w.hs x hW
          rcases h6 with h6 | ⟨rfl, -⟩
          · exact ih (by omega) hi h2 (by omega)
          · rw [← sd_trace h2]
            exact fun z hz => far_step fs (.inl (.inr hz))
    · exact (base_piece g (w.step x hW) (sd_mem hs) hq).trans (far_step fs)
end Slots

end CriticalFK.P1927
