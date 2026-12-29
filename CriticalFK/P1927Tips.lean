import CriticalFK.P1927Match
import CriticalFK.P1927Repair

/-! P1927: the tips of the two main explorations, the gap steps and the far steps; the repaired `P1488.GapBlocks`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem tip_origin {T : EmbeddedDisk M} {s} (h : sd T 0 = some s) : T.tip = sideOrigin M s := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact tip_eq_origin T hb

theorem base_pt {t : Flag n} {x} (hx : x ∈ tutteSideTrace M (bs M t)) :
    ∃ u p, bs M u = bs M t ∧ barycentric p (bi M u) = 0 ∧ x = flagInclusion M.1.val u p := by
  rw [base_sides] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨t, p, rfl, hp, rfl⟩
  · refine ⟨seam M t, p, congrArg Sum.inr (P70.triangleOf_seam M t), ?_, rfl⟩
    rw [bi_seam]; exact hp

/-- Related triangles have related first vertices. -/
theorem origin_pair {s : TutteSide M} {s' : TutteSide M'} (h : TR (RelS W W' e r P) s s') :
    P1492.Pair (M := M) (M' := M') (Rel W W' e r P) (sideOrigin M s) (sideOrigin M' s') := by
  obtain ⟨t, t', h1, rfl, rfl⟩ := h
  have key : RelS W W' e r P (triangleFlag M (triangleOf M t)) (triangleFlag M' (triangleOf M' t')) := by
    have hs := h1.2.2
    have e : P70.firstFlag M t ↔ P70.firstFlag M' t' := by
      have h2 := hs.1
      have h3 := hs.2
      unfold P84.Occ at h3
      unfold P70.firstFlag
      rw [h2]; simp only [h3]
    by_cases hf : P70.firstFlag M t
    · rw [P70.triangleFlag_of_first M t hf, P70.triangleFlag_of_first M' t' (e.1 hf)]; exact h1
    · rw [P70.triangleFlag_of_second M t hf, P70.triangleFlag_of_second M' t' fun h => hf (e.2 h)]; exact h1.sm
  refine ⟨_, _, _, key.2.1, rfl, ?_⟩
  change flagInclusion M'.1.val (seam M' (triangleFlag M' (triangleOf M' t'))) (triangleCorner (if (triangleFlag M' (triangleOf M' t')).2 then 2 else 0)) = _
  rw [key.2.2.1]

section Sets
variable (hb : Big e r P) (tw : Twins W W' e r P R) {A B : Set (FlagSphere M.1.val)}

theorem near_side (h : A ⊆ B) {s'} (hq : ∃ q, s' = .inr q) (hc : tutteSideTrace M' s' ⊆ W'.disk.cell) (hcl : Cls A (RelS W W' e r P) (W'.Gap e r P) s')
    (hb : Big e r P) (tw : Twins W W' e r P R) :
    tutteSideTrace M' s' ⊆ SideSet W.disk W'.disk B (Rel W W' e r P) (W'.Gap e r P) := by
  obtain ⟨q, rfl⟩ := hq
  have hb' : bs M' (triangleFlag M' q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M' q)
  intro x hx
  refine ⟨hc hx, ?_⟩
  rw [← hb'] at hx
  obtain ⟨u, p, h1, h2, rfl⟩ := base_pt hx
  rw [← hb', ← h1] at hcl
  refine ⟨u, p, rfl, (cls_near tw hb hcl).imp_right fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, subset_starHull _ _ (h (h5 (on_base ?_)))⟩⟩
  rw [bi_sim h4]; exact h2

theorem far_side (h : A ⊆ B) {s'} (hq : ∃ q, s' = .inr q) (hc : tutteSideTrace M' s' ⊆ W'.disk.cell) (hcl : Cls A (RelS W W' e r P) (OutS W W' e r P) s') :
    tutteSideTrace M' s' ⊆ SideSet W.disk W'.disk B (Rel W W' e r P) (Out W W' e r P) := by
  obtain ⟨q, rfl⟩ := hq
  have hb' : bs M' (triangleFlag M' q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M' q)
  intro x hx
  refine ⟨hc hx, ?_⟩
  rw [← hb'] at hx
  obtain ⟨u, p, h1, h2, rfl⟩ := base_pt hx
  rw [← hb', ← h1] at hcl
  refine ⟨u, p, rfl, (cls_far hcl).imp_right fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, subset_starHull _ _ (h (h5 (on_base ?_)))⟩⟩
  rw [bi_sim h4]; exact h2

theorem flag_in {G : Flag n' → Prop} {t' : Flag n'} (h : G t') (hc : t' ∈ W'.disk.flags) : range (flagInclusion M'.1.val t') ⊆ SideSet W.disk W'.disk B (Rel W W' e r P) G := by
  rintro _ ⟨p, rfl⟩
  exact ⟨flag_cell hc ⟨p, rfl⟩, t', p, rfl, .inl h⟩
end Sets

variable (hb : Big e r P) {tw : Twins W W' e r P R} {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S)

theorem state_cell (hk : W.Ok e r P) {x : ℕ} (hx : x ≤ W.trace.steps.length) {s} (h : s ∈ range (W.main.state x).dart) : tutteSideTrace M s ⊆ W.disk.cell := by
  have := (mainW hk).nest (Nat.zero_le x) hx h
  rw [main0 hk] at this
  obtain ⟨a, rfl⟩ := this
  exact trace_cell _ a

include hb H

/-- Tips with a common label. -/
theorem same_tip {x x' : ℕ} (hx : x ≤ W.trace.steps.length) (hx' : x' ≤ W'.trace.steps.length) (h0 : 0 < (W.main.state x).filling.1) (h0' : 0 < (W'.main.state x').filling.1)
    (hv : ∀ s s', sd (W.main.state x) 0 = some s → sd (W'.main.state x') 0 = some s' → V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s') :
    Same W W' e r P (W.main.state x).tip (W'.main.state x').tip := by
  obtain ⟨s, hs⟩ := sd_exists (W.main.state x) h0
  obtain ⟨s', hs'⟩ := sd_exists (W'.main.state x') h0'
  have g' := (mainW tw.ok').geo x' hx'
  have hc := state_cell tw.ok' hx' (sd_mem hs')
  rw [tip_origin hs, tip_origin hs']
  rcases hv s s' hs hs' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (origin_pair h)
  · exact .inr (.inl ⟨subset_starHull _ _ (h1 (sideOrigin_mem_trace M _)), near_side (subset_fat _ _) (sd_inr g' hs') hc h2 hb tw (sideOrigin_mem_trace M' _)⟩)
  · exact .inr (.inr ⟨subset_starHull _ _ (h1 (sideOrigin_mem_trace M _)), far_side (subset_starHull _ _) (sd_inr g' hs') hc h2 (sideOrigin_mem_trace M' _)⟩)

/-- The active edge during the gap. -/
theorem gap_zero {x : ℕ} (h1 : W'.base - innerCut e r ≤ x) (h2 : x ≤ W'.base + innerCut e r) : 0 < (W'.main.state x).filling.1 ∧
    ∀ s', sd (W'.main.state x) 0 = some s' → Cls (W.near e r P) (RelS W W' e r P) (W'.Gap e r P) s' := by
  have c := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have sep := H.sep
  have sep' := H.sep'
  have b := H.band
  have q := H.low' x (by omega) (by omega)
  have p := (mainW tw.ok').per x (by omega)
  have pos : 0 < (W'.main.state x).filling.1 := by omega
  refine ⟨pos, fun s' hs => ?_⟩
  rcases H.gapState (x := x) (by omega) (by omega) pos hs with h | h
  · exact h
  · omega

theorem gap_tip {x x' : ℕ} (h1 : W.base - innerCut e r ≤ x) (h2 : x < W.base + innerCut e r) (h1' : W'.base - innerCut e r ≤ x') (h2' : x' ≤ W'.base + innerCut e r) :
    Same W W' e r P (W.main.state x).tip (W'.main.state x').tip := by
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  obtain ⟨pos, cl⟩ := gap_zero hb H h1' h2'
  have h0 := (step_facts ((mainW tw.ok).geo x (by omega)) ((mainW tw.ok).step x (by omega))).1.pos
  refine same_tip hb H (by omega) (by omega) h0 pos fun s s' hs hs' => .inr (.inl ⟨?_, cl s' hs'⟩)
  rw [← sd_trace hs]
  exact fun z hz => near_step h1 h2 (.inl (.inl (.inr hz)))

/-- The active edge before the first and after the second outer cut. -/
theorem far_zero {x : ℕ} (hx : x ≤ W'.trace.steps.length) (h : x ≤ W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ x) (h0 : 0 < (W'.main.state x).filling.1) {s'}
    (hs : sd (W'.main.state x) 0 = some s') : Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have bg := hb.far
  have bn := hb.near
  have c := tw.ok'.cuts
  rcases tw.ok'.kind with hp | hp
  · obtain ⟨p, -⟩ := tw.ok'.past hp
    rcases h with h | h
    · rcases lt_or_ge W'.step x with h5 | h5
      · have cl := tw.ok'.clear x (fun _ => ⟨h5, h⟩) (fun h => by rw [hp] at h; cases h)
        have b1 := to_int cl.1
        exact .inl (out_after_ring tw.ok' hb hp h5 h h0 hs (by omega))
      · exact .inl (out_before tw.ok' hb h h5 h0 hs)
    · exact after_ring hb H hp h hx h0 hs
  · obtain ⟨p, p', -⟩ := tw.ok'.future hp
    rcases h with h | h
    · exact .inl (out_before tw.ok' hb h (by omega) h0 hs)
    · rcases lt_or_ge W'.step x with h5 | h5
      · exact after_loss hb H hp h5 hx h0 hs
      · have cl := tw.ok'.clear x (fun h => by rw [hp] at h; cases h) (fun _ => ⟨h, h5⟩)
        have b1 := to_int cl.1
        exact before_loss hb H hp h h5 h0 hs (by omega)

theorem tips_match : TipsMatch W W' e r P := by
  have w := mainW tw.ok
  have w' := mainW tw.ok'
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have i0 := hb.inner
  have sep := H.sep
  have sep' := H.sep'
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun u hu hu2 => ?_⟩
  · rcases le_or_gt i (innerCut e r) with h | h
    · exact gap_tip hb H (by omega) (by omega) (by omega) (by omega)
    · have st := H.state₁ (i := outerCut e r false - i) (by omega)
      have v := H.v₁ (outerCut e r false - i) (by omega)
      rw [show W.base - outerCut e r false + (outerCut e r false - i) = W.base - i by omega, show W'.base - outerCut e r false + (outerCut e r false - i) = W'.base - i by omega] at st v
      have pos : 0 < (W.main.state (W.base - i)).filling.1 := by omega
      have pos' : 0 < (W'.main.state (W'.base - i)).filling.1 := by omega
      exact same_tip hb H (by omega) (by omega) pos pos' fun s s' hs hs' => v _ s s' ⟨0, 0, pos, pos', hs, hs', rfl, by omega⟩
  · rcases lt_or_ge i (innerCut e r) with h | h
    · exact gap_tip hb H (by omega) (by omega) (by omega) (by omega)
    · have st := H.state₂ (i := i - innerCut e r) (by omega)
      have v := H.v₂ (i - innerCut e r) (by omega)
      rw [show W.base - outerCut e r false + (outerCut e r false - innerCut e r) + 2*innerCut e r + (i - innerCut e r) = W.base + i by omega,
        show W'.base - outerCut e r false + (outerCut e r false - innerCut e r) + 2*innerCut e r + (i - innerCut e r) = W'.base + i by omega] at st v
      have pos : 0 < (W.main.state (W.base + i)).filling.1 := by omega
      have pos' : 0 < (W'.main.state (W'.base + i)).filling.1 := by omega
      exact same_tip hb H (by omega) (by omega) pos pos' fun s s' hs hs' => v _ s s' ⟨0, 0, pos, pos', hs, hs', rfl, by omega⟩
  · obtain ⟨h1, h2⟩ := hj
    have hl : j < W'.trace.steps.length := by omega
    have g := w'.geo j hl.le
    have g1 := w'.geo (j+1) hl
    have zero : ∀ x, W'.base - innerCut e r ≤ x → x ≤ W'.base + innerCut e r → (W'.main.state x).slotTrace 0 ⊆ NSide W W' e r P := fun x h3 h4 => by
      obtain ⟨pos, cl⟩ := gap_zero hb H h3 h4
      obtain ⟨s', hs⟩ := sd_exists (W'.main.state x) pos
      rw [sd_trace hs]
      exact near_side (subset_fat _ _) (sd_inr (w'.geo x (by omega)) hs) (state_cell tw.ok' (by omega) (sd_mem hs)) (cl s' hs) hb tw
    rintro z ⟨(hz | hz) | hz, -⟩
    · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
      have h3 := (inl_flags g).1 ht.1
      refine flag_in (G := W'.Gap e r P) (own_gap tw.ok' hb h1 h2 ⟨h3, fun h => ht.2 (.inr ((inl_flags g1).2 h))⟩) ?_ hz
      have := w'.nest (Nat.zero_le j) hl.le h3
      rw [main0 tw.ok'] at this
      exact (inl_flags tw.ok'.geo).2 this
    · exact zero j h1 h2.le hz
    · exact zero (j+1) (by omega) h2 hz
  · obtain ⟨h1, hne⟩ := hu
    have h1 : u < W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ u := h1.imp_right And.left
    have g := w'.geo u hu2.le
    have g1 := w'.geo (u+1) hu2
    have sf := (step_facts g (w'.step u hu2)).1
    have zero : ∀ x, x ≤ W'.trace.steps.length → (x ≤ W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ x) → 0 < (W'.main.state x).filling.1 →
        (W'.main.state x).slotTrace 0 ⊆ FSide W W' e r P := fun x h3 h4 pos => by
      obtain ⟨s', hs⟩ := sd_exists (W'.main.state x) pos
      rw [sd_trace hs]
      exact far_side (subset_starHull _ _) (sd_inr (w'.geo x h3) hs) (state_cell tw.ok' h3 (sd_mem hs)) (far_zero hb H h3 h4 pos hs)
    have flg : ∀ {t}, .inl t ∈ range (W'.main.state u).dart → .inl t ∉ range (W'.main.state (u+1)).dart → range (flagInclusion M'.1.val t) ⊆ FSide W W' e r P := fun {t} h3 h4 => by
      refine flag_in (G := Out W W' e r P) (outs_main tw.ok' hb hu2 hne h1 ⟨h3, h4⟩).1 ?_
      have := w'.nest (Nat.zero_le u) hu2.le h3
      rw [main0 tw.ok'] at this
      exact (inl_flags tw.ok'.geo).2 this
    rintro z ⟨(hz | hz) | hz, -⟩
    · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
      exact flg ((inl_flags g).1 ht.1) (fun h => ht.2 (.inr ((inl_flags g1).2 h))) hz
    · exact zero u hu2.le (by omega) sf.pos hz
    · rcases Nat.eq_zero_or_pos (W'.main.state (u+1)).filling.1 with h0 | h0
      · -- the last polygon is a point: it lies on a flag or an edge which this step uses
        have no : ∀ a : DiskDart (W'.main.state (u+1)).filling.2, False := fun a => by have := pos_of_dart a; omega
        rcases sf.subE (slotTrace_cell _ 0 hz) with (hz | hz) | hz
        · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
          exact flg ((inl_flags g).1 ht) (fun ⟨a, _⟩ => no a) hz
        · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
          rcases hs : (W'.main.state u).dart a with t | q
          · rw [hs] at hz
            obtain ⟨p, -, rfl⟩ := hz
            exact flg ⟨a, hs⟩ (fun ⟨a, _⟩ => no a) ⟨p, rfl⟩
          · rw [hs] at hz
            exact far_side (subset_starHull _ _) ⟨q, rfl⟩ (state_cell tw.ok' hu2.le ⟨a, hs⟩) (side_far hb H hu2 hne h1 ⟨a, hs⟩ fun ⟨a, _⟩ => no a) hz
        · have := sf.pos; have := hz.1; omega
      · exact zero (u+1) hu2 (by omega) h0 hz

omit hb H in
/-- **`P1488.GapBlocks` with the missing hypothesis that the near and the far set of the first stage are disjoint.** -/
theorem GapBlocks_of : CriticalFK.P1927.GapBlocks := by
  intro e d he _
  obtain ⟨L, hL⟩ := big_large he.1
  refine ⟨L, fun r P hr hP n n' M M' W W' R tw ap => ?_⟩
  have hb := hL r P hr hP
  obtain ⟨S, H, hS⟩ := main_duo hb tw ap
  have hs : 0 ≤ (e.regime.separation : ℝ)*P := by
    obtain ⟨-, -, -, -, h5, h6, -, h8, -⟩ := he.1
    have : (0:ℚ) ≤ e.regime.separation := by linarith
    exact mul_nonneg (by exact_mod_cast this) hb.P0.le
  exact ⟨match_off hb H hS hs, tips_match hb H⟩

end CriticalFK.P1927
