import CriticalFK.P2129Count
import CriticalFK.P2129Ends
import CriticalFK.P1649Loc

/-! P2129: the clauses `portOne`, `portInj`, `slotOne`, `slotDown`, `slotBase`, `consumers` and `meet` of `P2051.Facts`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 S08 P1856 P2051 P872 P873 P2045 P2138 P1649
open P865 (Adm request_eq isRing)

/-- Different labels, each with its position. -/
def Listed (L : List (ℕ × ℕ)) : Prop := ∃ l : List ℕ, l.Nodup ∧ ∀ v p, (v,p) ∈ L → l[p]? = some v

theorem listed_nil : Listed [] := ⟨[], List.nodup_nil, by simp⟩

theorem listed_zip {l : List ℕ} (h : l.Nodup) : Listed l.zipIdx := ⟨l, h, fun _ _ h => List.mem_zipIdx_iff_getElem?.1 h⟩

theorem listed_side {b : SlotFrame} (hb : b.Valid) (s : F14.Side) : Listed (sideLabels b s) :=
  listed_zip (List.nodup_cons.2 ⟨fun h => by
    obtain ⟨i, h1⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h)
    exact active_side hb h1 rfl, List.nodup_reverse.2 (nodup_side hb s)⟩)

theorem Listed.sub {L L' : List (ℕ × ℕ)} (h : Listed L) (h' : ∀ e ∈ L', e ∈ L) : Listed L' := by
  obtain ⟨l, h1, h2⟩ := h; exact ⟨l, h1, fun v p hv => h2 v p (h' _ hv)⟩

theorem Listed.one {L : List (ℕ × ℕ)} (h : Listed L) {v v' p} (h1 : (v,p) ∈ L) (h2 : (v',p) ∈ L) : v = v' := by
  obtain ⟨l, -, g⟩ := h; exact Option.some.inj ((g _ _ h1).symm.trans (g _ _ h2))

theorem Listed.inj {L : List (ℕ × ℕ)} (h : Listed L) {v p p'} (h1 : (v,p) ∈ L) (h2 : (v,p') ∈ L) : p = p' := by
  obtain ⟨l, h0, g⟩ := h; exact same_place h0 (g _ _ h1) (g _ _ h2)

theorem listed_interface {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} (H : P1343.Tidy r) (lo hi : ℕ) (o : Bool) : Listed (r.interface lo hi o) := by
  rw [P1648.interface_zip]; exact listed_zip (P1343.slots_nodup H lo hi o)

theorem listed_two {A B : List (ℕ × ℕ)} (hA : Listed A) (hB : Listed B) (y : ℕ) : Listed (([A,B][y]?).getD []) := by
  match y with
  | 0 => exact hA
  | 1 => exact hB
  | y + 2 => exact listed_nil

theorem central_tidy' (x : PalmSample) : P1343.Tidy (centralPanel x) := by
  by_cases h : ∃ pair, embeddedCut (markedLoop x) = some pair
  · obtain ⟨pair, hp⟩ := h; exact (P1343.central_tidy hp).1
  · have : (centralPanel x).length = 0 := by
      by_contra h0
      apply h
      unfold centralPanel at h0
      unfold embeddedCut
      dsimp only at h0 ⊢
      cases hq : selectedCut (markedLoop x) (palmBlue x) (palmRed x) with
      | none => erw [hq] at h0; exact absurd rfl h0
      | some c =>
        erw [hq] at h0 ⊢
        simp only [bind, Option.bind] at h0 ⊢
        split
        · exact ⟨_, rfl⟩
        · next h' => erw [dite_eq_right h'] at h0; exact absurd rfl h0
    exact ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega)⟩

/-- A rim entry has a triangle behind it. -/
theorem rim_base {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Exact D) {v : ℕ} (h : v ∈ D.boundary) : ∃ t, sideNumber (bs M t) = v := by
  obtain ⟨i, -, d, h1, rfl⟩ := (P656.boundary_mem _).1 h
  have h2 : ¬ diskCrossed D.filling.2 d := fun h => crossed_off h i h1
  cases hd : D.dart d with
  | inl t => exact absurd ((hD.2.1 d).2 ⟨t, hd⟩) h2
  | inr q => exact ⟨triangleFlag M q, by rw [bs, P70.triangleOf_triangleFlag]⟩

section scene
variable {S : Scene}

theorem Num.rim {k i r} (H : Num S k i r) (y : ℕ) : P2051.rim S k y = ((match (pc S i r).request with
  | .face _ _ | .chunk _ _ _ _ => [(pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop true,(pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop false]
  | _ => (pc S i r).outputs)[y]?).getD [] := by
  unfold P2051.rim; rw [H.piece]; rfl

theorem rim_listed (hF : S.Fit) (k y : ℕ) : Listed (P2051.rim S k y) := by
  cases hp : S.piece k with
  | none => unfold P2051.rim; rw [hp]; exact listed_nil
  | some p =>
    obtain ⟨i, r, H, -⟩ := num_of_piece hp
    rw [H.rim]
    rcases sweep_or r with (⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩) | ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, b, c, rfl⟩
    · obtain ⟨z, w, W⟩ := H.swept hF
      have h1 := H.ports true y
      simp only [request_eq, ite_true] at h1 ⊢
      rw [← h1]
      exact (listed_side (W.alive.valid W.after).2.1 (P1793.sd y)).sub fun e he => ((W.out y e.1 e.2).1 he).2.1
    · simp only [request_eq, MosaicPiece.outputs]; exact listed_nil
    · simp only [request_eq, MosaicPiece.outputs]; exact listed_nil
    · simp only [request_eq, MosaicPiece.outputs]; exact listed_nil
    · have hp : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
      simp only [request_eq, MosaicPiece.outputs, hp]
      exact listed_two (listed_interface (central_tidy' _) _ _ _) (listed_interface (central_tidy' _) _ _ _) y
    all_goals
      obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF rfl
      have ht := (P1343.face_tidy L.valid L.face).1
      simp only [request_eq, L.panel]
      exact listed_two (listed_interface ht _ _ _) (listed_interface ht _ _ _) y

theorem slot_one (hF : S.Fit) (k y b v v' : ℕ) (h : Slot S k y b v) (h' : Slot S k y b v') : v = v' := by
  obtain ⟨i, r, H, ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    rw [H.slot_sweep, W.inp] at h h'
    exact (listed_side (W.alive.valid W.before).2.1 _).one h.2.1 h'.2.1
  · obtain ⟨D, hD, -⟩ := H.term hF
    rw [H.slot_term hD] at h h'
    exact Option.some.inj (h.2.symm.trans h'.2)

theorem slot_down (hF : S.Fit) (k y b m v : ℕ) (h : Slot S k y b v) (hm : m ≤ b) : ∃ v', Slot S k y m v' := by
  obtain ⟨i, r, H, ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    simp only [H.slot_sweep, W.inp] at h ⊢
    obtain ⟨hy, h1, h2⟩ := h
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact ⟨_, hy, mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), active_gone W.alive.1.choose_spec W.lt W.before W.after⟩
    rcases mem_sideLabels.1 h1 with ⟨h3, -⟩ | ⟨g, h3, h4⟩
    · omega
    have hz : ∃ z, mosaicState S.real.sample n (pc S i (.sweep n t u)).first = some z := ⟨z, W.before⟩
    have hw : ∃ z, mosaicState S.real.sample n (pc S i (.sweep n t u)).last = some z := ⟨w, W.after⟩
    set g' := (z.frame.sideList (P1793.sd y)).length - m
    have h5 : g' < (z.frame.sideList (P1793.sd y)).length := by omega
    have a1 : On S.real.sample n (pc S i (.sweep n t u)).first (P1793.sd y) g v := ⟨z, W.before, h4⟩
    have a2 : On S.real.sample n (pc S i (.sweep n t u)).first (P1793.sd y) g' _ := ⟨z, W.before, List.getElem?_eq_getElem h5⟩
    refine ⟨_, hy, mem_sideLabels.2 (.inr ⟨g', by omega, List.getElem?_eq_getElem h5⟩), fun h6 => ?_⟩
    have := a1.order W.alive W.lt.le hw a2 (fun ⟨w', hw', h7⟩ => h2 (by cases W.after.symm.trans hw'; exact h7)) ⟨w, W.after, h6⟩
    omega
  · obtain ⟨D, hD, -⟩ := H.term hF
    simp only [H.slot_term hD] at h ⊢
    have := (List.getElem?_eq_some_iff.1 h.2).1
    exact ⟨_, h.1, List.getElem?_eq_getElem (by omega)⟩

theorem slot_base (hF : S.Fit) (k y b v : ℕ) (h : Slot S k y b v) : ∃ t : Fl S, label S t = v := by
  obtain ⟨i, r, H, ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    rw [H.slot_sweep, W.inp] at h
    exact rim_base (P1118.state_fit W.before).exact (label_on W.before W.alive h.2.1)
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    rw [H.slot_term hD] at h
    exact rim_base f.exact (List.mem_of_getElem? h.2)

theorem slot_lt {k y b v} (h : Slot S k y b v) : k < many S.data.1 ∧ y < 2 := by
  obtain ⟨i, r, H, hr⟩ := num_of_slot h
  refine ⟨member_lt H.1, ?_⟩
  rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩
  · exact (port_mem ((H.slot_sweep _ _ _).1 h)).1
  · unfold P2051.Slot at h; rw [H.req] at h; rw [h.1]; norm_num

theorem flag_lt {a : Spot} {t} (h : S.flag a = some t) : a.1 < many S.data.1 := by
  obtain ⟨i, r, H, -⟩ := num_of_flag h; exact member_lt H.1

/-- **`Facts.meet`.** -/
theorem meet_of (hF : S.Fit) : ∃ E : Set Spot, E.encard ≤ (8 * many S.data.1 : ℕ) ∧ ∀ a ∉ E, ∀ t, S.flag a = some t → ∀ i c,
    S.flag c = some (ST1.across S.map.1.val i t) → (i = side S t → ¬ Op S t ∧ ¬ Op S (opp S t)) → ∃ c' : Spot, c'.1 = a.1 ∧ S.flag c' = S.flag c := by
  have key : ∀ k, ∃ F : Finset (Fl S), F.card ≤ 4 ∧ ∀ i r, Num S k i r → ∀ t, Side (P1856.rawSides (pc S i r)) t → t ∉ F →
      Side (P1856.rawSides (pc S i r)) (ST1.across S.map.1.val 1 t) := fun k => by
    by_cases h : ∃ i r, Num S k i r
    · obtain ⟨i, r, H⟩ := h
      obtain ⟨F, h1, h2⟩ := H.ends hF
      refine ⟨F, h1, fun i' r' H' => ?_⟩
      obtain rfl : i = i' := Option.some.inj (H.1.symm.trans H'.1)
      obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
      exact h2
    · exact ⟨∅, by simp, fun i r H => absurd ⟨i, r, H⟩ h⟩
  choose F h1 h2 using key
  refine ⟨⋃ k ∈ Finset.range (many S.data.1), ⋃ t ∈ F k, {a | S.flag a = some t}, ?_, fun a ha t hat i c hc ho => ?_⟩
  · refine (Finset.set_encard_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 8 fun k _ => ?_).trans ?_)
    · refine (Finset.set_encard_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun t _ => fibre_le hF t).trans ?_)
      rw [nsmul_eq_mul]
      calc ((F k).card : ℕ∞) * 2 ≤ (4 : ℕ) * 2 := by gcongr; exact_mod_cast h1 k
        _ = 8 := by norm_num
    · rw [Finset.card_range, nsmul_eq_mul, mul_comm]; push_cast; exact le_rfl
  obtain ⟨j, r, H, g⟩ := num_of_flag hat
  have hb : t ∉ F a.1 := fun h => ha (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (flag_lt hat))) (mem_biUnion h hat))
  by_cases e1 : i = 1
  · subst e1
    obtain ⟨c', h3, h4⟩ := (H.place _).2 (h2 _ _ _ H t g hb)
    exact ⟨c', h3, h4.trans hc.symm⟩
  by_cases e2 : i = side S t
  · subst e2
    exact ⟨c, base_meet hF hat hc (ho rfl).1 (ho rfl).2, rfl⟩
  · rw [other_seam t e1 e2] at hc
    obtain ⟨c', h3, h4⟩ := (H.place _).2 (side_seam g)
    exact ⟨c', h3, h4.trans hc.symm⟩
end scene
end CriticalFK.P2129
