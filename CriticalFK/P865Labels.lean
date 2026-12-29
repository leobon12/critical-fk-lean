import CriticalFK.P865Central
import CriticalFK.P1312Trace
import CriticalFK.P1312Jump

/-! P865: the labels of the interfaces. The inner side of a ring slice shows darts of the detached
disk; what a request consumes are darts of its own caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem inner_panel {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e} {lo hi l b : ℕ}
    (h : (l,b) ∈ (facePanel y z e).interface lo hi false) :
    ∃ d ∈ range e.child.dart, sideNumber d = l := by
  have h1 := List.mem_zipIdx h
  obtain ⟨i, hi, hl⟩ := List.mem_filterMap.mp (List.mem_of_getElem h1.2.2.symm)
  have ho : (facePanel y z e).outerBase i = false := by
    have := (List.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at this
    exact this.2.2
  have key : ∀ r : RingPanel (ST1.representative y.1.1), r = facePanel y z e → ∀ i : Fin r.length,
      r.outerBase i = false → r.label i = some l → ∃ d ∈ range e.child.dart, sideNumber d = l := by
    intro r hr
    unfold facePanel at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    next s runs hs =>
    by_cases hex : ∃ g, FacePanelIdentification y z s runs e.child e.after.disk g
    swap
    · have hr' := hr.trans (dif_neg hex)
      subst hr'; exact fun i => i.elim0
    have hr' := hr.trans (dif_pos hex)
    clear hr
    subst hr'
    intro i ho hl
    dsimp only at ho hl
    obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.mp hl
    unfold faceBase at hb
    dsimp only at hb
    rw [if_neg (by simpa using ho)] at hb
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨_, ⟨a, rfl⟩, by rw [hex.choose_spec.2.1 a]; exact hb'⟩
  exact key _ rfl i ho hl

theorem jump_before {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : r.isJump = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : ∃ z e,
      mosaicState x r.address (readMosaicPiece x P q m i r).first = some z ∧
      (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
      (readMosaicPiece x P q m i r).before = some z ∧ (readMosaicPiece x P q m i r).events = [e] := by
  obtain ⟨-, e, he, ht⟩ := jump_step hi hr hv
  rw [firstAt_eq hi] at ht
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  refine ⟨z, e, ?_, ht, hz, he⟩
  rw [← hz]
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
  all_goals
    simp only [readMosaicPiece, MosaicRequest.address] at hz ⊢
    split at hz
    · simp at hz
    · next h => simp only [h]

theorem inner_label {h i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) {l b}
    (hl : (l,b) ∈ chartInterface x P h m (i,true,1)) {e}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P (mosaicRequests h) m i r).first]? = some e) :
    ∃ d ∈ range e.child.dart, sideNumber d = l := by
  obtain ⟨c, e', z, side, runs, hc, he', hz, hev, -⟩ := ring_read hr hv
  obtain rfl := Option.some.inj (he.symm.trans he')
  have hb : (readMosaicPiece x P (mosaicRequests h) m i r).before = some z := by
    obtain ⟨z', e', h1, -, h2, -⟩ := jump_before hi (ring_jump hr).1 hv
    rw [h2, ← h1, hz]
  have hP : (readMosaicPiece x P (mosaicRequests h) m i r).panel = facePanel x.2.1 z e := by
    refine P1312.panel_of (fun t u h' => ?_) hb hev
    rw [request_eq] at h'; subst h'; cases hr
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_some, if_true] at hl
  have ho : ((readMosaicPiece x P (mosaicRequests h) m i r).outputs[1]?).getD [] =
      (facePanel x.2.1 z e).interface (readMosaicPiece x P (mosaicRequests h) m i r).outerStart
        (readMosaicPiece x P (mosaicRequests h) m i r).outerStop false := by
    unfold MosaicPiece.outputs
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [hw, ← hP]; rfl
  rw [ho] at hl
  exact inner_panel hl

theorem fresh_frame {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} {old : List ℕ} {L} (hL : L ∈ z.freshSides old)
    {a} (ha : a ∈ L) : a.1 = z.frame.active ∨ a.1 = z.frame.target ∨ ∃ s, a.1 ∈ z.frame.sideList s := by
  rcases (P1312.fresh_mem hL ha).2 with h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr h)]

/-- What a request consumes. -/
theorem outer_label {h : ℕ} (A : Adm x P (mosaicRequests h) m) {i r} (hi : (mosaicRequests h)[i]? = some r)
    (hr : ¬ IsCentral r) {l b y} (hl : (l,b) ∈ chartInterface x P h m (i,false,y)) :
    ∃ d ∈ nameDarts x r.address, sideNumber d = l := by
  have hv := A.valid i r hi
  obtain ⟨c, hc⟩ := caller_of hv hr
  have fin : ∀ (j : ℕ) (z), mosaicState x r.address j = some z → 0 < z.disk.filling.1 →
      (l = z.frame.active ∨ l = z.frame.target ∨ ∃ s, l ∈ z.frame.sideList s) →
      ∃ d ∈ nameDarts x r.address, sideNumber d = l := by
    intro j z hz hp hf
    obtain ⟨i', -, d, -, h2⟩ := (P656.boundary_mem _).mp (P1312.frame_boundary hc hz hp hf)
    exact ⟨_, st_sub hc j ⟨z, hz, d, rfl⟩, h2⟩
  have step : ∀ (j : ℕ) (z e), mosaicState x r.address j = some z → (mosaicTrace x r.address)[j]? = some e →
      0 < z.disk.filling.1 := by
    intro j z e hz he
    obtain ⟨z', hz', hv, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    exact P874.valid_pos hv.1
  simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_some, Bool.false_eq_true, if_false] at hl
  obtain ⟨L, hL, hlL⟩ : ∃ L ∈ (readMosaicPiece x P (mosaicRequests h) m i r).inputs, (l,b) ∈ L := by
    cases hg : (readMosaicPiece x P (mosaicRequests h) m i r).inputs[y]? with
    | none => rw [hg] at hl; simp at hl
    | some L => rw [hg] at hl; exact ⟨L, List.mem_of_getElem? hg, hl⟩
  unfold MosaicPiece.inputs at hL
  rw [request_eq] at hL
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a => simp at hL
  | sweep a t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    simp only [hz, hw] at hL
    have hlen : 0 < (readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u)).events.length := by
      have h1 := hv.2.2.2.2.2.1
      have h2 := hv.2.2.2.2.2.2
      omega
    have h3 : (readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u)).first < (mosaicTrace x a).length := by
      simp only [readMosaicPiece, List.length_take, List.length_drop, MosaicRequest.address] at hlen ⊢
      omega
    exact fin _ z hz (step _ z _ hz (List.getElem?_eq_getElem h3)) (fresh_frame hL hlL)
  | terminal a t =>
    obtain ⟨w, hw, hp⟩ := A.alive i a t hi
    simp only [hw] at hL
    split_ifs at hL
    · -- a fresh disk is read from its own root
      obtain rfl := List.mem_singleton.mp hL
      have h1 := (List.mem_zipIdx hlL).2.2
      obtain ⟨i', -, d, -, h2⟩ := (P656.boundary_mem _).mp (h1 ▸ List.getElem_mem _)
      exact ⟨_, st_sub hc _ ⟨w, hw, d, rfl⟩, h2⟩
    refine fin (readMosaicPiece x P (mosaicRequests h) m i (.terminal a t)).first w hw hp ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · have h1 := (List.mem_zipIdx hlL).2.2
      have h2 := h1 ▸ List.getElem_mem _
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2
      exacts [.inl h2, .inr (.inr ⟨.left, h2⟩), .inr (.inl h2)]
    · have h1 := (List.mem_zipIdx hlL).2.2
      have h2 := h1 ▸ List.getElem_mem _
      simp only [List.mem_cons, List.mem_reverse] at h2
      rcases h2 with h2 | h2
      exacts [.inl h2, .inr (.inr ⟨.right, h2⟩)]
  | _ =>
    obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi rfl hv
    refine fin _ z hz (step _ z e hz he) ?_
    simp only [hb, hev, List.head?_cons] at hL
    first
    | (obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
       obtain ⟨a', ha', h5⟩ := List.mem_map.mp hlL
       cases h5
       exact fresh_frame hL' ha')
    | (split_ifs at hL
       · exact fresh_frame hL hlL
       · simp at hL)

end CriticalFK.P865
