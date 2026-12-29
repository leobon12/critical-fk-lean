import CriticalFK.P2128Piece

/-! P2128: the ring slices of faces (`face_slice`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P1856 P2051

section word
variable {s : F14.Side} {runs : List ℕ}

abbrev rw' (s : F14.Side) (runs : List ℕ) : Fin (runWord s runs).length → Bool := fun i => (runWord s runs)[i]

theorem ofFn_word : List.ofFn (rw' s runs) = runWord s runs := List.ofFn_getElem

theorem word_total : cnt (rw' s runs) (runWord s runs).length = runs.length := by
  unfold cnt; rw [ofFn_word, P1646.count_ct]; exact P490.run_true s runs

theorem word_first (h : 0 < (runWord s runs).length) : (runWord s runs)[0] = true := by
  have key : ∀ l : List ℕ, ∀ h : 0 < ((l.map fun r => true :: List.replicate r false).flatten).length, ((l.map fun r => true :: List.replicate r false).flatten)[0] = true := by
    intro l h
    cases l with
    | nil => simp at h
    | cons r l => rfl
  exact key _ h

theorem word_pos (i : Fin (runWord s runs).length) : 0 < cnt (rw' s runs) (i.val+1) := by
  have h0 : 0 < (runWord s runs).length := i.pos
  have h1 := cnt_succ (w := rw' s runs) ⟨0, h0⟩
  rw [show rw' s runs ⟨0, h0⟩ = true from word_first h0, ite_eq_left rfl] at h1
  have := cnt_mono (w := rw' s runs) (show 0+1 ≤ i.val+1 by omega)
  dsimp only at h1; omega

def fb (s : F14.Side) (runs : List ℕ) (i : Fin (runWord s runs).length) : ℕ := P1351.baseAt s runs i

theorem fb_eq (i : Fin (runWord s runs).length) : fb s runs i = if s = .left then cnt (rw' s runs) (i.val+1) - 1 else runs.length - 1 - (cnt (rw' s runs) (i.val+1) - 1) := by
  unfold fb P1351.baseAt cnt; rw [ofFn_word]

theorem word_le (i : Fin (runWord s runs).length) : cnt (rw' s runs) (i.val+1) ≤ runs.length := by
  rw [← word_total (s := s)]; exact cnt_mono i.isLt

/-- The class k is the class k' of the count. -/
theorem fb_class {k : ℕ} (hk : k < runs.length) : ∃ k' < runs.length, ∀ i, fb s runs i = k ↔ cnt (rw' s runs) (i.val+1) - 1 = k' := by
  by_cases hs : s = .left
  · exact ⟨k, hk, fun i => by rw [fb_eq, ite_eq_left hs]⟩
  · refine ⟨runs.length - 1 - k, by omega, fun i => ?_⟩
    rw [fb_eq, ite_eq_right hs]
    have := word_le i; have := word_pos i; omega

theorem fb_one {k : ℕ} (hk : k < runs.length) : One (rw' s runs) (fb s runs) k := by
  obtain ⟨k', h1, h2⟩ := fb_class (s := s) hk
  obtain ⟨i, a1, a2, a3⟩ := one_cnt (w := rw' s runs) (k := k') (by rw [word_total]; exact h1)
  exact ⟨i, (h2 i).2 a1, a2, fun j hj hw => a3 j ((h2 j).1 hj) hw⟩

theorem fb_lead {k : ℕ} (hk : k < runs.length) : Lead (rw' s runs) (fb s runs) k := by
  obtain ⟨k', h1, h2⟩ := fb_class (s := s) hk
  exact fun i j hi hj => lead_cnt (w := rw' s runs) (.inr word_pos) i j ((h2 i).1 hi) ((h2 j).1 hj)

def back (s : F14.Side) : Bool := decide (s = .right)

theorem fb_mono (i j : Fin (runWord s runs).length) (h : i ≤ j) : if back s then fb s runs j ≤ fb s runs i else fb s runs i ≤ fb s runs j := by
  have h1 := mono_cnt (w := rw' s runs) i j h
  rw [fb_eq, fb_eq]
  cases s
  · simpa [back] using h1
  · simp only [back, decide_true, ite_true, reduceCtorEq, ite_false]; omega

theorem fb_convex (lo hi : ℕ) (i j l : Fin (runWord s runs).length) (hij : i ≤ j) (hjl : j ≤ l) (h1 : lo ≤ fb s runs i ∧ fb s runs i < hi) (h2 : lo ≤ fb s runs l ∧ fb s runs l < hi) :
    lo ≤ fb s runs j ∧ fb s runs j < hi := by
  have a1 := fb_mono i j hij
  have a2 := fb_mono j l hjl
  split_ifs at a1 a2 <;> omega
end word

section face
variable {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample}

/-- The step of a face or chunk piece. -/
theorem jump_go (hF : S.Fit) (hp : S.piece k = some p) {r} (hr : request S k = some r) {a ε} (h : r = .face a ε ∨ ∃ t u, r = .chunk a ε t u) :
    ∃ z e s runs, p.request = r ∧ p.before = some z ∧ p.events = [e] ∧ p.after = some e.after ∧ Go S.real.sample.2.1 z e ∧ z.disk.blue = addressBlue a ∧ e.step = .face s runs ∧
      p.outerStart ≤ p.outerStop ∧ p.outerStop ≤ runs.length ∧ (r = .face a ε → p.outerStart = 0 ∧ p.outerStop = runs.length) := by
  obtain ⟨i, -, -, h3⟩ := piece_read hr
  have h4 := Option.some.inj (hp.symm.trans h3)
  have hV := piece_valid hF hp
  have hq : p.request = r := by rw [h4]; exact P562.readMosaicPiece_request ..
  cases hJ : mosaicJump S.real.sample a S.real.scale ε true (S.real.marks.2[i]?.getD 0) with
  | none =>
    have h1 : p.before = none := by rw [h4]; rcases h with rfl | ⟨t, u, rfl⟩ <;> simp only [readMosaicPiece, MosaicRequest.address, hJ]
    have := hV.2.1
    rw [h1] at this; cases this
  | some y =>
    obtain ⟨l, e⟩ := y
    obtain ⟨hi, he, -⟩ := P874.requestJump_spec hJ
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    obtain ⟨z, hz, hv, -, -, -⟩ := P872.step_data hc he
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by
      have h5 := (List.mem_filter.1 (List.mem_of_getElem? hi)).2
      rw [he] at h5
      cases hs : e.step with
      | bridge s j => simp [hs] at h5
      | face s runs => exact ⟨s, runs, rfl⟩
    have g1 : p.before = mosaicState S.real.sample a l ∧ p.events = [e] ∧ p.after = some e.after := by
      rw [h4]; rcases h with rfl | ⟨t, u, rfl⟩ <;> simp only [readMosaicPiece, MosaicRequest.address, hJ, and_self]
    refine ⟨z, e, s, runs, hq, g1.1.trans hz, g1.2.1, g1.2.2, ⟨(P1291.state_good hF.1.2 hz).1, hv⟩, P2127.state_blue hz, hs, ?_⟩
    rcases h with rfl | ⟨t, u, rfl⟩
    · have g2 : p.outerStart = 0 ∧ p.outerStop = runs.length := by rw [h4]; simp only [readMosaicPiece, MosaicRequest.address, hJ, hs, and_self]
      exact ⟨by omega, g2.2.le, fun _ => g2⟩
    · unfold MosaicPiece.Valid at hV
      rw [hq] at hV
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h5, -, e', he', s', runs', h6, h7⟩ := hV
      rw [g1.2.1, List.mem_singleton] at he'
      subst he'
      obtain ⟨-, rfl⟩ : s = s' ∧ runs = runs' := by simpa using hs.symm.trans h6
      exact ⟨h5.le, h7, nofun⟩

theorem face_slice (hF : S.Fit) (hp : S.piece k = some p) {r} (hr : request S k = some r) {a ε} (h : r = .face a ε ∨ ∃ t u, r = .chunk a ε t u) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (J : List (Fin N)) (R : ℕ), Sliced S (flagR S) k w δ (addressBlue a) J R ∧
      J.map w = letters (decide (FoundRight p)) p.outerCount (runsOf p) := by
  obtain ⟨z, e, s, runs, hq, hb, he, ha, G, hblue, hs, h1, h2, h3⟩ := jump_go hF hp hr h
  obtain ⟨δ, A, H⟩ := ringed_of G hs
  have hL : 0 < runs.length := (P1172.event_face G.ev hs).1
  have hN : 0 < (runWord s runs).length := by
    by_contra h0
    have := word_total (s := s) (runs := runs)
    have h4 : cnt (rw' s runs) (runWord s runs).length ≤ (runWord s runs).length := List.count_le_length.trans (List.length_take_le _ _)
    omega
  have hP : p.panel = panelOf (rw' s runs) δ runs.length (fb s runs) := by
    unfold MosaicPiece.panel; rw [hq, hb, he]
    rcases h with rfl | ⟨t, u, rfl⟩ <;> exact H.panel
  have hloop : Loop S.map (rw' s runs) δ (addressBlue a) := hblue ▸ H.loop
  have hright : decide (FoundRight p) = back s := by
    unfold FoundRight back; rw [hq, he]
    rcases h with rfl | ⟨t, u, rfl⟩ <;> simp [hs, F14.Step.side]
  have hrim (y) : P2051.rim S k y = ([(panelOf (rw' s runs) δ runs.length (fb s runs)).interface p.outerStart p.outerStop true,
      (panelOf (rw' s runs) δ runs.length (fb s runs)).interface p.outerStart p.outerStop false][y]?).getD [] := by
    unfold P2051.rim; rw [hp, Option.map_some, Option.getD_some, ← hP, hq]
    rcases h with rfl | ⟨t, u, rfl⟩ <;> rfl
  have hport (y) : P2051.port S k true y = ([((panelOf (rw' s runs) δ runs.length (fb s runs)).interface p.outerStart p.outerStop true).filter fun a => a.1 ∈ e.after.disk.boundary,
      (panelOf (rw' s runs) δ runs.length (fb s runs)).interface p.outerStart p.outerStop false][y]?).getD [] := by
    rw [port_piece hp, ← hP]; unfold MosaicPiece.outputs; rw [hq, ha]
    rcases h with rfl | ⟨t, u, rfl⟩ <;> rfl
  have hsides : rawSides p = rl (rw' s runs) δ (cutOf (fb s runs) p.outerStart p.outerStop) := by
    have e1 : rawSides p = p.panel.sides p.outerStart p.outerStop := by
      unfold rawSides MosaicPiece.sides; rw [hq]
      rcases h with rfl | ⟨t, u, rfl⟩
      · dsimp only; rw [(h3 rfl).1, (h3 rfl).2, hP]; rfl
      · rfl
    rw [e1, hP]; exact sides_panel hloop _ _ _ _
  have hrims := slice_rims (S := S) (k := k) (δ := δ) (k₀ := runs.length) (fun c => cut_filter (w := rw' s runs) (f := fb s runs) (lo := p.outerStart) (hi := p.outerStop) c) hrim
  have hnd : (cutOf (fb s runs) p.outerStart p.outerStop).Nodup := (cut_sorted _ _).imp fun h => h.ne
  refine ⟨_, rw' s runs, δ, cutOf (fb s runs) p.outerStart p.outerStop, (cutOf (fb s runs) p.outerStart p.outerStop).idxOf ⟨0, hN⟩,
    ⟨hloop, hnd, fun n b => by rw [flag_piece hp, hsides],
      no_slot hr (by rcases h with rfl | ⟨t, u, rfl⟩ <;> rfl) (by rcases h with rfl | ⟨t, u, rfl⟩ <;> exact fun _ _ => nofun), hrims, fun n i hi hn => ?_, cut_few (fb_convex _ _)⟩, ?_⟩
  · have g1 := (hrims _ _ _).2 ⟨rw' s runs i, rfl, i, (filter_place hnd hi).2 ⟨by simp, rfl⟩, rfl⟩
    rw [hrim] at g1
    cases hw : rw' s runs i with
    | false =>
      rw [hw] at g1
      exact ⟨1, _, by rw [hport]; exact g1⟩
    | true =>
      rw [hw] at g1
      suffices hm : lb (tutteNext S.map (δ i (!true))) ∈ e.after.disk.boundary from ⟨0, _, by rw [hport]; exact List.mem_filter.2 ⟨g1, decide_eq_true hm⟩⟩
      have h0 : i.val ≠ 0 := fun h0 => hn (by
        obtain rfl : i = ⟨0, hN⟩ := Fin.ext h0
        obtain ⟨g2, g3⟩ := List.getElem?_eq_some_iff.1 hi
        have g4 := hnd.idxOf_getElem n g2
        rw [g3] at g4; exact g4.symm)
      have g2 : P490.ct (runWord s runs) true i.val ≠ 0 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have := word_pos (s := s) (runs := runs) ⟨j, by omega⟩
        rw [← P1646.count_ct, hj]
        unfold cnt at this; rw [ofFn_word] at this; exact this.ne'
      have g3 := H.outer i hw g2
      have : lb (tutteNext S.map (δ i (!true))) = lb (tutteNext S.map (δ i (!(runWord s runs)[i]))) := by rw [show (runWord s runs)[i] = true from hw]
      rw [this]
      exact List.mem_of_getElem? g3
  · rw [cut_norm (rev := back s) fb_mono fun k _ hk => fb_lead (by omega), norm_runs fun k _ hk => fb_one (by omega), hright]
    unfold runsOf size
    rw [hP]; rfl
end face
end CriticalFK.P2128
#print axioms CriticalFK.P2128.face_slice
