import CriticalFK.P2128Flag
import CriticalFK.P1351
import CriticalFK.P1618Panel
import CriticalFK.P1779Caller
import CriticalFK.K14Blue

/-! P2128: a ring of triangles in a map (`Loop`): its letters, its darts, its colours. The ring of a step and the central ring are such loops (`face_loop`, `central_loop`).
Two parts of loops with the same letters show the same picture (`pair_ring`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 P490 P656 P659 P2127

section loop
variable {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide M} {β : Bool}

/-- A ring of triangles with letters w; outer bases (letter `true`) have the colour β. -/
structure Loop (M : ST1.Decorated n) {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (β : Bool) : Prop where
  inj : ∀ i b j c, δ i b = δ j c → i = j ∧ b = c
  flip : ∀ i, tutteFlip M (δ i true) = δ (cyclicNext i) false
  flip' : ∀ i, tutteFlip M (δ i false) = δ (cyclicPrev i) true
  next : ∀ i, tutteNext M (δ i (w i)) = δ i (!w i)
  cross : ∀ i b, ∃ t, δ i b = .inl t
  hue : ∀ i, (∀ t, tutteNext M (δ i (!w i)) ≠ .inl t) ∧ P70.sideColor M (tutteNext M (δ i (!w i))) = if w i then β else !β

/-- The panel of a loop. -/
def panelOf (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (k : ℕ) (f : Fin N → ℕ) : RingPanel M :=
  ⟨N, k, f, fun i => crossedFlag (δ i (w i)), fun i => some (sideNumber (tutteNext M (δ i (!w i)))), w⟩

/-- The sides at a list of letters. -/
def rl (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (I : List (Fin N)) : List (TutteSide M) := I.map fun i => δ i (w i)

/-- The triangle at a letter. -/
theorem Loop.tri (H : Loop M w δ β) (i : Fin N) : ∃ t, δ i (w i) = .inl t ∧ δ i (!w i) = .inl (seam M t) ∧ tutteNext M (δ i (!w i)) = bs M t ∧
    t.2 = (!(if w i then β else !β)) ∧ (t.1.1 ∈ M.2 ↔ (if w i then β else !β) = true) := by
  obtain ⟨t, ht⟩ := H.cross i (w i)
  obtain ⟨u, hu⟩ := H.cross i (!w i)
  have h1 := H.next i
  rw [ht, hu] at h1
  have hf : P70.firstFlag M t := by
    by_contra hf
    rw [P70.tutteNext_second M t hf] at h1; cases h1
  rw [P70.tutteNext_first M t hf] at h1
  obtain rfl := Sum.inl_injective h1
  have h2 : tutteNext M (.inl (seam M t)) = bs M t := by
    rw [P70.tutteNext_second M _ fun h => (P70.firstFlag_seam M t).1 h hf]; exact bs_seam t
  obtain ⟨-, h3⟩ := H.hue i
  rw [hu, h2, bs, P84.base_color] at h3
  refine ⟨t, ht, hu, by rw [hu, h2], ?_, ?_⟩
  · rw [← h3]
    have hf' : t.2 = decide (t.1.1 ∉ M.2) := hf
    rw [hf']; simp [P84.Occ]
  · rw [← h3]; simp [P84.Occ]

theorem sides_panel (H : Loop M w δ β) (k : ℕ) (f : Fin N → ℕ) (lo hi : ℕ) :
    (panelOf w δ k f).sides lo hi = rl w δ ((List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi) := by
  choose v hv using fun i => H.cross i (w i)
  unfold rl
  change ((((List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi).filterMap fun i => crossedFlag (δ i (w i))).map Sum.inl) = _
  rw [show (fun i => crossedFlag (δ i (w i))) = some ∘ v from funext fun i => by rw [hv]; rfl, List.filterMap_eq_map, List.map_map]
  exact List.map_congr_left fun i _ => (hv i).symm

theorem fl_ring (H : Loop M w δ β) {I : List (Fin N)} {i b t} : fl (rl w δ I) i b = some t ↔ ∃ j, I[i]? = some j ∧ δ j (b != w j) = .inl t := by
  cases b
  · rw [fl_false, rl, List.getElem?_map, Option.map_eq_some_iff]; simp
  · rw [fl_true, fl_false, rl, List.getElem?_map, Option.map_eq_some_iff]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    obtain ⟨u, h1, h2, -⟩ := H.tri j
    rw [h1, Bool.true_bne, h2, Sum.inl.injEq, Sum.inl.injEq]
    exact ⟨by rintro rfl; exact P70.seam_involutive M t, by rintro rfl; exact (P70.seam_involutive M u).symm⟩

theorem Fg_ring (H : Loop M w δ β) {I : List (Fin N)} {t} : t ∈ Fg (rl w δ I) ↔ ∃ j ∈ I, ∃ b, δ j b = .inl t := by
  constructor
  · rintro ⟨i, b, h⟩
    obtain ⟨j, h1, h2⟩ := (fl_ring H).1 h
    exact ⟨j, List.mem_of_getElem? h1, _, h2⟩
  · rintro ⟨j, h1, b, h2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    exact ⟨i, b != w j, (fl_ring H).2 ⟨j, hi, by simpa using h2⟩⟩
end loop

section two
variable {n m : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated m} {N N' : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide M} {β : Bool}
  {w' : Fin N' → Bool} {δ' : Fin N' → Bool → TutteSide M'}

/-- **Two parts of rings with the same letters.** -/
theorem pair_ring (H : Loop M w δ β) (H' : Loop M' w' δ' β) {I : List (Fin N)} {I' : List (Fin N')} (hl : I.length = I'.length) (hI : I.Nodup) (hI' : I'.Nodup)
    (hw : ∀ (i : ℕ) j j', I[i]? = some j → I'[i]? = some j' → w j = w' j') : Pair (rl w δ I) (rl w' δ' I') := by
  have both (i : ℕ) (b : Bool) : (fl (rl w δ I) i b = none ∧ fl (rl w' δ' I') i b = none) ∨
      ∃ j j' t t', I[i]? = some j ∧ I'[i]? = some j' ∧ δ j (b != w j) = .inl t ∧ δ' j' (b != w' j') = .inl t' ∧
        fl (rl w δ I) i b = some t ∧ fl (rl w' δ' I') i b = some t' := by
    rcases Nat.lt_or_ge i I.length with h | h
    · have h1 := List.getElem?_eq_getElem h
      have h2 := List.getElem?_eq_getElem (hl ▸ h : i < I'.length)
      obtain ⟨t, ht⟩ := H.cross I[i] (b != w I[i])
      obtain ⟨t', ht'⟩ := H'.cross (I'[i]'(hl ▸ h)) (b != w' (I'[i]'(hl ▸ h)))
      exact .inr ⟨_, _, t, t', h1, h2, ht, ht', (fl_ring H).2 ⟨_, h1, ht⟩, (fl_ring H').2 ⟨_, h2, ht'⟩⟩
    · refine .inl ⟨Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_, Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_⟩
      · obtain ⟨j, h1, -⟩ := (fl_ring H).1 ht
        rw [List.getElem?_eq_none h] at h1; cases h1
      · obtain ⟨j, h1, -⟩ := (fl_ring H').1 ht
        rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  refine ⟨by simp [rl, hl], fun i => ?_, fun i b j c hs => ?_⟩
  · rcases both i false with ⟨h1, h2⟩ | ⟨j, j', t, t', h1, h2, h3, h4, h5, h6⟩
    · rw [h1, h2]; exact .none
    · rw [h5, h6]
      obtain ⟨u, k1, -, -, k2, k3⟩ := H.tri j
      obtain ⟨u', k1', -, -, k2', k3'⟩ := H'.tri j'
      rw [Bool.false_bne] at h3 h4
      obtain rfl := Sum.inl_injective (h3.symm.trans k1)
      obtain rfl := Sum.inl_injective (h4.symm.trans k1')
      have := hw i j j' h1 h2
      rw [← this] at k2' k3'
      exact .some ⟨k2.trans k2'.symm, k3.trans k3'.symm⟩
  · rcases both i b with ⟨h1, h2⟩ | ⟨p, p', t, t', h1, h2, h3, h4, h5, h6⟩
    · rw [h1] at hs; cases hs
    rcases both j c with ⟨h1', h2'⟩ | ⟨q, q', u, u', g1, g2, g3, g4, g5, g6⟩
    · rw [h1', h2', h5, h6]; simp
    rw [h5, h6, g5, g6, Option.some.injEq, Option.some.injEq]
    have key {A : ℕ} {J : List (Fin A)} (hJ : J.Nodup) {q : Fin A} (a1 : J[i]? = some q) (a2 : J[j]? = some q) : i = j :=
      (hJ.getElem?_inj (List.getElem?_eq_some_iff.1 a1).1).1 (a1.trans a2.symm)
    constructor
    · rintro rfl
      obtain ⟨rfl, e⟩ := H.inj _ _ _ _ (h3.trans g3.symm)
      obtain rfl := key hI h1 g1
      obtain rfl := Option.some.inj (h2.symm.trans g2)
      obtain rfl : b = c := by revert e; cases b <;> cases c <;> cases w p <;> simp
      exact Sum.inl_injective (h4.symm.trans g4)
    · rintro rfl
      obtain ⟨rfl, e⟩ := H'.inj _ _ _ _ (h4.trans g4.symm)
      obtain rfl := key hI' h2 g2
      obtain rfl := Option.some.inj (h1.symm.trans g1)
      obtain rfl : b = c := by revert e; cases b <;> cases c <;> cases w' p' <;> simp
      exact Sum.inl_injective (h3.symm.trans g3)
end two

/-! ### The ring of a step -/
section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

theorem color_flip {n : ℕ+} {M : ST1.Decorated n} {d : TutteSide M} (h : ∀ t, d ≠ .inl t) : P70.sideColor M (tutteFlip M d) = P70.sideColor M d := by
  by_contra hc
  exact ((P70.sideColor_flip M d).1 fun h' => hc h'.symm).elim h

theorem not_inl_of {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Placed D) {a} (ha : ¬ diskCrossed D.filling.2 a) (t) : D.dart a ≠ .inl t := fun h' => ha ((h.cross a).2 ⟨t, h'⟩)

theorem not_inl {D : EmbeddedDisk (ST1.representative x.1.1)} (h : Placed D) {a} (ha : ¬ diskCrossed D.filling.2 a) (t) : D.dart a ≠ .inl t := fun h' => ha ((h.cross a).2 ⟨t, h'⟩)

/-- **The ring of a step is a loop.** -/
theorem face_loop (hz : Located z.disk) (h : IsPeelEvent x z e) (hs : e.step = .face s runs) :
    ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g ∧
      facePanel x z e = panelOf (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) (fun i b => z.disk.dart (g (.inr (i,b)))) runs.length (fun i => P1351.baseAt s runs i) ∧
      Loop (ST1.representative x.1.1) (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) (fun i b => z.disk.dart (g (.inr (i,b)))) z.disk.blue ∧
      ∀ i b, faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some b →
        tutteNext (ST1.representative x.1.1) (z.disk.dart (g (.inr (i,!(runWord s runs)[i])))) = z.disk.dart (g b) := by
  obtain ⟨hk, hsum, hq, e₀, h1, h2, h3, -⟩ := P1343.event_face h hs
  have hx : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, h1, h2, h3⟩
  obtain ⟨hC, hE⟩ := event_located hz h
  obtain ⟨b1, b2⟩ := P595.event_blue h
  rw [hs] at b2
  have hn := hx.choose_spec
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length, (fun i => P1351.baseAt s runs i),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
      (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel; rw [hs]; exact dite_eq_left hx
  set g := hx.choose
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := hn
  have cr (i : Fin (runWord s runs).length) (b : Bool) : ∃ t, z.disk.dart (g (.inr (i,b))) = .inl t := (hz.cross _).1 ((a3 (.inr (i,b))).1 trivial)
  have nx (y) (hy : ∃ t, z.disk.dart (g y) = .inl t) : tutteNext _ (z.disk.dart (g y)) = z.disk.dart (g (faceNext e.child.filling.2 e.after.disk.filling.2 (runWord s runs) y)) := by
    rw [a2, hz.next _ fun hs => hs.uncrossed ((hz.cross _).2 hy)]
  -- every letter has a base
  have bas (i : Fin (runWord s runs).length) : ∃ b, faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some b := by
    cases hi : (runWord s runs)[i] with
    | true =>
      rw [ring_base_true hi]
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · have h4 := ct_lt hi
        rw [run_true] at h4
        obtain ⟨a, ha⟩ := P490.bd_exists e.after.disk.filling.2 (by have := P874.valid_pos h.1; omega) (ct (runWord s runs) true i.val - 1)
        rw [ha]; exact ⟨_, rfl⟩
    | false =>
      rw [ring_base_false hi]
      have h4 := ct_lt hi
      rw [run_false] at h4
      obtain ⟨a, ha⟩ := P490.bd_exists e.child.filling.2 (by omega) ((e.child.filling.1 - ct (runWord s runs) false i.val) % e.child.filling.1)
      rw [ha]; exact ⟨_, rfl⟩
  have nb (i b) (hb : faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some b) :
      tutteNext (ST1.representative x.1.1) (z.disk.dart (g (.inr (i,!(runWord s runs)[i])))) = z.disk.dart (g b) := by
    rw [nx _ (cr _ _), next_ring, ite_eq_right (by simp), hb]; rfl
  refine ⟨g, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩, ?_, ⟨fun i b j c hij => ?_, fun i => ?_, fun i => ?_, fun i => ?_, cr, fun i => ?_⟩, nb⟩
  · rw [hF]
    unfold panelOf
    congr 1
    funext i
    obtain ⟨b, hb⟩ := bas i
    rw [hb, nb i b hb]; rfl
  · have := Sum.inr_injective (g.injective (h.1.1 hij))
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rw [← hz.flip, ← a1]; rfl
  · rw [← hz.flip, ← a1]; rfl
  · rw [nx _ (cr _ _), next_ring, ite_eq_left rfl]
  · obtain ⟨b, hb⟩ := bas i
    rw [nb i b hb]
    have hub : ¬ diskCrossed z.disk.filling.2 (g b) := by
      rw [← a3]
      rcases P1312.base_slot hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | rfl
      · exact hd.uncrossed
      · exact hd.uncrossed
      · exact fun h => h
    refine ⟨not_inl hz.toPlaced hub, ?_⟩
    rcases base_cases i b hb with ⟨c1, -, rfl⟩ | ⟨c1, -, a, ha, rfl⟩ | ⟨c1, a, ha, rfl⟩
    · rw [ite_eq_left c1]
      have c2 : z.disk.dart (g (.inl (.inr true))) = tutteFlip _ (z.disk.dart (g (.inl (.inr false)))) := by rw [← hz.flip, ← a1]; rfl
      have c3 : ¬ diskCrossed z.disk.filling.2 (g (.inl (.inr false))) := by rw [← a3]; exact fun h => h
      rw [c2, color_flip (not_inl hz.toPlaced c3)]
      obtain ⟨r, -, d, hd, hv⟩ := (P656.boundary_mem _).1 (P874.active_boundary h.1)
      have c4 : d = g (.inl (.inr false)) := h.1.1 (P656.sideNumber_injective (hv.trans a4.symm))
      rw [← c4]
      exact hz.rim d ⟨r, hd⟩
    · rw [ite_eq_left c1, ← a6, hE.rim a ⟨_, ha⟩, b1]
    · rw [ite_eq_right (by rw [c1]; simp), ← a5, hC.rim a ha, b2]; simp
end face

/-! ### The central ring -/

/-- **The central ring is a loop.** Its first letter can be an inner one. -/
theorem central_loop {x : PalmSample} (hx : x.2.2.2 = false) : ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide (ST1.representative x.2.1.1.1)),
    centralPanel x = panelOf w δ (palmBlue x) (fun i => ((List.ofFn w).take (i.val+1)).count true - 1) ∧ Loop (ST1.representative x.2.1.1.1) w δ true ∧
      (Finset.univ.filter fun i => w i = true).card = palmBlue x := by
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
  have hex := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  have hp : embeddedCut (markedLoop x) = some (⟨⟨_,q.2.1⟩, fun a => hex.choose.symm (.inl (.inl a)), x.2.2, true⟩, ⟨⟨_,q.2.2⟩, fun a => hex.choose.symm (.inl (.inr a)), x.2.2, false⟩) := by
    unfold embeddedCut
    simp only [bind, Option.bind]
    rw [show selectedCut (markedLoop x) (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) = some q from hq]
    exact dite_eq_left hex
  obtain ⟨l1, l2⟩ := P1779.cut_located hx hp
  have hc : centralPanel x = P1618.cutPanel q.1 hex.choose := by
    unfold centralPanel
    dsimp only
    rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
    exact dite_eq_left hex
  obtain ⟨hf, hn, hr, -⟩ := hex.choose_spec
  generalize hex.choose = E at hf hn hr l1 l2 hc
  have back (y : RingDart q.2.1 q.2.2) : tutteNext _ (E.symm y) = E.symm (ringNext q.1 q.2.1 q.2.2 y) := E.injective (by rw [E.apply_symm_apply]; exact (hn _).trans (by rw [E.apply_symm_apply]))
  have turn (y : RingDart q.2.1 q.2.2) : tutteFlip _ (E.symm y) = E.symm (ringFlip q.2.1 q.2.2 y) := E.injective (by rw [E.apply_symm_apply]; exact (hf _).trans (by rw [E.apply_symm_apply]))
  have nb (i) {a} (h : ringBase q.1 q.2.1 q.2.2 i = some a) : tutteNext _ (E.symm (.inr (i,!q.1.val i))) = E.symm a := by
    rw [back]; unfold ringNext; simp [h]
  have nx (i) : tutteNext _ (E.symm (.inr (i,q.1.val i))) = E.symm (.inr (i,!q.1.val i)) := by rw [back]; unfold ringNext; simp
  have hue (i) : (∀ t, E.symm ((ringBase q.1 q.2.1 q.2.2 i).getD (.inr (i,true))) ≠ .inl t) ∧
      P70.sideColor _ (E.symm ((ringBase q.1 q.2.1 q.2.2 i).getD (.inr (i,true)))) = if q.1.val i then true else !true := by
    obtain ⟨a, ha⟩ := P1616.base_some q.1 q.2.1 q.2.2 i
    rw [ha, Option.getD_some]
    unfold ringBase at ha
    split_ifs at ha with hi
    · obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 ha
      obtain rfl : Sum.inl d = a := Sum.inl_injective e
      rw [ite_eq_left hi]
      exact ⟨fun t => not_inl_of l1.toPlaced (Slot.uncrossed ⟨_, hd⟩) t, l1.rim d ⟨_, hd⟩⟩
    · obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 ha
      obtain rfl : Sum.inr d = a := Sum.inl_injective e
      rw [ite_eq_right hi]
      exact ⟨fun t => not_inl_of l2.toPlaced (Slot.uncrossed ⟨_, hd⟩) t, l2.rim d ⟨_, hd⟩⟩
  have nb' (i) : tutteNext _ (E.symm (.inr (i,!q.1.val i))) = E.symm ((ringBase q.1 q.2.1 q.2.2 i).getD (.inr (i,true))) := by
    obtain ⟨a, ha⟩ := P1616.base_some q.1 q.2.1 q.2.2 i
    rw [nb i ha, ha]; rfl
  refine ⟨_, q.1.val, fun i b => E.symm (.inr (i,b)), ?_, ⟨fun i b j c h => ?_, fun i => turn _, fun i => turn _, nx, fun i b => (hr _).2 (by rw [E.apply_symm_apply]; trivial),
    fun i => (nb' i).symm ▸ hue i⟩, q.1.property⟩
  · rw [hc]
    unfold panelOf P1618.cutPanel
    congr 1
    funext i
    obtain ⟨a, ha⟩ := P1616.base_some q.1 q.2.1 q.2.2 i
    rw [ha]; exact congrArg (fun d => some (sideNumber d)) (nb i ha).symm
  · have := Sum.inr_injective (E.symm.injective h)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
end CriticalFK.P2128
