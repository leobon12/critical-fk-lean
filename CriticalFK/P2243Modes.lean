import CriticalFK.P2243Blind
import CriticalFK.P2118Header

/-! P2243, Way B: also modes, directions and fillings of the entries of a good chart do not see where the first outer triangle of the central ring stands (needed for the repair of `P2118` at the exchange). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2243
open I01 S03 S08 S48 P656 P659 P1404 P1972

variable {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Filling and mode of a caller. -/
def look (x : PalmSample) (d : Cl x) : S08.Filling × EntryMode := (d.disk.filling, callerMode x.2.1 d)

theorem disk_rename {W : Across x.2.1 y.2.1} {D : Dk x} {E : Dk y} (h : DiskRel W.rel D E) : E.boundary = D.boundary.map W.names := h.boundary W.number

/-- A caller with inherited labels. -/
theorem look_inherit (φ : Equiv.Perm ℕ) {d : Cl x} {e : Cl y} (h1 : d.fresh = false) (h1' : e.fresh = false) (h2 : d.positive = false) (h2' : e.positive = false)
    (hf : e.disk.filling = d.disk.filling) (hb : e.disk.boundary = d.disk.boundary.map φ) (ht : ∀ j, e.targetAt y.2.1 j = (d.targetAt x.2.1 j).map φ) : look y e = look x d := by
  refine Prod.ext hf ?_
  change callerMode y.2.1 e = callerMode x.2.1 d
  have k1 : ∀ j, (match e.targetAt y.2.1 j with
      | none => (.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((e.disk.boundary.idxOf slot : ℝ) / e.disk.filling.1)) = match d.targetAt x.2.1 j with
      | none => (.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((d.disk.boundary.idxOf slot : ℝ) / d.disk.filling.1) := by
    intro j
    rw [ht]
    cases d.targetAt x.2.1 j with
    | none => rfl
    | some t => simp only [Option.map_some]; rw [hb, idxOf_map_perm, hf]
  have k2 : ∀ j : ℕ, (match e.targetAt y.2.1 j.unpair.1, e.targetAt y.2.1 j.unpair.2 with
      | some s, some t => (.inr (if e.disk.boundary.idxOf s ≤ e.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) = match d.targetAt x.2.1 j.unpair.1, d.targetAt x.2.1 j.unpair.2 with
      | some s, some t => (.inr (if d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl () := by
    intro j
    rw [ht, ht]
    cases d.targetAt x.2.1 j.unpair.1 with
    | none => rfl
    | some s =>
      cases d.targetAt x.2.1 j.unpair.2 with
      | none => rfl
      | some t => simp only [Option.map_some]; rw [hb, idxOf_map_perm, idxOf_map_perm]
  simp only [callerMode, h1, h1', Bool.false_eq_true, ite_false, callerNode, callerDirection, h2, h2', Bool.false_and]
  exact congrArg (Prod.mk false) (congrArg (Prod.mk (false, false)) (Prod.ext (funext k1) (funext k2)))

/-- A caller with a new start. -/
theorem look_fresh {d : Cl x} {e : Cl y} (h1 : d.fresh = true) (h1' : e.fresh = true) (hf : e.disk.filling = d.disk.filling)
    (hs : (e.positive, callerDirection y.2.1 e) = (d.positive, callerDirection x.2.1 d)) : look y e = look x d := by
  refine Prod.ext hf ?_
  change callerMode y.2.1 e = callerMode x.2.1 d
  rw [callerMode_fresh _ _ h1, callerMode_fresh _ _ h1']
  exact congrArg (fun q : Bool × Bool => (true, q, freshMode.2.2)) hs

/-- **The child of corresponding steps.** -/
theorem look_child {W : Across x.2.1 y.2.1} {c : Cl x} {c' : Cl y} (hc : Pal W c c') (h0 : 0 < c.disk.filling.1) {z w e f} (hz : Located z.disk) (he : IsPeelEvent x.2.1 z e)
    (hw : Located w.disk) (hf : IsPeelEvent y.2.1 w f) (h : EvR W e f) : look y (detachedCaller y.2.1 c' f) = look x (detachedCaller x.2.1 c e) := by
  have hch := h.child
  have hst := h.step
  have hbd := disk_rename hch
  have side : ∀ s runs, e.step = .face s runs → physicalDirection y.2.1 f.child.outerFlag = physicalDirection x.2.1 e.child.outerFlag := by
    intro s runs hs
    have a1 := P2118.side_dir hz he hs
    have a2 := P2118.side_dir hw hf (hst.trans hs)
    rw [a1] at a2
    revert a2
    cases physicalDirection x.2.1 e.child.outerFlag <;> cases physicalDirection y.2.1 f.child.outerFlag <;> simp
  have fresh_same : ∀ b : Bool, (b = true → physicalDirection y.2.1 f.child.outerFlag = physicalDirection x.2.1 e.child.outerFlag) →
      look y (freshCaller y.2.1 f.child b) = look x (freshCaller x.2.1 e.child b) := by
    intro b hb
    refine look_fresh rfl rfl hch.choose.symm (Prod.ext rfl ?_)
    change (b && _) = (b && _)
    cases b with
    | false => rfl
    | true => exact congrArg (true && ·) (hb rfl)
  have hel : c'.eligible.filter (· ∈ f.child.boundary) = (c.eligible.filter (· ∈ e.child.boundary)).map W.names := by
    rw [hc.rel.eligible, hbd, filter_map_perm]
  have ht : ∀ j, c'.targetAt y.2.1 j = (c.targetAt x.2.1 j).map W.names := fun j => hc.rel.targetAt h0 j
  obtain ⟨st, si, ch, af⟩ := e
  obtain ⟨st', si', ch', af'⟩ := f
  dsimp only at hst hel hch hbd side fresh_same
  subst hst
  cases st' with
  | face s runs => exact fresh_same true fun _ => side s runs rfl
  | bridge s j =>
    by_cases h1 : c.eligible.filter (· ∈ ch.boundary) = []
    · have a1 : detachedCaller y.2.1 c' ⟨.bridge s j, si', ch', af'⟩ = freshCaller y.2.1 ch' false := ite_eq_left (by rw [hel, h1]; rfl)
      have a2 : detachedCaller x.2.1 c ⟨.bridge s j, si, ch, af⟩ = freshCaller x.2.1 ch false := ite_eq_left h1
      rw [a1, a2]
      exact fresh_same false fun h => by cases h
    · have a1 : detachedCaller y.2.1 c' ⟨.bridge s j, si', ch', af'⟩ =
        ⟨ch', c'.poolKey, c'.originalRim, c'.eligible.filter (· ∈ ch'.boundary), 0, false, false⟩ := ite_eq_right (by rw [hel]; simpa using h1)
      have a2 : detachedCaller x.2.1 c ⟨.bridge s j, si, ch, af⟩ =
        ⟨ch, c.poolKey, c.originalRim, c.eligible.filter (· ∈ ch.boundary), 0, false, false⟩ := ite_eq_right h1
      rw [a1, a2]
      exact look_inherit W.names rfl rfl rfl rfl hch.choose.symm hbd ht

theorem root_direction {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    physicalDirection x.2.1 pair.1.outerFlag = physicalDirection x.2.1 x.2.2 ∧ physicalDirection x.2.1 pair.2.outerFlag = physicalDirection x.2.1 x.2.2 := by
  obtain ⟨h1, h2⟩ := P2118.root_loop hp
  have key : ∀ t, P661.OnLoop (markedLoop x) t → physicalDirection x.2.1 t = physicalDirection x.2.1 x.2.2 := by
    intro t ht
    have ht : (ST1.interfaceGraph (Mp x).1.val (Mp x).2).connectedComponentMk t = (ST1.interfaceGraph (Mp x).1.val (Mp x).2).connectedComponentMk x.2.2 := ht
    unfold physicalDirection physicalLoopKey
    rw [ht]
  exact ⟨key _ h1, key _ h2⟩

/-- **Every caller has the same signs in both maps.** -/
theorem sign_eq (T : Twin x y) (hs : Swap x y) (hr : Rooty x) {a : S12.Address} (ha : Here T.W a) :
    (mosaicCaller y a).map (fun d => (d.positive, callerDirection y.2.1 d)) = (mosaicCaller x a).map fun d => (d.positive, callerDirection x.2.1 d) := by
  obtain ⟨d, e, hd, he, -, h0⟩ := ha
  rw [hd, he]
  refine congrArg some ?_
  dsimp only
  have root : ∀ {z : PalmSample} {d : Cl z}, z.2.2.2 = false → (mosaicCaller z [] = some d ∨ mosaicCaller z [0] = some d) →
      (d.positive, callerDirection z.2.1 d) = (true, physicalDirection z.2.1 z.2.2) := by
    intro z d hz h
    obtain ⟨D, hD, -⟩ := P1920.tapes_match P505.ring_law z hz
    obtain ⟨r1, r2⟩ := root_direction hD
    unfold mosaicCaller at h
    rw [hD] at h
    rcases h with h | h
    · obtain rfl := Option.some.inj h
      exact Prod.ext rfl r1
    · obtain rfl := Option.some.inj h
      exact Prod.ext rfl r2
  by_cases h1 : a = []
  · subst h1
    rw [root hs.bit.1 (.inl hd), root hs.bit.2 (.inl he), hs.coin]
  by_cases h2 : a = [0]
  · subst h2
    rw [root hs.bit.1 (.inr hd), root hs.bit.2 (.inr he), hs.coin]
  obtain ⟨s, hs'⟩ := P1596.child_of h1 h2
  rw [hs'] at hd he
  obtain ⟨c, l, g, c1, c2, c3, rfl⟩ := P1596.child_exists hd
  obtain ⟨c', l', g', c1', c2', c3', rfl⟩ := P1596.child_exists he
  rw [T.child_step, c2] at c2'
  obtain rfl := Option.some.inj c2'
  have hc0 : 0 < c.disk.filling.1 := trace_size c1 (by intro h; rw [h] at c3; simp at c3)
  have hP := T.code a.dropLast
  rw [c1, c1'] at hP
  have hE := forall₂_get (T.trace a.dropLast) l
  rw [c3, c3'] at hE
  obtain ⟨z, z1, z2⟩ := P2118.event_at hs.bit.1 c1 c3
  obtain ⟨w, w1, w2⟩ := P2118.event_at hs.bit.2 c1' c3'
  cases hP with
  | some hP =>
    cases hE with
    | some hE =>
      have := congrArg (fun q => q.2.2.1) (look_child hP hc0 z1 z2 w1 w2 hE)
      simp only [look] at this
      rwa [P2118.mode_sign, P2118.mode_sign] at this

theorem reroot_rel {W : Across x.2.1 y.2.1} {D : Dk x} {E : Dk y} (h : DiskRel W.rel D E) (i : ℕ) : DiskRel W.rel (D.rerootAt i) (E.rerootAt i) := by
  obtain ⟨F, f, t, b⟩ := D
  obtain ⟨G, g, u, c⟩ := E
  obtain ⟨h, hr⟩ := h
  dsimp only at h
  subst h
  have hr : ∀ a, W.rel (f a) (g a) := hr
  unfold EmbeddedDisk.rerootAt
  dsimp only
  split_ifs
  · exact ⟨rfl, fun a => hr _⟩
  · exact ⟨rfl, hr⟩

theorem cell_rel (T : Twin x y) {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : Option.Rel (DiskRel T.W.rel) p.terminalCell p'.terminalCell := by
  unfold MosaicPiece.terminalCell
  rw [h.last, h.request, T.fresh]
  have := h.after
  generalize p.after = o at this ⊢
  generalize p'.after = o' at this ⊢
  cases this with
  | none => exact .none
  | @some z w hs =>
    simp only [Option.map_some]
    refine .some ?_
    split_ifs
    · exact hs.rel.1
    · unfold PeelState.pointedDisk
      rw [hs.rel.1.boundary T.W.number, hs.rel.2]
      change DiskRel _ _ (w.disk.rerootAt ((z.disk.boundary.map T.W.names).idxOf (T.W.names z.frame.active)))
      rw [idxOf_map_perm]
      exact reroot_rel hs.rel.1 _

section entries
variable (T : Twin x y) (hs : Swap x y) (hr : Rooty x) {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') (hh : Here T.W p.request.address)
include hs hr h hh

theorem terminal_look : (terminalEntry y p').map (look y) = (terminalEntry x p).map (look x) := by
  have hsg := sign_eq T hs hr hh
  have hc := cell_rel T h
  obtain ⟨d, e, hd, he, hP, h0⟩ := hh
  unfold terminalEntry
  rw [h.request, h.last, hd, he]
  rw [hd, he] at hsg
  generalize p.terminalCell = o at hc ⊢
  generalize p'.terminalCell = o' at hc ⊢
  cases hc with
  | none => rfl
  | @some D E hc =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hP.rel.fresh]
    split_ifs with h1
    · exact congrArg some (look_fresh h1.2 (hP.rel.fresh.trans h1.2) hP.rel.disks.choose.symm (Option.some.inj hsg))
    · exact congrArg some (look_inherit T.W.names rfl rfl rfl rfl hc.choose.symm (disk_rename hc) fun j => hP.rel.targetAt h0 j)

omit hs hr in
theorem sweep_look (k : ℕ) : (sweepEntry y p' k).map (look y) = (sweepEntry x p k).map (look x) := by
  obtain ⟨d, e, hd, he, hP, h0⟩ := hh
  have hE := forall₂_get h.events k
  unfold sweepEntry
  rw [h.request, hd, he]
  cases hx : p.events[k]? with
  | none =>
    cases hy : p'.events[k]? with
    | none => rfl
    | some f => rw [hx, hy] at hE; cases hE
  | some g =>
    obtain ⟨z, w, f, -, -, m1, m2, m3, m4, m5⟩ := h.move k g hx
    rw [m1]
    exact congrArg some (look_child hP h0 m2.loc m3 m2.loc' m4 m5)

theorem signs_look : terminalSign y p' = terminalSign x p := by
  have hsg := sign_eq T hs hr hh
  unfold terminalSign
  rw [h.request]
  split
  · exact hsg
  · rfl
end entries

theorem filter_rel {α β γ : Type*} {R : α → β → Prop} (l : List γ) (f : γ → Option α) (g : γ → Option β) (h : ∀ k, Option.Rel R (f k) (g k)) :
    List.Forall₂ R (l.filterMap f) (l.filterMap g) := by
  induction l with
  | nil => exact .nil
  | cons k l ih =>
    have := h k
    rw [List.filterMap_cons, List.filterMap_cons]
    cases hf : f k <;> cases hg : g k <;> rw [hf, hg] at this
    · exact ih
    · cases this
    · cases this
    · cases this with
      | some h => exact .cons h ih

theorem rel_of_map {α β γ : Type*} {f : α → γ} {g : β → γ} {a : Option α} {b : Option β} (h : b.map g = a.map f) : Option.Rel (fun a b => g b = f a) a b := by
  cases a <;> cases b <;> simp at h
  · exact .none
  · exact .some h

/-- **Modes and fillings are blind for `Swap`.** -/
theorem modes_of {c : FiniteChartCode} (hc : c.Separable) (hs : Swap x y) (hg : Good c P x m) :
    (finiteChartCut c y P m).2.1 = (finiteChartCut c x P m).2.1 ∧ ∀ i, (nuisanceEntry c y P m i).map (·.disk.filling) = (nuisanceEntry c x P m i).map (·.disk.filling) := by
  obtain ⟨T⟩ := swap_twin hs
  have hr := rooty_of hs.bit.1 hs.size
  have H : Reach T c.key.requests := Reach.of_good T hr hg
  have hl := T.pieces (P := P) (m := m) H
  have hkey := (blind_of c hc P m x y hs hg).2
  have hatom : ∀ b, actualBlockAtom c b y P m = actualBlockAtom c b x P m := fun b => congrFun (congrArg Prod.fst hkey) b
  have hh : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, Here T.W p.request.address := fun p hp => H.here (request_mem hp)
  have nui : ∀ i, (nuisanceEntry c y P m i).map (look y) = (nuisanceEntry c x P m i).map (look x) := by
    intro i
    unfold nuisanceEntry
    dsimp only
    by_cases g1 : ∃ g ∈ c.groups, i.unpair.1 ∈ g
    · rw [ite_eq_left g1, ite_eq_left g1]; rfl
    rw [ite_eq_right g1, ite_eq_right g1]
    have h := forall₂_get hl i.unpair.1
    cases h1 : (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
    | none =>
      cases h2 : (finiteMosaicPieces y P c.key.requests m)[i.unpair.1]? with
      | none => rfl
      | some p' => rw [h1, h2] at h; cases h
    | some p =>
      cases h2 : (finiteMosaicPieces y P c.key.requests m)[i.unpair.1]? with
      | none => rw [h1, h2] at h; cases h
      | some p' =>
        rw [h1, h2] at h
        cases h with
        | some h =>
          have hp := hh p (List.mem_of_getElem? h1)
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [h.request]
          split
          · split_ifs
            · exact terminal_look T hs hr h hp
            · rfl
          · have h3 : List.Forall₂ (fun a b => look y b = look x a) ((List.range p.events.length).filterMap (sweepEntry x p))
                ((List.range p'.events.length).filterMap (sweepEntry y p')) := by
              rw [← h.events.length_eq]
              exact filter_rel _ _ _ fun k => rel_of_map (sweep_look T h hp k)
            have h4 := forall₂_get (forall₂_sort h3 (fun a b => a.disk.filling.1 ≥ b.disk.filling.1) (fun a b => a.disk.filling.1 ≥ b.disk.filling.1) (by
              intro a b c d h5 h6
              have h5 : b.disk.filling = a.disk.filling := congrArg Prod.fst h5
              have h6 : d.disk.filling = c.disk.filling := congrArg Prod.fst h6
              rw [h5, h6])) i.unpair.2
            generalize (List.mergeSort ((List.range p.events.length).filterMap (sweepEntry x p)) _)[i.unpair.2]? = o at h4 ⊢
            generalize (List.mergeSort ((List.range p'.events.length).filterMap (sweepEntry y p')) _)[i.unpair.2]? = o' at h4 ⊢
            cases h4 with
            | none => rfl
            | some h4 => exact congrArg some h4
          · rfl
  have blk : ∀ b i, (blockEntry c b y P m i).map (look y) = (blockEntry c b x P m i).map (look x) := by
    intro b i
    unfold blockEntry
    rw [hatom b]
    split_ifs with h1
    · rfl
    dsimp only
    split_ifs with h2
    · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        have h := forall₂_get (rel_filter T hl MosaicRequest.isSweep) s
        change Option.Rel _ (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s) (pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s) at h
        cases h3 : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s with
        | none =>
          cases h4 : pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s with
          | none => rfl
          | some p' => rw [h3, h4] at h; cases h
        | some p =>
          cases h4 : pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s with
          | none => rw [h3, h4] at h; cases h
          | some p' =>
            rw [h3, h4] at h
            cases h with
            | some h => exact sweep_look T h (hh p (List.mem_filter.1 (List.mem_of_getElem? h3)).1) _
    · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        have h := forall₂_get hl s
        cases h3 : (finiteMosaicPieces x P c.key.requests m)[s]? with
        | none =>
          cases h4 : (finiteMosaicPieces y P c.key.requests m)[s]? with
          | none => rfl
          | some p' => rw [h3, h4] at h; cases h
        | some p =>
          cases h4 : (finiteMosaicPieces y P c.key.requests m)[s]? with
          | none => rw [h3, h4] at h; cases h
          | some p' =>
            rw [h3, h4] at h
            cases h with
            | some h => exact terminal_look T hs hr h (hh p (List.mem_of_getElem? h3))
  have sig : ∀ s : ℕ, ((finiteMosaicPieces y P c.key.requests m)[s]?).bind (terminalSign y) = ((finiteMosaicPieces x P c.key.requests m)[s]?).bind (terminalSign x) := by
    intro s
    have h := forall₂_get hl s
    cases h3 : (finiteMosaicPieces x P c.key.requests m)[s]? with
    | none =>
      cases h4 : (finiteMosaicPieces y P c.key.requests m)[s]? with
      | none => rfl
      | some p' => rw [h3, h4] at h; cases h
    | some p =>
      cases h4 : (finiteMosaicPieces y P c.key.requests m)[s]? with
      | none => rw [h3, h4] at h; cases h
      | some p' =>
        rw [h3, h4] at h
        cases h with
        | some h => exact signs_look T hs hr h (hh p (List.mem_of_getElem? h3))
  have sgn : ∀ b i, cutSign c y P m b i = cutSign c x P m b i := by
    intro b i
    cases b with
    | none =>
      simp only [cutSign]
      split_ifs
      · rfl
      · exact sig _
    | some b =>
      simp only [cutSign]
      rw [hatom b]
      split_ifs
      · rfl
      · rfl
      · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
        | none => rfl
        | some s => exact sig s
  refine ⟨funext fun b => funext fun i => ?_, fun i => ?_⟩
  · have he : (cutEntry c y P m b i).map (callerMode y.2.1) = (cutEntry c x P m b i).map (callerMode x.2.1) := by
      have h1 : (cutEntry c y P m b i).map (look y) = (cutEntry c x P m b i).map (look x) := by
        cases b with
        | none => exact nui i
        | some b => exact blk b i
      have h2 := congrArg (Option.map Prod.snd) h1
      rw [Option.map_map, Option.map_map] at h2
      exact h2
    change signedMode _ _ = signedMode _ _
    rw [sgn, he]
  · have h2 := congrArg (Option.map Prod.fst) (nui i)
    rw [Option.map_map, Option.map_map] at h2
    exact h2

/-- What the proof of `P2118` conditions on, apart from the drawing itself: raw key, header, fillings of the entries. -/
theorem header_of {c : FiniteChartCode} (hc : c.Separable) (hs : Swap x y) (hg : Good c P x m) : P2118.headOf c P (y,m) = P2118.headOf c P (x,m) := by
  obtain ⟨h1, h2⟩ := modes_of hc hs hg
  refine Prod.ext ?_ (funext fun i => ?_)
  · unfold P2118.headOf outsideOf
    simp only [h1]
  · have key : ∀ z : PalmSample, P2118.codeSize (P2118.entryCode c P i (z,m)) = ((nuisanceEntry c z P m i).map (·.disk.filling)).map Sigma.fst := by
      intro z
      rw [Option.map_map]
      change ((nuisanceEntry c z P m i).map (·.disk)).map (·.filling.1) = _
      rw [Option.map_map]; rfl
    change P2118.codeSize _ = P2118.codeSize _
    rw [key, key, h2]

end CriticalFK.P2243
