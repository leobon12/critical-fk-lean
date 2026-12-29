import CriticalFK.P2063Defs
import CriticalFK.P2009Sample
import CriticalFK.P911Node
import CriticalFK.P964Law
import CriticalFK.P953Root
import CriticalFK.P489Only
import CriticalFK.P487Attach
import CriticalFK.P1490Chart
import CriticalFK.P2013Draw

/-! P2063: the drawn main exploration of a sample `SeenAt` is the exploration of the root caller (`SameAs`): the drawing is a run of pieces of the
disk, the trace of the caller is one with the same word, and such runs are unique. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2063
open I01 S03 S08 S48 P579 P1491 P2011 P2009

section Pieces
variable {m n : ℕ+} {M : ST1.Decorated m} {M' : ST1.Decorated n}

/-- Two copies of a disk, with the images of flags and sides. -/
structure Copies (h : ST1.FlagSphere M.1.val → ST1.Sphere) (W : ST1.FlagSphere M'.1.val → ST1.Sphere) (F : Filling)
    (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide M') : Prop where
  side : ∀ a, h '' tutteSideTrace M (u a) = W '' tutteSideTrace M' (v a)
  flag : ∀ a t, u a = .inl t → ∃ t', v a = .inl t' ∧ h '' range (ST1.flagInclusion M.1.val t) = W '' range (ST1.flagInclusion M'.1.val t')
  back : ∀ a t', v a = .inl t' → ∃ t, u a = .inl t

theorem paint_flags (D : EmbeddedDisk M) (b : Bool) : (P1374.paint D b).flags = D.flags := rfl
theorem paint_slot {D : EmbeddedDisk M} (h : 0 < D.filling.1) (b : Bool) (i : ℕ) : (P1374.paint D b).slotTrace i = D.slotTrace i := by
  obtain ⟨a, ha⟩ := P490.bd_exists D.filling.2 h i
  rw [P1487.slotTrace_some (E := P1374.paint D b) (a := a) ha, P1487.slotTrace_some ha]; rfl
theorem paint_cell {D : EmbeddedDisk M} (h : 0 < D.filling.1) (b : Bool) : (P1374.paint D b).cell = D.cell := by
  have : ∀ D : EmbeddedDisk M, 0 < D.filling.1 → D.cell = (⋃ t ∈ D.flags, range (ST1.flagInclusion M.1.val t)) ∪ D.edgeSkeleton := fun D h => by
    unfold EmbeddedDisk.cell
    refine union_eq_self_of_subset_right ?_
    rintro _ ⟨h0, -⟩; omega
  rw [this _ h, this (P1374.paint D b) h]; rfl

/-- The same piece in both copies. -/
theorem Copies.twin {h : ST1.FlagSphere M.1.val → ST1.Sphere} {W : ST1.FlagSphere M'.1.val → ST1.Sphere} {F : Filling}
    {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide M'} (H : Copies h W F u v) {D : EmbeddedDisk M} {D' : EmbeddedDisk M'}
    (hD : P506.DiskGeometry D) (hD' : ∃ b, P506.DiskGeometry (P1374.paint D' b)) {Q : Piece F}
    (h1 : ∃ e : D.filling = Q.filling, ∀ a, D.dart a = u (Q.dart (e ▸ a))) (h2 : ∃ e : D'.filling = Q.filling, ∀ a, D'.dart a = v (Q.dart (e ▸ a))) :
    Twin h W 0 D D' := by
  obtain ⟨b, hb⟩ := hD'
  obtain ⟨G, d, an, bl⟩ := D
  obtain ⟨G', d', an', bl'⟩ := D'
  obtain ⟨Qf, Qd⟩ := Q
  obtain ⟨e, h1⟩ := h1; obtain ⟨e', h2⟩ := h2
  dsimp only at e e' h1 h2
  subst e; subst e'
  refine ⟨rfl, fun hp i => ?_, fun hp => ?_⟩
  · obtain ⟨a, ha⟩ := P490.bd_exists G'.2 hp i
    rw [P1487.slotTrace_some (E := ⟨G', d, an, bl⟩) (a := a) ha, P1487.slotTrace_some (E := ⟨G', d', an', bl'⟩) (i := i + 0) (a := a) ha]
    change h '' tutteSideTrace M (d a) = W '' tutteSideTrace M' (d' a)
    rw [h1, h2]; exact H.side _
  · have c0 : ∀ {l : ℕ+} {L : ST1.Decorated l} (D : EmbeddedDisk L), 0 < D.filling.1 →
        D.cell = (⋃ t ∈ D.flags, range (ST1.flagInclusion L.1.val t)) ∪ D.edgeSkeleton := fun D h => by
      unfold EmbeddedDisk.cell
      refine union_eq_self_of_subset_right ?_
      rintro _ ⟨h0, -⟩; omega
    rw [c0 _ hp, c0 (⟨G', d', an', bl'⟩ : EmbeddedDisk M') hp, image_union, image_union]
    congr 1
    · have f1 := (P1487.good hD).flags_iff
      have f2 : ∀ t, t ∈ (⟨G', d', an', bl'⟩ : EmbeddedDisk M').flags ↔ _ := (P1487.good hb).flags_iff
      ext z; simp only [image_iUnion, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨t, ht, hz⟩
        obtain ⟨a, ha⟩ := (f1 t).1 ht
        have ha' := (h1 a).symm.trans ha
        obtain ⟨t', e1, e2⟩ := H.flag _ _ ha'
        exact ⟨t', (f2 t').2 ⟨a, (h2 a).trans e1⟩, e2 ▸ hz⟩
      · rintro ⟨t', ht', hz⟩
        obtain ⟨a, ha⟩ := (f2 t').1 ht'
        have ha' := (h2 a).symm.trans ha
        obtain ⟨t, e0⟩ := H.back _ _ ha'
        obtain ⟨s, e1, e2⟩ := H.flag _ _ e0
        cases e1.symm.trans ha'
        exact ⟨t, (f1 t).2 ⟨a, (h1 a).trans e0⟩, e2 ▸ hz⟩
    · unfold EmbeddedDisk.edgeSkeleton
      rw [image_iUnion, image_iUnion]
      refine iUnion_congr fun a => ?_
      change h '' tutteSideTrace M (d a) = W '' tutteSideTrace M' (d' a)
      rw [h1, h2]; exact H.side _

theorem run_lengths {F : Filling} {P : Piece F} {b : SideLengths} {w : List F14.Step} {L : List (Piece F)} (h : Run F P b w L) :
    (runLengths b w).isSome := by
  induction h with
  | stop => simp [runLengths]
  | step T b c a w l C E hT hc hC h hr ih => simpa [runLengths, hc] using ih

/-- **A drawing is a run of pieces.** -/
theorem drawn_run {G : DrawnTrace M} {l : List (F14.Step × Filling)} (hG : Good G l) {F : Filling} (u : DiskDart F.2 → TutteSide M) :
    ∀ (r k : ℕ), k + r = l.length → ∀ (P : Piece F) (b : SideLengths), Fit u (G.state k) P → P.filling.1 = b.perimeter →
      (runLengths b ((l.map Prod.fst).drop k)).isSome →
      ∃ L, Run F P b ((l.map Prod.fst).drop k) L ∧ ∀ i, k + i < l.length → ∃ Q, L[i]? = some Q ∧ Fit u (G.child (k+i)) Q := by
  intro r
  induction r with
  | zero =>
    intro k hk P b _ hb _
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨[P], .stop P b hb, fun i hi => by omega⟩
  | succ r ih =>
    intro k hk P b hP hb hs
    have hkl : k < l.length := by omega
    have hx : l[k]? = some l[k] := List.getElem?_eq_getElem hkl
    have hd : (l.map Prod.fst).drop k = l[k].1 :: (l.map Prod.fst).drop (k+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hkl)]; simp
    rw [hd] at hs ⊢
    simp only [runLengths] at hs
    cases hc : lengthStep b l[k].1 with
    | none => simp [hc] at hs
    | some b' =>
      rw [hc] at hs
      have hfill : (G.state k).filling = P.filling := congrArg EmbeddedDisk.filling hP
      have hp2 : 2 ≤ (G.state k).filling.1 := by rw [hfill, hb]; unfold SideLengths.perimeter; omega
      obtain ⟨κ, ρ, D⟩ := step_data (hG.geo k hkl.le) hp2 (hG.step k _ hx)
      -- read the state as the piece
      have key : ∀ (T : EmbeddedDisk M) (hT : Fit u T P) (C E : EmbeddedDisk M) (κ : DiskDart C.filling.2 → DiskDart T.filling.2)
          (ρ : DiskDart E.filling.2 → DiskDart T.filling.2), P2009.StepData T l[k].1 C E κ ρ →
          ∃ C' E' : Piece P.filling, Attach P.filling l[k].1 C' E' ∧ Fit u C (P.under C') ∧ Fit u E (P.under E') := by
        intro T hT C E κ ρ D
        obtain ⟨f, d, an, bl⟩ := T
        unfold Fit at hT
        cases hT
        exact ⟨⟨C.filling, κ⟩, ⟨E.filling, ρ⟩, D.attach, Fit.of D.child, Fit.of D.next⟩
      obtain ⟨C', E', hA, hC, hE⟩ := key _ hP _ _ κ ρ D
      have hper' : E'.filling.1 = b'.perimeter := P487.attach_survivor hA hb hc
      obtain ⟨L, h1, h2⟩ := ih (k+1) (by omega) (P.under E') b' hE hper' hs
      refine ⟨P.under C' :: L, .step P b b' _ _ L C' E' hb hc (P490.attach_child hA) hA h1, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨_, rfl, hC⟩
      | succ i =>
        obtain ⟨Q, h3, h4⟩ := h2 i (by omega)
        exact ⟨Q, h3, by rwa [show k + (i+1) = k + 1 + i by omega]⟩
end Pieces

section Callers
variable {k : ℕ} {x : FiniteSample k}

theorem caller_split {c : FanCaller (ST1.representative x.1.1)} (hc : P656.CallerValid c) {t : ℕ}
    (ht : 1 ≤ t ∧ t < c.disk.filling.1) (h : c.target x = c.disk.boundary[(c.sourceIndex + t) % c.disk.filling.1]?) :
    callerSplit x c = ⟨t - 1, c.disk.filling.1 - 1 - t⟩ := by
  have hl := P656.boundary_length c.disk
  have hn := P656.boundary_nodup c.disk hc.1
  have hs : c.sourceIndex < c.disk.filling.1 := hc.2.2.resolve_right (by omega)
  have hm : (c.sourceIndex + t) % c.disk.filling.1 < c.disk.boundary.length := by rw [hl]; exact Nat.mod_lt _ (by omega)
  unfold callerSplit
  rw [h, List.getElem?_eq_getElem hm, Option.getD_some, hn.idxOf_getElem _ hm]
  have h1 := P953.frameAt_lengths c.disk.boundary (s := c.sourceIndex) (t := t) (by omega) (by omega) (by omega)
  rw [hl] at h1
  exact h1

/-- Every detached disk is the disk of a caller at depth one below. -/
theorem kid_address {z : PalmSample} {red : Bool} {c : FanCaller (ST1.representative z.2.1.1.1)} (hc : IsRoot z red c) {ev}
    (he : ev ∈ callerTrace z.2.1 c) : ∃ i d, IsKid z red i d ∧ d.disk = ev.child := by
  have h1 : detachedCaller z.2.1 c ev ∈ callerChildren z.2.1 c := by
    unfold callerChildren
    rw [List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem he)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
  refine ⟨i, detachedCaller z.2.1 c ev, ?_, ?_⟩
  · unfold IsKid
    unfold IsRoot at hc
    cases red <;> simp only [sideAddress, finiteCaller, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc ⊢ <;>
      obtain ⟨q, h2, h3⟩ := hc <;> refine ⟨q, h2, ?_⟩ <;>
      simp only [Option.some.injEq, descendCaller] at h3 ⊢ <;> subst h3 <;> rw [hi] <;> rfl
  · unfold detachedCaller
    cases ev.step with
    | face => rfl
    | bridge => dsimp only; split_ifs <;> rfl

/-- **The drawn main exploration is the exploration of the root caller.** -/
theorem seen_same {κ : ℝ} {red : Bool} {k : ℕ} {M : ST1.F (ST4.size k)} {m m' : ST1.MarkTriple (ST1.representative M).1.val} {u u' : Seeds}
    {t t' : ST1.Flag (ST4.size k)} {y : TargetedSample} (hs : SeenAt κ red k M m m' u u' t t' y) {J : JoinedDisk y.main.1 y.main.2}
    {h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere} (hJ : Coloured.joinedAt red y.main.2 = some J)
    (hc : ChartFor red (palm k M m' u' t') y J h) :
    ∃ c, IsRoot (palm k M m u t) red c ∧ SameAs κ (drawnMain red y J) y.target h (k := k) (⟨M, m⟩, u) c (zPlace (palm k M m u t)) := by
  obtain ⟨hclose, htar, c, q, hfin, hq, hmain, ⟨r, hr, hd⟩, ht, hsome, hw⟩ := hs
  obtain ⟨q', hq', e, he1, he2, he3, -, he5, he4⟩ := hc.disk
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  have hv := P964.finite_valid hfin
  have hgeo := P1742.geo (P1491.joinedAt_exact hJ)
  obtain ⟨T₀, coins, x₀, s1, s2, s3, l1, l2⟩ := y
  dsimp only at *
  subst hmain
  have hF0 : 0 < (cutSide red q).filling.1 := by omega
  have hid : ∀ a, e a = a := P489.auto_id (cutSide red q).filling.2 e he1 he2 (fun hp => by
    have h1 := P489.slot_spec (cutSide red q).filling.2 hp 0
    rw [h1] at he3; exact Option.some.inj (he3.trans h1))
  have hK : c.disk.filling.1 = (cutSide red q).filling.1 := hr.1.symm
  have hsplit : callerSplit (k := k) (⟨M, m⟩, u) c = ⟨x₀ - 1, (cutSide red q).filling.1 - 1 - x₀⟩ := by
    rw [caller_split (x := (⟨M, m⟩, u)) hv (t := x₀) (by rw [hK]; exact htar) (by rw [hK]; exact ht), hK]
  -- the drawing
  obtain ⟨hgood, h0, -⟩ := targeted_good (T := Coloured.interiorAt red J) hgeo (tr := (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample).trace) (F := (cutSide red q).filling) (x := x₀) (c := coins) rfl rfl
  change Good (drawnMain red (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample) J) (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample).trace.steps at hgood
  change (drawnMain red (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample) J).state 0 = _ at h0
  -- both copies
  let v : DiskDart (cutSide red q).filling.2 → TutteSide (ST1.representative M) := fun a => c.disk.dart (r a)
  obtain ⟨W, hW⟩ : ∃ W : ST1.FlagSphere (ST1.representative M).1.val ≃ₜ ST1.Sphere, ∀ p, W p = ST4.uniformization (ST1.representative M).1 m' p := by
    obtain ⟨f, hf⟩ := P266.uniformization_eq (ST1.representative M).1
    exact ⟨P266.normed f m', fun p => (hf m' p).symm⟩
  have hWz : (fun p => W p) = zPlace (palm k M m' u' t') := funext hW
  have hv' : ∀ a, (cutSide red q).dart (e a) = v a := fun a => (congrArg _ (hid a)).trans (hd a)
  obtain ⟨bc, hbc⟩ := P2003.caller_geometry _ _ hfin
  have hcop : Copies h W (cutSide red q).filling (Coloured.interiorAt red J).dart v := by
    have hcr : ∀ a, (∃ t, (Coloured.interiorAt red J).dart a = .inl t) ↔ ∃ t, v a = .inl t := fun a =>
      (hgeo.crossed a).symm.trans ((hr.2.2.2.1 a).trans (hbc.crossed (r a)))
    refine ⟨fun a => ?_, fun a t hat => ?_, fun a t' hat => (hcr a).2 ⟨t', hat⟩⟩
    · rw [← hv', show (W : _ → ST1.Sphere) = zPlace (palm k M m' u' t') from hWz]; exact he4 a
    · obtain ⟨t', ht'⟩ := (hcr a).1 ⟨t, hat⟩
      refine ⟨t', ht', ?_⟩
      have h1 := he5 a t t' hat ((hv' a).trans ht')
      rw [← range_comp, ← range_comp]
      exact congrArg range (funext fun p => (h1 p).trans (hW _).symm)
  -- the two runs
  obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.1 hsome
  have hroot := P656.caller_initial_root (x := (⟨M, m⟩, u)) hv ht₀ hr
  have hval := P656.caller_initial (x := (⟨M, m⟩, u)) hv ht₀
  obtain ⟨L, hL1, hL2⟩ := P911.fit_run (x := (⟨M, m⟩, u)) (6*(k+1)+1) _ hval (cutSide red q).filling (wholePiece (cutSide red q).filling) r hroot v fun _ => rfl
  have htr : callerTrace (k := k) (⟨M, m⟩, u) c = peelTrace (⟨M, m⟩, u) (6*(k+1)+1) ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t₀)⟩ := by
    simp only [callerTrace, ht₀, routeTrace]
  have hsp : callerSplit (k := k) (⟨M, m⟩, u) c = (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t₀)).lengths := by
    simp only [callerSplit, ht₀, Option.getD_some]
  have hword : (peelTrace (⟨M, m⟩, u) (6*(k+1)+1) ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t₀)⟩).map (·.step) =
      (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample).trace.steps.map Prod.fst := by rw [← htr]; exact hw.symm
  rw [hword, ← hsp, hsplit] at hL1
  rw [← htr] at hL2
  have hper : (cutSide red q).filling.1 = (⟨x₀ - 1, (cutSide red q).filling.1 - 1 - x₀⟩ : SideLengths).perimeter := by unfold SideLengths.perimeter; dsimp only; omega
  obtain ⟨L', hL3, hL4⟩ := drawn_run hgood (Coloured.interiorAt red J).dart _ 0 (Nat.zero_add _) (wholePiece (cutSide red q).filling) ⟨x₀ - 1, (cutSide red q).filling.1 - 1 - x₀⟩
    (by rw [h0]; rfl) hper (run_lengths hL1)
  rw [List.drop_zero] at hL3
  obtain rfl : L = L' := P489.run_unique hL1 hL3
  have hroot' : IsRoot (palm k M m' u' t') red (freshCaller (k := k) (⟨M, m'⟩, u') (cutSide red q) true) := by
    unfold IsRoot
    cases red <;> simp only [sideAddress, finiteCaller, Option.bind_eq_bind, hq] <;> rfl
  obtain ⟨b₁, hb₁⟩ := P2003.caller_geometry _ _ hroot'
  have h1 := hcop.twin (D := Coloured.interiorAt red J) (D' := cutSide red q) hgeo ⟨b₁, hb₁⟩ (Q := wholePiece (cutSide red q).filling) ⟨rfl, fun _ => rfl⟩
    ⟨rfl, fun a => (congrArg _ (hid a)).symm.trans (hv' a)⟩
  have hp : 0 < (cutSide red q).filling.1 := hF0
  have hpc : 0 < c.disk.filling.1 := by rw [hK]; exact hF0
  have hslot : ∀ i, (cutSide red q).slotTrace i = c.disk.slotTrace (i + c.sourceIndex) := fun i => by
    have h2 : ∀ i < (cutSide red q).filling.1, (cutSide red q).slotTrace i = c.disk.slotTrace (i + c.sourceIndex) := fun i hi => by
      have h3 := hr.2.2.2.2 i hi
      obtain ⟨a, ha⟩ := P490.bd_exists (cutSide red q).filling.2 hF0 i
      rw [ha, Option.map_some, P160.boundary_mod] at h3
      rw [P1487.slotTrace_some ha, P1487.slotTrace_some h3.symm, hd]
    have h4 := h2 (i % (cutSide red q).filling.1) (Nat.mod_lt _ hF0)
    have h5 : ∀ (D : EmbeddedDisk (ST1.representative M)) (i j : ℕ), i % D.filling.1 = j % D.filling.1 → D.slotTrace i = D.slotTrace j := fun D i j hij => by
      unfold EmbeddedDisk.slotTrace
      rw [← P160.boundary_mod D.filling.2 i, hij, P160.boundary_mod]
    rw [h5 _ i (i % (cutSide red q).filling.1) (Nat.mod_mod _ _).symm, h4]
    exact h5 _ _ _ (by rw [hK, Nat.mod_add_mod])
  have hcell : (cutSide red q).cell = c.disk.cell := by
    have h2 := (reroot_same (K₀ := P1374.paint (cutSide red q) b₁) (K := P1374.paint c.disk bc) hb₁ hbc hr.1 hpc (ε := r) hd).1
    rwa [paint_cell hp, paint_cell hpc] at h2
  refine ⟨c, hfin, ⟨by rw [h0]; exact hc.cont, by rw [h0]; exact hc.inj, by rw [h0]; rfl, htar, hw, hsplit.symm,
    ⟨P1374.paint (cutSide red q) b₁, hb₁, hK.symm, by rw [paint_cell hp, hcell], fun i => by rw [paint_slot hp, hslot]⟩, ⟨W, fun p => ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [dist_comm, hW]; exact hclose p
  · rw [h0]
    exact ⟨hK.symm, fun _ i => by rw [h1.slot hF0 i, add_zero, hslot], fun _ => by rw [h1.cell hF0, hcell]⟩
  · rw [h0]; intro t ht; rw [show (W : _ → ST1.Sphere) = zPlace (palm k M m' u' t') from hWz]; exact hc.flags t ht
  · rw [h0]; intro a; rw [show (W : _ → ST1.Sphere) = zPlace (palm k M m' u' t') from hWz]; exact hc.sides a
  · intro i ev hev
    have hi : i < (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample).trace.steps.length := by
      have h1 := congrArg List.length hword
      rw [← htr, List.length_map, List.length_map] at h1
      rw [← h1]; exact (List.getElem?_eq_some_iff.1 hev).1
    obtain ⟨g, h1, h2⟩ := hL2 i ev hev
    obtain ⟨Q, h3, h4⟩ := hL4 i (by omega)
    rw [Nat.zero_add] at h4
    have hQ : Q = ⟨ev.child.filling, g⟩ := (Option.some.inj (h1.symm.trans h3)).symm
    subst hQ
    obtain ⟨i', d, h5, h6⟩ := kid_address hfin (List.mem_of_getElem? hev)
    refine ⟨hcop.twin (Q := ⟨ev.child.filling, g⟩) (hgood.geoC i) (by rw [← h6]; exact P2003.caller_geometry _ _ h5) ?_ ⟨rfl, fun a => (h2 a).symm⟩, fun _ => ?_⟩
    · generalize (drawnMain red (⟨(cutSide red q).filling, coins, x₀, s1, s2, s3, l1, l2⟩ : TargetedSample) J).child i = D at h4
      obtain ⟨f, d', an, bl⟩ := D
      unfold Fit at h4; cases h4; exact ⟨rfl, fun _ => rfl⟩
    · exact (P2013.drew_main hJ).child_sub hi

theorem scene_same {κ : ℝ} {red : Bool} {x : PalmSample} {w : PalmSample × TargetedSample} (hs : Seen κ red x w) {J : JoinedDisk w.2.main.1 w.2.main.2}
    {h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere} (hJ : Coloured.joinedAt red w.2.main.2 = some J)
    (hc : ChartFor red w.1 w.2 J h) : ∃ c, IsRoot x red c ∧ SameAs κ (drawnMain red w.2 J) w.2.target h x.2.1 c (zPlace x) := by
  obtain ⟨k, M, m, m', u, u', t, t', y, rfl, rfl, hs⟩ := hs
  exact seen_same hs hJ hc
end Callers
end CriticalFK.P2063
#print axioms CriticalFK.P2063.seen_same
