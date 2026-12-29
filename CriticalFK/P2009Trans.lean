import CriticalFK.P2009Phi
import CriticalFK.P2009Mirror

/-! P2009: one exploration drawn in two spheres, with equal or with exchanged colours: ONE map between the two cells which is linear (or a
reflection) on each flag and carries all pieces of the first drawing to those of the second one (`Trans`, `trans_exists`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open ST1 I01 S03 S08 P490 P506

variable {m n : ℕ+} {M : Decorated m} {N : Decorated n}

def gt (tw : Bool) (p : Triangle) : Triangle := if tw then P1817.turn p else p

/-- `Φ` carries the drawing `G` to the drawing `G'`. -/
structure Trans (G : DrawnTrace M) (G' : DrawnTrace N) (K : EmbeddedDisk M) (K' : EmbeddedDisk N) (tw : Bool)
    (Φ : FlagSphere M.1.val → FlagSphere N.1.val) : Prop where
  cont : ContinuousOn Φ K.cell
  inj : InjOn Φ K.cell
  cell : Φ '' K.cell = K'.cell
  flag : ∀ t ∈ K.flags, ∃ t' ∈ K'.flags, t'.2 = (t.2 ^^ tw) ∧ ∀ p, Φ (flagInclusion M.1.val t p) = flagInclusion N.1.val t' (gt tw p)
  side : ∀ a, ∃ a', Φ '' tutteSideTrace M (K.dart a) = tutteSideTrace N (K'.dart a')
  slot : ∀ i, Φ '' K.slotTrace i = K'.slotTrace i
  arc : ∀ o S, Φ '' K.arc o S = K'.arc o S
  trunk : ∀ U, Φ '' G.trunk U = G'.trunk U
  born : ∀ U, Φ '' G.born U = G'.born U
  frontier : ∀ k S, Φ '' G.frontier k S = G'.frontier k S
  last : Φ '' G.last.cell = G'.last.cell

theorem vertex_corner {T : EmbeddedDisk M} {T' : EmbeddedDisk N} (hT' : DiskGeometry T') (hF : Faith T) (_ : T.filling = T'.filling)
    (v : DiskDart T.filling.2 → TutteSide N) (hv : T' = ⟨T.filling, v, T'.anchor, T'.blue⟩) {a c}
    (h : sideOrigin M (T.dart a) = sideOrigin M (T.dart c)) : sideOrigin N (v a) = sideOrigin N (v c) := by
  have h1 := hT'.turn
  rw [hv] at h1
  exact P487.vertex_factor T.filling.2 (fun a => sideOrigin N (v a)) h1 (hF _ _ h)

theorem refit (T : EmbeddedDisk M) {F : S08.Filling} (h : T.filling = F) : ∃ v : DiskDart F.2 → TutteSide M, T = ⟨F, v, T.anchor, T.blue⟩ := by
  obtain ⟨f, v, a, b⟩ := T
  subst h; exact ⟨v, rfl⟩

theorem phi_side {F : S08.Filling} {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s s' b} (h : P1490.Pair F u v s s' b) (a) :
    P1490.phi F u v s' '' tutteSideTrace M (u a) = tutteSideTrace N (v a) := h.image_side a

/-- Equal colours. -/
theorem trans_same {G : DrawnTrace M} {G' : DrawnTrace N} {F : S08.Filling} {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N}
    {s s' b} (h : P1490.Pair F u v s s' b) (H : Both F u v G G') :
    Trans G G' ⟨F, u, s, b⟩ ⟨F, v, s', b⟩ false (P1490.phi F u v s') := by
  have hr : Rel u v false (⟨F, u, s, b⟩ : EmbeddedDisk M) ⟨F, v, s', b⟩ :=
    ⟨⟨S48.wholePiece F, rfl, rfl, fun hz => absurd hz h.pos.ne'⟩, by cases b <;> rfl⟩
  refine ⟨h.cont, h.inj, h.image_cell, fun t ht => ?_, fun a => ⟨a, h.image_side a⟩, hr.slot h, hr.arc h, H.trunk h, H.born h, H.frontier h,
    H.last.1.cell h H.last.2.1 H.last.2.2⟩
  obtain ⟨a, t', h1, h2, h3⟩ := hr.flag_in h h.left ht
  exact ⟨t', (hr.flags h h.left h.right h3).1 ht, by rw [(h.kind h3).1, Bool.xor_false], fun p => h.phi_eq h3 (.inl ⟨a, h1⟩)⟩

/-! ### The mirror image of a drawing -/

section Mir
variable {x y : Decorated n} (μ : P1817.Mirror x y)

def mirG (G : DrawnTrace x) : DrawnTrace y := ⟨G.trace, G.states.map (Prod.map (mir μ) (mir μ)), mir μ G.last⟩

theorem mirG_state (G : DrawnTrace x) (k : ℕ) : (mirG μ G).state k = mir μ (G.state k) := by
  unfold DrawnTrace.state mirG
  rw [List.getElem?_map]
  cases G.states[k]? <;> rfl

theorem mirG_child (G : DrawnTrace x) (k : ℕ) : (mirG μ G).child k = mir μ (G.child k) := by
  unfold DrawnTrace.child mirG
  rw [List.getElem?_map]
  cases G.states[k]? <;> rfl

theorem mirG_exposed (G : DrawnTrace x) (hG : ∀ k, DiskGeometry (G.state k)) (hC : ∀ k, DiskGeometry (G.child k)) (k : ℕ) :
    μ.conf '' G.exposed k = (mirG μ G).exposed k := by
  unfold DrawnTrace.exposed
  simp only [mirG_state, mirG_child]
  rw [image_union, image_union, mir_slot, mir_slot, image_iUnion₂]
  congr 2
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨t, ht, hz⟩
    refine ⟨μ.Q t, ⟨(mir_flags μ (hG _) t).2 ht.1, fun hh => ht.2 (hh.imp (mir_flags μ (hC _) t).1 (mir_flags μ (hG _) t).1)⟩, ?_⟩
    rwa [conf_range] at hz
  · rintro ⟨t, ht, hz⟩
    obtain ⟨t, rfl⟩ := μ.Q.surjective t
    exact ⟨t, ⟨(mir_flags μ (hG _) t).1 ht.1, fun hh => ht.2 (hh.imp (mir_flags μ (hC _) t).2 (mir_flags μ (hG _) t).2)⟩, by rwa [conf_range]⟩

/-- A drawing and its mirror image. -/
theorem trans_mir (G : DrawnTrace x) (hG : ∀ k, DiskGeometry (G.state k)) (hC : ∀ k, DiskGeometry (G.child k)) (hL : DiskGeometry G.last)
    {K : EmbeddedDisk x} (hK : DiskGeometry K) : Trans G (mirG μ G) K (mir μ K) true μ.conf where
  cont := μ.conf.continuous.continuousOn
  inj := μ.conf.injective.injOn
  cell := mir_cell μ hK
  flag t ht := ⟨μ.Q t, (mir_flags μ hK t).2 ht, by rw [μ.bit, Bool.xor_true], fun p => μ.conf_apply t p⟩
  side a := ⟨a, mir_trace μ _⟩
  slot := mir_slot μ K
  arc o S := by
    unfold EmbeddedDisk.arc
    dsimp only
    rw [image_iUnion₂]
    exact iUnion₂_congr fun i _ => mir_slot μ K i
  trunk U := by
    unfold DrawnTrace.trunk
    rw [image_iUnion₂]
    exact iUnion₂_congr fun k _ => mirG_exposed μ G hG hC k
  born U := by
    unfold DrawnTrace.born
    rw [image_iUnion₂]
    exact iUnion₂_congr fun k _ => by rw [mirG_child]; exact mir_cell μ (hC k)
  frontier k S := by
    unfold DrawnTrace.frontier
    rw [image_iUnion₂, mirG_state]
    exact iUnion₂_congr fun i _ => mir_slot μ _ i
  last := mir_cell μ hL
end Mir

theorem Trans.comp {k : ℕ+} {L : Decorated k} {G : DrawnTrace L} {G' : DrawnTrace M} {G'' : DrawnTrace N} {K : EmbeddedDisk L}
    {K' : EmbeddedDisk M} {K'' : EmbeddedDisk N} {Φ Ψ} (h : Trans G G' K K' true Φ) (h' : Trans G' G'' K' K'' false Ψ) :
    Trans G G'' K K'' true (Ψ ∘ Φ) where
  cont := h'.cont.comp h.cont fun z hz => h.cell ▸ mem_image_of_mem Φ hz
  inj := h'.inj.comp h.inj fun z hz => h.cell ▸ mem_image_of_mem Φ hz
  cell := by rw [image_comp, h.cell, h'.cell]
  flag t ht := by
    obtain ⟨t', h1, h2, h3⟩ := h.flag t ht
    obtain ⟨t'', h4, h5, h6⟩ := h'.flag t' h1
    exact ⟨t'', h4, by rw [h5, h2, Bool.xor_false], fun p => (congrArg Ψ (h3 p)).trans (h6 _)⟩
  side a := by
    obtain ⟨a', h1⟩ := h.side a
    obtain ⟨a'', h2⟩ := h'.side a'
    exact ⟨a'', by rw [image_comp, h1, h2]⟩
  slot i := by rw [image_comp, h.slot, h'.slot]
  arc o S := by rw [image_comp, h.arc, h'.arc]
  trunk U := by rw [image_comp, h.trunk, h'.trunk]
  born U := by rw [image_comp, h.born, h'.born]
  frontier k S := by rw [image_comp, h.frontier, h'.frontier]
  last := by rw [image_comp, h.last, h'.last]

theorem mir_faith {x y : Decorated n} (μ : P1817.Mirror x y) {K : EmbeddedDisk x} (h : Faith K) : Faith (mir μ K) := fun a b hab => by
  have h1 : sideOrigin y (mirSide μ (K.dart a)) = sideOrigin y (mirSide μ (K.dart b)) := hab
  rw [← mir_origin, ← mir_origin] at h1
  exact h a b (μ.conf.injective h1)

theorem trans_eq {G : DrawnTrace M} {G' : DrawnTrace N} {l : List (F14.Step × S08.Filling)} (hG : Good G l) (hG' : Good G' l)
    (ht : G.trace = G'.trace) {F : S08.Filling} (hF : 0 < F.1) {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s s' b}
    (h0 : G.state 0 = ⟨F, u, s, b⟩) (h0' : G'.state 0 = ⟨F, v, s', b⟩) (hf : Faith (G.state 0)) (hf' : Faith (G'.state 0)) :
    ∃ Φ, Trans G G' ⟨F, u, s, b⟩ ⟨F, v, s', b⟩ false Φ := by
  have g0 := hG.geo 0 (Nat.zero_le _)
  have g0' := hG'.geo 0 (Nat.zero_le _)
  rw [h0] at g0 hf
  rw [h0'] at g0' hf'
  have hp : P1490.Pair F u v s s' b := ⟨g0, g0', fun a c => ⟨fun h => vertex_corner (T' := ⟨F, v, s', b⟩) g0' hf rfl v rfl h,
    fun h => vertex_corner (T' := ⟨F, u, s, b⟩) g0 hf' rfl u rfl h⟩, hF⟩
  have hr : Rel u v false (G.state 0) (G'.state 0) := by
    rw [h0, h0']
    exact ⟨⟨S48.wholePiece F, rfl, rfl, fun hz => absurd hz hF.ne'⟩, by cases b <;> rfl⟩
  obtain ⟨r1, r2, r3⟩ := hG.rel hG' hr
  have geoL : DiskGeometry G.last := hG.last ▸ hG.geo _ le_rfl
  have geoL' : DiskGeometry G'.last := hG'.last ▸ hG'.geo _ le_rfl
  refine ⟨_, trans_same hp ⟨ht, fun k => ?_, fun k => ⟨hG.geoC k, hG'.geoC k⟩, fun k => ?_, r2, r3, geoL, geoL'⟩⟩
  · rcases Nat.le_total k l.length with hk | hk
    · exact ⟨hG.geo k hk, hG'.geo k hk⟩
    · rw [hG.lateS k hk, hG'.lateS k hk]; exact ⟨geoL, geoL'⟩
  · rcases Nat.le_total k l.length with hk | hk
    · exact r1 k hk
    · rw [hG.lateS k hk, hG'.lateS k hk]; exact r3

theorem Good.all {G : DrawnTrace M} {l : List (F14.Step × S08.Filling)} (hG : Good G l) :
    DiskGeometry G.last ∧ ∀ k, DiskGeometry (G.state k) := by
  have geoL : DiskGeometry G.last := hG.last ▸ hG.geo _ le_rfl
  refine ⟨geoL, fun k => ?_⟩
  rcases Nat.le_total k l.length with hk | hk
  · exact hG.geo k hk
  · rw [hG.lateS k hk]; exact geoL

/-- **One exploration in two spheres.** -/
theorem trans_exists {G : DrawnTrace M} {G' : DrawnTrace N} {l : List (F14.Step × S08.Filling)} (hG : Good G l) (hG' : Good G' l)
    (ht : G.trace = G'.trace) (hF : 0 < (G.state 0).filling.1) (he : (G'.state 0).filling = (G.state 0).filling)
    (hf : Faith (G.state 0)) (hf' : Faith (G'.state 0)) : ∃ tw Φ, Trans G G' (G.state 0) (G'.state 0) tw Φ := by
  obtain ⟨v, hv⟩ := refit (G'.state 0) he
  by_cases hb : (G'.state 0).blue = (G.state 0).blue
  · obtain ⟨Φ, h⟩ := trans_eq hG hG' ht (F := (G.state 0).filling) hF (u := (G.state 0).dart) (v := v) (s := (G.state 0).anchor)
      (s' := (G'.state 0).anchor) (b := (G.state 0).blue) rfl (by rw [← hb]; exact hv) hf hf'
    refine ⟨false, Φ, ?_⟩
    rw [hv, hb]; exact h
  · have hb : (G'.state 0).blue = !(G.state 0).blue := by revert hb; cases (G'.state 0).blue <;> cases (G.state 0).blue <;> simp
    obtain ⟨μ⟩ := P1817.mirror_dual M
    obtain ⟨geoL, geoA⟩ := hG.all
    obtain ⟨geoL', geoA'⟩ := hG'.all
    have t1 := trans_mir μ G geoA hG.geoC geoL (geoA 0)
    -- the first drawing on the right, the mirror image on the left
    have hr : Rel v (G.state 0).dart true (G'.state 0) (G.state 0) := by
      refine ⟨⟨S48.wholePiece _, hv, rfl, fun hz => absurd hz hF.ne'⟩, ?_⟩
      rw [hb]; cases (G.state 0).blue <;> rfl
    obtain ⟨r1, r2, r3⟩ := hG'.rel hG hr
    have g0 := mir_geometry μ (geoA 0)
    have g0' := geoA' 0
    rw [hv, hb] at g0'
    have e0 : (mir μ (G.state 0)) = ⟨(G.state 0).filling, fun a => mirSide μ ((G.state 0).dart a), μ.Q (G.state 0).anchor, !(G.state 0).blue⟩ := rfl
    have hf2 := mir_faith μ hf
    have hf3 : Faith (⟨(G.state 0).filling, v, (G'.state 0).anchor, !(G.state 0).blue⟩ : EmbeddedDisk N) := by rw [← hb, ← hv]; exact hf'
    have hp : P1490.Pair (G.state 0).filling (fun a => mirSide μ ((G.state 0).dart a)) v (μ.Q (G.state 0).anchor) (G'.state 0).anchor
        (!(G.state 0).blue) :=
      ⟨g0, g0', fun a c => ⟨fun h => vertex_corner (T := mir μ (G.state 0)) (T' := ⟨_, v, (G'.state 0).anchor, !(G.state 0).blue⟩) g0' hf2 rfl v rfl h,
        fun h => vertex_corner (T' := mir μ (G.state 0)) g0 hf3 rfl _ rfl h⟩, hF⟩
    have t2 := trans_same (G := mirG μ G) (G' := G') hp ⟨ht, fun k => ⟨by rw [mirG_state]; exact mir_geometry μ (geoA k), geoA' k⟩,
      fun k => ⟨by rw [mirG_child]; exact mir_geometry μ (hG.geoC k), hG'.geoC k⟩, fun k => ?_, fun k => ?_, ?_, mir_geometry μ geoL, geoL'⟩
    · have t3 : Trans (mirG μ G) G' (mir μ (G.state 0)) (G'.state 0) false
          (P1490.phi (G.state 0).filling (fun a => mirSide μ ((G.state 0).dart a)) v (G'.state 0).anchor) := by
        rw [hv, hb]; exact t2
      exact ⟨true, _, t1.comp t3⟩
    · rw [mirG_state]
      rcases Nat.le_total k l.length with hk | hk
      · exact (Rel.mir μ (r1 k hk)).symm
      · rw [hG.lateS k hk, hG'.lateS k hk]; exact (Rel.mir μ r3).symm
    · rw [mirG_child]; exact (Rel.mir μ (r2 k)).symm
    · exact (Rel.mir μ r3).symm

end CriticalFK.P2009
#print axioms CriticalFK.P2009.trans_exists
