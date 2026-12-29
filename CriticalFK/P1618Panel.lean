import CriticalFK.P1618State

/-! P1618: the rings which the pieces read have the same words and corresponding labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1618
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

/-- Two rings with the same bases; φ carries the labels. -/
structure PanelRel (φ : Equiv.Perm ℕ) {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} (r : RingPanel M)
    (r' : RingPanel M') : Prop where
  len : r'.length = r.length
  outer : r'.outer = r.outer
  base : ∀ i, r'.baseIndex (Fin.cast len.symm i) = r.baseIndex i
  side : ∀ i, r'.outerBase (Fin.cast len.symm i) = r.outerBase i
  label : ∀ i, r'.label (Fin.cast len.symm i) = (r.label i).map φ

theorem PanelRel.interface {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {r : RingPanel M}
    {r' : RingPanel M'} (h : PanelRel φ r r') (lo hi : ℕ) (o : Bool) :
    r'.interface lo hi o = (r.interface lo hi o).map (Prod.map φ id) := by
  obtain ⟨N, k, b, f, l, s⟩ := r
  obtain ⟨N', k', b', f', l', s'⟩ := r'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2
  subst h1
  obtain rfl : b' = b := funext h3
  obtain rfl : s' = s := funext h4
  obtain rfl : l' = fun i => (l i).map φ := funext h5
  unfold RingPanel.interface
  dsimp only
  rw [← List.zipIdx_map, List.map_filterMap]

theorem PanelRel.root {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {r : RingPanel M}
    {r' : RingPanel M'} (h : PanelRel φ r r') (lo hi : ℕ) :
    (∃ i : Fin r'.length, i.val = 0 ∧ lo ≤ r'.baseIndex i ∧ r'.baseIndex i < hi) ↔
      ∃ i : Fin r.length, i.val = 0 ∧ lo ≤ r.baseIndex i ∧ r.baseIndex i < hi := by
  obtain ⟨N, k, b, f, l, s⟩ := r
  obtain ⟨N', k', b', f', l', s'⟩ := r'
  obtain ⟨h1, h2, h3, -, -⟩ := h
  dsimp only at h1 h2
  subst h1
  obtain rfl : b' = b := funext h3
  exact Iff.rfl

theorem slot_label (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {E : ED x} {E' : ED x'} (h : DiskLift D D' ρ E E') (i : ℕ) :
    (boundaryDart E'.filling.2 i).map (fun a => sideNumber (E'.dart a)) =
      ((boundaryDart E.filling.2 i).map (fun a => sideNumber (E.dart a))).map φ := by
  have hp := h.per
  cases h1 : boundaryDart E.filling.2 i with
  | none =>
    cases h2 : boundaryDart E'.filling.2 i with
    | none => rfl
    | some b' =>
      have := P490.pos_of_dart b'
      obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 (by omega) i
      rw [h1] at ha; cases ha
  | some b =>
    cases h2 : boundaryDart E'.filling.2 i with
    | none =>
      have := P490.pos_of_dart b
      obtain ⟨a, ha⟩ := P490.bd_exists E'.filling.2 (by omega) i
      rw [h2] at ha; cases ha
    | some b' => exact congrArg some (hφ _ _ ⟨_, _, h.slots i b b' h1 h2, rfl, rfl⟩)

/-- An outer dart and the dart whose number φ gives correspond. -/
theorem rel_of_number (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {a a'}
    (ha : a ∉ Inner D) (hn : sideNumber a' = φ (sideNumber a)) : ρ a a' := by
  obtain ⟨b, hb⟩ := (h.left a).2 ha
  have h1 := hφ _ _ ⟨a, b, hb, rfl, rfl⟩
  rwa [sideNumber_injective (hn.trans h1.symm)]

theorem inner_sub {a : Sd x} (h : a ∉ rg D) : a ∉ Inner D := fun ⟨b, hb, _⟩ => h ⟨b, hb⟩

/-- The ring behind the active edge. -/
theorem face_panel (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {y y' a a'}
    (S : Step D D' ρ φ y y' a a') : PanelRel φ (facePanel x.2.1 y a) (facePanel x'.2.1 y' a') := by
  obtain ⟨⟨hd, hf⟩, ⟨hs, hC, hA, -⟩, hp, hp', hl, hl', hD⟩ := S
  rcases a with ⟨s, i, C, Z⟩
  rcases a' with ⟨s', i', C', Z'⟩
  dsimp only at hs hC hA
  subst hs
  cases s with
  | bridge s j =>
    exact ⟨rfl, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | face s runs =>
    have ex : ∀ {n : ℕ} {u : FiniteSample n} {v : PeelState (ST1.representative u.1.1)} {j B Y},
        IsPeelEvent u v ⟨.face s runs, j, B, Y⟩ → ∃ e, FacePanelIdentification u v s runs B Y.disk e := by
      rintro n u v j B Y ⟨-, -, -, -, hm⟩
      cases j with
      | bridge => cases hm
      | face => exact hm.2.2.1.2.2.2.imp fun e he => ⟨he.1, he.2.1, he.2.2.1⟩
    have h1 := ex hp
    have h2 := ex hp'
    have form : ∀ {n : ℕ} {u : FiniteSample n} {v : PeelState (ST1.representative u.1.1)} {j B Y}
        (h : ∃ e : FaceDart B.filling.2 Y.disk.filling.2 (runWord s runs).length ≃ DiskDart v.disk.filling.2,
          FacePanelIdentification u v s runs B Y.disk e),
        facePanel u v ⟨.face s runs, j, B, Y⟩ = ⟨(runWord s runs).length, runs.length,
          (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
            else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)),
          (fun i => crossedFlag (v.disk.dart (h.choose (.inr (i,(runWord s runs)[i]))))),
          (fun i => (faceBase B.filling.2 Y.disk.filling.2 (runWord s runs) i).map
            (fun b => sideNumber (v.disk.dart (h.choose b)))), (fun i => (runWord s runs)[i])⟩ := by
      intro n u v j B Y h
      unfold facePanel
      exact dite_eq_left h
    rw [form h1, form h2]
    refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    obtain ⟨hm, c1, c2⟩ := h1.choose_spec
    obtain ⟨hm', c1', c2'⟩ := h2.choose_spec
    generalize h1.choose = e at hm c1 c2 ⊢
    generalize h2.choose = e' at hm' c1' c2' ⊢
    change (faceBase _ _ _ i).map _ = ((faceBase _ _ _ i).map _).map φ
    -- the edge behind the active one
    have hroot : sideNumber (y'.disk.dart (e' (.inl (.inr true)))) = φ (sideNumber (y.disk.dart (e (.inl (.inr true))))) := by
      have hz := hp.1.1
      have off : ∀ b, y.disk.dart (e (.inl (.inr b))) ∉ rg D := by
        intro b hb
        rcases hD with hD | hD | hD
        · obtain ⟨u, hu⟩ := hD hb
          dsimp only at u hu
          rw [c1] at hu
          cases e.injective (hz hu)
        · obtain ⟨u, hu⟩ := hD hb
          dsimp only at u hu
          rw [c2] at hu
          cases e.injective (hz hu)
        · exact disjoint_left.1 hD ⟨_, rfl⟩ hb
      have r0 : ρ (y.disk.dart (e (.inl (.inr false)))) (y'.disk.dart (e' (.inl (.inr false)))) := by
        refine rel_of_number h hφ (inner_sub (off false)) ?_
        rw [hm.2.2.2, hm'.2.2.2, hf]; rfl
      have r1 := h.flip _ _ r0 (off false)
      rw [← hl.flip, ← hl'.flip, ← hm.1, ← hm'.1] at r1
      exact hφ _ _ ⟨_, _, r1, rfl, rfl⟩
    unfold faceBase
    dsimp only
    split_ifs
    · exact congrArg some hroot
    · have := slot_label hφ hA (((List.take i.val (runWord s runs)).filter fun b => b == (runWord s runs)[i]).length - 1)
      simp only [Option.map_map] at this ⊢
      convert this using 2
      · funext b; exact congrArg sideNumber (c2' b).symm
      · funext b; exact congrArg (fun t => φ (sideNumber t)) (c2 b).symm
    · have := slot_label hφ hC ((C.filling.1 - ((List.take i.val (runWord s runs)).filter
        fun b => b == (runWord s runs)[i]).length) % C.filling.1)
      have hidx : ∀ r, (C'.filling.1 - r) % C'.filling.1 = (C.filling.1 - r) % C.filling.1 := fun r => by rw [hC.per]
      rw [hidx]
      simp only [Option.map_map] at this ⊢
      convert this using 2
      · funext b; exact congrArg sideNumber (c1' b).symm
      · funext b; exact congrArg (fun t => φ (sideNumber t)) (c1 b).symm

section central
variable {k l : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l}

/-- The panel of a cut. -/
def cutPanel (w : RingWord k l) (E : Sd x ≃ RingDart F G) : RingPanel (ST1.representative x.2.1.1.1) :=
  ⟨k+l, k, (fun i => ((List.ofFn w.val).take (i.val+1)).count true - 1),
    (fun i => crossedFlag (E.symm (.inr (i,w.val i)))),
    (fun i => (ringBase w F G i).map (fun a => sideNumber (E.symm a))), w.val⟩

theorem cut_panel {k' l' : ℕ} {w' : RingWord k' l'} {F' : Disk k'} {G' : Disk l'} {E : Sd x ≃ RingDart F G}
    {E' : Sd x' ≃ RingDart F' G'} (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (H : P1616.Cutting x.2.2 w F G E) (H' : P1616.Cutting x'.2.2 w' F' G' E')
    (hD : ∀ m b, P1616.ps E H.pos m b ∉ rg D) : PanelRel φ (cutPanel w E) (cutPanel w' E') := by
  obtain rfl := P1616.ring_first h H H' hD
  obtain rfl : l' = l := by have := P1616.ring_length h H H' hD; omega
  obtain rfl := P1616.ring_word h H H' hD
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
  change (ringBase w' F' G' i).map _ = ((ringBase w' F G i).map _).map φ
  obtain ⟨q, hq⟩ := P1616.base_some w' F G i
  obtain ⟨q', hq'⟩ := P1616.base_some w' F' G' i
  rw [hq, hq']
  exact congrArg some (hφ _ _ ⟨_, _, P1616.base_related h H H' hD i hq hq', rfl, rfl⟩)
end central

theorem central_form (hx : x.2.2.2 = false) : ∃ (w : RingWord (palmBlue x) (palmRed x)) (F : Disk (palmBlue x))
    (G : Disk (palmRed x)) (E : Sd x ≃ RingDart F G), P1616.Cutting x.2.2 w F G E ∧ centralPanel x = cutPanel w E ∧
      ∃ A B, embeddedCut (markedLoop x) = some (A,B) ∧ rg A = range (fun a => E.symm (.inl (.inl a))) ∧
        rg B = range (fun a => E.symm (.inl (.inr a))) := by
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
  have hex := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  refine ⟨q.1, q.2.1, q.2.2, hex.choose, ?_, ?_, ?_⟩
  · obtain ⟨hf, hn, hc, i, hi, h0⟩ := hex.choose_spec
    refine ⟨Nat.zero_lt_of_lt i.2, hf, hn, hc, fun h => ?_⟩
    refine h0.trans (congrArg (fun i => (Sum.inr (i, true) : RingDart q.2.1 q.2.2)) (Fin.ext hi))
  · unfold centralPanel
    dsimp only
    rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
    exact dite_eq_left hex
  · refine ⟨⟨⟨_,q.2.1⟩, fun a => hex.choose.symm (.inl (.inl a)), x.2.2, true⟩,
      ⟨⟨_,q.2.2⟩, fun a => hex.choose.symm (.inl (.inr a)), x.2.2, false⟩, ?_, rfl, rfl⟩
    unfold embeddedCut
    simp only [bind, Option.bind]
    rw [show selectedCut (markedLoop x) (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) = some q from hq]
    exact dite_eq_left hex

/-- The hole lies on one side of the central ring. -/
theorem hole_side {l : S12.Address} (hl : HoleDisk l x D) {A B} (hp : embeddedCut (markedLoop x) = some (A,B)) :
    rg D ⊆ rg (x := x) A ∨ rg D ⊆ rg (x := x) B := by
  obtain ⟨d, hd, hc⟩ := hl
  rw [← P1615.core_rg hc]
  unfold finiteCaller at hd
  simp only [bind, Option.bind_eq_some_iff] at hd
  obtain ⟨pair, hp', hd⟩ := hd
  obtain rfl : (A,B) = pair := Option.some.inj (hp.symm.trans hp')
  rcases l with _ | ⟨_ | i, a⟩
  · cases hd; exact .inl subset_rfl
  · exact .inr (P913.descend_subset (x := x.2.1) a hd)
  · exact .inl (P913.descend_subset (x := x.2.1) (i :: a) hd)

theorem central_panel {l : S12.Address} (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hl : HoleDisk l x D) : PanelRel φ (centralPanel x) (centralPanel x') := by
  obtain ⟨w, F, G, E, H, e1, A, B, hp, hA, hB⟩ := central_form (x := x) h.bit
  obtain ⟨w', F', G', E', H', e2, -⟩ := central_form (x := x') h.bit'
  rw [e1, e2]
  refine cut_panel h hφ H H' fun m b hm => ?_
  rcases hole_side hl hp with hs | hs
  · have := hs hm
    rw [hA] at this
    obtain ⟨a, ha⟩ := this
    cases E.symm.injective ha
  · have := hs hm
    rw [hB] at this
    obtain ⟨a, ha⟩ := this
    cases E.symm.injective ha

end CriticalFK.P1618
