import CriticalFK.P2129Cell
import CriticalFK.P1343Ring

/-! P2129: a ring in words of flags (`Ringed`), the same for the ring of a face step (`face_ringed`) and for the central ring (`central_ringed`): the triangle number i has the
flags φ i b, neighbours over the side 1 are the triangles next to it in the cyclic word, and the label of the base is read from the flag. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P872

/-- A ring in words of its flags. -/
structure Ringed {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (φ : Fin r.length → Bool → ST1.Flag n) : Prop where
  flag : ∀ i, ∃ b, r.flag i = some (φ i b)
  half : ∀ i b, φ i (!b) = S03.seam M (φ i b)
  next : ∀ i, ST1.across M.1.val 1 (φ i true) = φ (cyclicNext i) false
  prev : ∀ i, ST1.across M.1.val 1 (φ i false) = φ (cyclicPrev i) true
  label : ∀ i b, r.label i = some (sideNumber (bs M (φ i b)))
  inj : ∀ i b j c, φ i b = φ j c → i = j ∧ b = c
  mono : (∀ i j, i ≤ j → r.baseIndex i ≤ r.baseIndex j) ∨ ∀ i j, i ≤ j → r.baseIndex j ≤ r.baseIndex i

theorem count_mono (w : List Bool) {i j : ℕ} (h : i ≤ j) : (w.take (i+1)).count true - 1 ≤ (w.take (j+1)).count true - 1 :=
  Nat.sub_le_sub_right ((List.take_sublist_take_left (by omega)).count_le true) 1

/-- The two flags of a triangle and its base, from the rotation. -/
theorem turn {n : ℕ+} {M : ST1.Decorated n} {t u : ST1.Flag n} (h : tutteNext M (.inl t) = .inl u) :
    u = S03.seam M t ∧ tutteNext M (.inl u) = bs M t := by
  by_cases hf : P70.firstFlag M t
  · rw [P70.tutteNext_first M t hf] at h
    obtain rfl := Sum.inl.inj h
    exact ⟨rfl, by rw [P70.tutteNext_second M _ fun h' => (P70.firstFlag_seam M t).1 h' hf, P70.triangleOf_seam]⟩
  · rw [P70.tutteNext_second M t hf] at h; cases h

section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
  {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

theorem face_ringed (hz : Exact z.disk) (h : IsPeelEvent x z e) (hs : e.step = .face s runs) : ∃ φ, Ringed (facePanel x z e) φ := by
  obtain ⟨-, -, -, e₀, q1, q2, q3, -⟩ := P1343.event_face h hs
  have hex : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, q1, q2, q3⟩
  have ht := (P1343.face_tidy h hs).1
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length,
      (fun i => let j := ((runWord s runs).take (i.val+1)).count true - 1
        if s = .left then j else runs.length-1-j),
      (fun i => crossedFlag (z.disk.dart (hex.choose (.inr (i,(runWord s runs)[i]))))),
      (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hex.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel; rw [hs]; exact dite_eq_left hex
  rw [hF] at ht ⊢
  obtain ⟨⟨hf, hn, hc, hr⟩, -, -⟩ := hex.choose_spec
  set g := hex.choose
  have h1 : ∀ i : Fin (runWord s runs).length, ∀ b, ∃ t, z.disk.dart (g (.inr (i,b))) = .inl t := fun i b => (hz.2.1 _).1 ((hc (.inr (i,b))).1 trivial)
  choose φ hφ using h1
  have hnext : ∀ a, z.disk.dart (g (.inr a)) ∈ range (Sum.inl : _ → TutteSide _) → z.disk.dart (g (faceNext e.child.filling.2 e.after.disk.filling.2 (runWord s runs) (.inr a))) = tutteNext _ (z.disk.dart (g (.inr a))) := fun a _ => by
    rw [hn, hz.2.2 _ ((hc (.inr a)).1 trivial)]
  have hflip : ∀ a, z.disk.dart (g (faceFlip e.child.filling.2 e.after.disk.filling.2 a)) = tutteFlip _ (z.disk.dart (g a)) := fun a => by rw [hf, hz.1]
  have two : ∀ i, φ i (!(runWord s runs)[i]) = S03.seam _ (φ i (runWord s runs)[i]) ∧ tutteNext _ (.inl (φ i (!(runWord s runs)[i]))) = bs _ (φ i (runWord s runs)[i]) := fun i => by
    have h2 := hnext (i,(runWord s runs)[i]) ⟨_, (hφ i _).symm⟩
    rw [hφ] at h2
    simp only [faceNext, ite_true] at h2
    rw [hφ] at h2
    exact turn h2.symm
  have hseam : ∀ i b, φ i (!b) = S03.seam _ (φ i b) := fun i b => by
    rcases Bool.eq_or_eq_not b (runWord s runs)[i] with h2 | h2
    · rw [h2]; exact (two i).1
    · rw [h2, Bool.not_not, (two i).1, P70.seam_involutive]
  refine ⟨φ, fun i => ⟨(runWord s runs)[i], by simp only [hφ]; rfl⟩, hseam, fun i => ?_, fun i => ?_, fun i b => ?_, fun i b j c h2 => ?_, ?_⟩
  · have h2 := hflip (.inr (i,true))
    rw [hφ] at h2
    exact (Sum.inl.inj ((hφ _ _).symm.trans h2)).symm
  · have h2 := hflip (.inr (i,false))
    rw [hφ] at h2
    exact (Sum.inl.inj ((hφ _ _).symm.trans h2)).symm
  · have h3 : bs (ST1.representative x.1.1) (φ i b) = bs _ (φ i (runWord s runs)[i]) := by
      rcases Bool.eq_or_eq_not b (runWord s runs)[i] with h2 | h2
      · rw [h2]
      · rw [h2, (two i).1, bs, P70.triangleOf_seam]
    obtain ⟨v, hv⟩ := ht.all i
    rw [h3]
    dsimp only at hv ⊢
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [ha, Option.map_some, ← (two i).2]
    have h4 := hnext (i,!(runWord s runs)[i]) ⟨_, (hφ i _).symm⟩
    rw [hφ] at h4
    rw [← h4]
    simp only [faceNext, Bool.not_eq_eq_eq_not, Bool.eq_not_self, ite_false, ha, Option.getD_some]
  · have h3 := g.injective (h.1.1 ((hφ i b).trans ((congrArg Sum.inl h2).trans (hφ j c).symm)))
    simpa using h3
  · by_cases hl : s = .left
    · left; intro i j hij; simp only [hl, ite_true]; exact count_mono _ hij
    · right; intro i j hij; simp only [hl, ite_false]; exact Nat.sub_le_sub_left (count_mono _ hij) _
end face

theorem empty_ringed {n : ℕ+} (M : ST1.Decorated n) : ∃ φ, Ringed (emptyPanel M) φ :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, .inl fun i => i.elim0⟩

theorem central_ringed (x : PalmSample) : ∃ φ, Ringed (centralPanel x) φ := by
  cases hq : selectedCut (markedLoop x) (palmBlue x) (palmRed x) with
  | none =>
    have : centralPanel x = emptyPanel _ := by unfold centralPanel; dsimp only; rw [hq]; rfl
    rw [this]; exact empty_ringed _
  | some c =>
    by_cases h : ∃ e, RingInOriginal (markedLoop x) c.1 c.2.1 c.2.2 e
    swap
    · have : centralPanel x = emptyPanel _ := by unfold centralPanel; dsimp only; rw [hq]; exact dite_eq_right h
      rw [this]; exact empty_ringed _
    have hpair : ∃ pair, embeddedCut (markedLoop x) = some pair := by
      unfold embeddedCut; dsimp only
      erw [hq]
      simp only [bind, Option.bind]
      split
      · exact ⟨_, rfl⟩
      · next h' => exact absurd h h'
    obtain ⟨pair, hp⟩ := hpair
    have ht := (P1343.central_tidy hp).1
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel; dsimp only; rw [hq]; exact dite_eq_left h
    rw [hpanel] at ht ⊢
    obtain ⟨hf, hn, hc, -⟩ := h.choose_spec
    set g := h.choose
    have h1 : ∀ i : Fin (palmBlue x + palmRed x), ∀ b, ∃ t, g.symm (.inr (i,b)) = .inl t := fun i b => (hc _).2 (by rw [g.apply_symm_apply]; trivial)
    choose φ hφ using h1
    have hφ' : ∀ i b, g (.inl (φ i b)) = .inr (i,b) := fun i b => by rw [← hφ, g.apply_symm_apply]
    have two : ∀ i, φ i (!c.1.val i) = S03.seam _ (φ i (c.1.val i)) ∧ tutteNext _ (.inl (φ i (!c.1.val i))) = bs _ (φ i (c.1.val i)) := fun i => by
      have h2 := hn (.inl (φ i (c.1.val i)))
      rw [hφ'] at h2
      simp only [ringNext, ite_true] at h2
      rw [← hφ'] at h2
      exact turn (g.injective h2)
    have hseam : ∀ i b, φ i (!b) = S03.seam _ (φ i b) := fun i b => by
      rcases Bool.eq_or_eq_not b (c.1.val i) with h2 | h2
      · rw [h2]; exact (two i).1
      · rw [h2, Bool.not_not, (two i).1, P70.seam_involutive]
    refine ⟨φ, fun i => ⟨c.1.val i, by simp only [hφ]; rfl⟩, hseam, fun i => ?_, fun i => ?_, fun i b => ?_, fun i b j c' h2 => ?_, ?_⟩
    · have h2 := hf (.inl (φ i true))
      rw [hφ'] at h2
      exact Sum.inl.inj (g.injective (h2.trans (hφ' _ _).symm))
    · have h2 := hf (.inl (φ i false))
      rw [hφ'] at h2
      exact Sum.inl.inj (g.injective (h2.trans (hφ' _ _).symm))
    · have h3 : bs (mp x) (φ i b) = bs _ (φ i (c.1.val i)) := by
        rcases Bool.eq_or_eq_not b (c.1.val i) with h2 | h2
        · rw [h2]
        · rw [h2, (two i).1]; exact congrArg Sum.inr (P70.triangleOf_seam _ _)
      obtain ⟨v, hv⟩ := ht.all i
      rw [h3]
      dsimp only at hv ⊢
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
      rw [ha, Option.map_some]
      have h4 := hn (.inl (φ i (!c.1.val i)))
      rw [hφ'] at h4
      simp only [ringNext, Bool.not_eq_eq_eq_not, Bool.eq_not_self, ite_false, ha, Option.getD_some] at h4
      have h5 : g.symm a = bs (mp x) (φ i (c.1.val i)) := by rw [← h4, g.symm_apply_apply]; exact (two i).2
      exact congrArg (fun d : TutteSide (mp x) => some (sideNumber d)) h5
    · have h3 := (hφ' i b).symm.trans ((congrArg (g ∘ Sum.inl) h2).trans (hφ' j c'))
      simpa using h3
    · left; intro i j hij; exact count_mono _ hij
end CriticalFK.P2129
