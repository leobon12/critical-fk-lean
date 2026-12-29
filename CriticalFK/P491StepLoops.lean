import CriticalFK.P491AttachEmbedding

/-! Exact loop decomposition for a bridge and for a discovered ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 P84

lemma loopMaps_disjoint {D E B : S08.Filling} {f : DiskDart D.2 → DiskDart B.2}
    {g : DiskDart E.2 → DiskDart B.2} (hf : DiskEmbedding D B f) (hg : DiskEmbedding E B g)
    (hd : ∀ a b, f a ≠ g b) (i : DiskLoops D.2) (j : DiskLoops E.2) :
    hf.loopMap i ≠ hg.loopMap j := by
  induction j using Quot.inductionOn with | h b =>
    intro h
    obtain ⟨a, ha, -⟩ := hf.loopMap_fiber i ⟨g b.val, (hg.cross _).mp b.property⟩ h
    exact hd _ _ ha.symm

lemma loopMap_avoids {D B : S08.Filling} {f : DiskDart D.2 → DiskDart B.2}
    (hf : DiskEmbedding D B f) (a : DiskDart B.2) (ha : diskCrossed B.2 a)
    (hd : ∀ b, f b ≠ a) (i : DiskLoops D.2) : hf.loopMap i ≠ Quot.mk _ ⟨a, ha⟩ := by
  intro h
  obtain ⟨b, hb, -⟩ := hf.loopMap_fiber i ⟨a, ha⟩ h
  exact hd b.val hb.symm

lemma loopMaps_cover {D E B : S08.Filling} {f : DiskDart D.2 → DiskDart B.2}
    {g : DiskDart E.2 → DiskDart B.2} (hf : DiskEmbedding D B f) (hg : DiskEmbedding E B g)
    (hc : ∀ a, diskCrossed B.2 a → (∃ b, f b = a) ∨ ∃ b, g b = a) :
    Function.Surjective (Sum.elim hf.loopMap hg.loopMap) := by
  rintro ⟨a, ha⟩
  rcases hc a ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨.inl (Quot.mk _ ⟨b, (hf.cross _).mpr ha⟩), rfl⟩
  · exact ⟨.inr (Quot.mk _ ⟨b, (hg.cross _).mpr ha⟩), rfl⟩

def loopMapsEquiv {D E B : S08.Filling} {f : DiskDart D.2 → DiskDart B.2}
    {g : DiskDart E.2 → DiskDart B.2} (hf : DiskEmbedding D B f) (hg : DiskEmbedding E B g)
    (hd : ∀ a b, f a ≠ g b)
    (hc : ∀ a, diskCrossed B.2 a → (∃ b, f b = a) ∨ ∃ b, g b = a) :
    DiskLoops D.2 ⊕ DiskLoops E.2 ≃ DiskLoops B.2 :=
  Equiv.ofBijective (Sum.elim hf.loopMap hg.loopMap) ⟨by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (hf.loopMap_injective he)
    · exact (loopMaps_disjoint hf hg hd i j he).elim
    · exact (loopMaps_disjoint hf hg hd j i he.symm).elim
    · exact congrArg Sum.inr (hg.loopMap_injective he), loopMaps_cover hf hg hc⟩

def bridgeLoops {D E B : S08.Filling}
    {e : I01.BridgeDart D.2 E.2 ≃ DiskDart B.2}
    (he : IsJoin B (I01.bridgeFlip D.2 E.2) (I01.bridgeNext D.2 E.2)
      (I01.bridgeCrossed D.2 E.2) (.inr false) e) :
    DiskLoops D.2 ⊕ DiskLoops E.2 ≃ DiskLoops B.2 :=
  loopMapsEquiv (bridge_left_embedding he) (bridge_right_embedding he)
    (by intro a b h; have hx := e.injective h; cases hx) (by
      intro a ha
      obtain ⟨x, rfl⟩ := e.surjective a
      have hx := (he.2.2.1 x).mpr ha
      rcases x with (x | x) | b
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
      · exact hx.elim)

section Ring
variable {D E B : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)

include he
lemma ring_crossed (i : Fin w.length) (b : Bool) : diskCrossed B.2 (e (.inr (i,b))) :=
  (he.2.2.1 _).mp trivial

lemma ring_loop_same (i j : Fin w.length) (b c : Bool) :
    (Quot.mk _ ⟨e (.inr (i,b)), ring_crossed he i b⟩ : DiskLoops B.2) =
      Quot.mk _ ⟨e (.inr (j,c)), ring_crossed he j c⟩ := by
  let q : Fin w.length → Bool → DiskLoops B.2 := fun i b =>
    Quot.mk _ ⟨e (.inr (i,b)), ring_crossed he i b⟩
  have hbit : ∀ i, q i true = q i false := by
    intro i
    have h : q i w[i] = q i (!w[i]) := by
      apply Quot.sound
      apply Or.inl
      have ht := (Equiv.Perm.SameCycle.refl (dP B.2) (e (.inr (i,w[i])))).apply_right
      rw [dP_apply] at ht
      rw [← he.2.1] at ht
      simpa only [I01.faceNext, ite_true] using ht
    cases hw : w[i] <;> simp only [hw, Bool.not_false, Bool.not_true] at h
    · exact h.symm
    · exact h
  have hnext : ∀ i, q i true = q (cyclicNext i) true := by
    intro i
    rw [hbit (cyclicNext i)]
    apply Quot.sound
    apply Or.inr
    rw [dA_apply]
    exact (he.1 _).symm
  have hall : q i true = q j true :=
    same_forward (p := cycP w.length) (fun j => q i true = q j true)
      (fun j hj => hj.trans (hnext j)) (cycP_trans i j) rfl
  change q i b = q j c
  cases b <;> cases c <;> simpa only [← hbit] using hall

lemma face_loops_cover (i₀ : Fin w.length) (i : DiskLoops B.2) :
    (∃ j, (face_left_embedding he).loopMap j = i) ∨
    (∃ j, (face_right_embedding he).loopMap j = i) ∨
    i = Quot.mk _ ⟨e (.inr (i₀,true)), ring_crossed he i₀ true⟩ := by
  induction i using Quot.inductionOn with | h a =>
    obtain ⟨x, hx⟩ := e.surjective a.val
    have hcr := (he.2.2.1 x).mpr (hx.symm ▸ a.property)
    rcases x with ((b | b) | b) | ⟨i,b⟩
    · refine Or.inl ⟨Quot.mk _ ⟨b, hcr⟩, ?_⟩
      exact congrArg (Quot.mk _) (Subtype.ext hx)
    · refine Or.inr (Or.inl ⟨Quot.mk _ ⟨b, hcr⟩, ?_⟩)
      exact congrArg (Quot.mk _) (Subtype.ext hx)
    · exact hcr.elim
    · right; right
      exact (congrArg (Quot.mk _) (Subtype.ext hx)).symm.trans (ring_loop_same he i i₀ b true)

def faceLoops (i₀ : Fin w.length) :
    Option (DiskLoops D.2 ⊕ DiskLoops E.2) ≃ DiskLoops B.2 :=
  Equiv.ofBijective (fun o => o.elim
    (Quot.mk _ ⟨e (.inr (i₀,true)), ring_crossed he i₀ true⟩)
    (Sum.elim (face_left_embedding he).loopMap (face_right_embedding he).loopMap)) ⟨by
      have hL := loopMap_avoids (face_left_embedding he) _ (ring_crossed he i₀ true)
        (by intro a h; have hx := e.injective h; cases hx)
      have hR := loopMap_avoids (face_right_embedding he) _ (ring_crossed he i₀ true)
        (by intro a h; have hx := e.injective h; cases hx)
      have hd := loopMaps_disjoint (face_left_embedding he) (face_right_embedding he)
        (by intro a b h; have hx := e.injective h; cases hx)
      rintro (_ | (i | i)) (_ | (j | j)) hij
      · rfl
      · exact (hL j hij.symm).elim
      · exact (hR j hij.symm).elim
      · exact (hL i hij).elim
      · exact congrArg (some ∘ Sum.inl) ((face_left_embedding he).loopMap_injective hij)
      · exact (hd i j hij).elim
      · exact (hR i hij).elim
      · exact (hd j i hij.symm).elim
      · exact congrArg (some ∘ Sum.inr) ((face_right_embedding he).loopMap_injective hij), by
      intro i
      rcases face_loops_cover he i₀ i with ⟨j,hj⟩ | ⟨j,hj⟩ | hj
      · exact ⟨some (.inl j), hj⟩
      · exact ⟨some (.inr j), hj⟩
      · exact ⟨none, hj.symm⟩⟩

end Ring
end CriticalFK.P491
