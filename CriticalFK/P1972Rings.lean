import CriticalFK.P1972Steps

/-! P1972: the rings of corresponding steps correspond base by base. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659

variable {x y : PalmSample}

/-- Corresponding rings. -/
structure RingR (W : Across x.2.1 y.2.1) (r : RingPanel (Mp x)) (r' : RingPanel (Mp y)) : Prop where
  len : r'.length = r.length
  outer : r'.outer = r.outer
  base : ∀ i i', i'.val = i.val → r'.baseIndex i' = r.baseIndex i
  side : ∀ i i', i'.val = i.val → r'.outerBase i' = r.outerBase i
  label : ∀ i i', i'.val = i.val → r'.label i' = (r.label i).map W.names
  flag : ∀ i i', i'.val = i.val → ∃ u v, r.flag i = some u ∧ r'.flag i' = some v ∧ W.rel (.inl u) (.inl v)

theorem RingR.empty (W : Across x.2.1 y.2.1) : RingR W (emptyPanel _) (emptyPanel _) :=
  ⟨rfl, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A model of a disk with an exposed ring is fixed by the darts of the two smaller disks. -/
theorem model_unique {k : ℕ} {v : FiniteSample k} {z : PeelState (ST1.representative v.1.1)} {s : F14.Side} {runs : List ℕ}
    {D E : EmbeddedDisk (ST1.representative v.1.1)} (hi : Function.Injective z.disk.dart)
    (hR : P490.RW D.filling.2 E.filling.2 (runWord s runs)) {e f}
    (he : FacePanelIdentification v z s runs D E e) (hf : FacePanelIdentification v z s runs D E f) : e = f := by
  obtain ⟨⟨a1, a2, -, a4⟩, a5, a6⟩ := he
  obtain ⟨⟨b1, b2, -, b4⟩, b5, b6⟩ := hf
  have h0 : ∀ a, e (.inl a) = f (.inl a) := by
    have r0 : e (.inl (.inr false)) = f (.inl (.inr false)) := hi (sideNumber_injective (a4.trans b4.symm))
    rintro ((a | a) | (_ | _))
    · exact hi ((a5 a).symm.trans (b5 a))
    · exact hi ((a6 a).symm.trans (b6 a))
    · exact r0
    · have h1 := a1 (.inl (.inr false))
      have h2 := b1 (.inl (.inr false))
      rw [r0, ← h2] at h1
      exact h1
  have hb : ∀ i, ∃ b, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl b) := by
    intro i
    cases hw : (runWord s runs)[i] with
    | true =>
      rw [P490.ring_base_true hw]
      split_ifs
      · exact ⟨_, rfl⟩
      · have h1 := P490.ct_lt hw
        have h2 := hR.outer
        obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 (by omega) (P490.ct (runWord s runs) true i.val - 1)
        exact ⟨_, by rw [ha]; rfl⟩
    | false =>
      rw [P490.ring_base_false hw]
      have h1 := P490.ct_lt hw
      have h2 := hR.inner
      obtain ⟨a, ha⟩ := P490.bd_exists D.filling.2 (by omega)
        ((D.filling.1 - P490.ct (runWord s runs) false i.val) % D.filling.1)
      exact ⟨_, by rw [ha]; rfl⟩
  have h1 : ∀ i, e (.inr (i, !(runWord s runs)[i])) = f (.inr (i, !(runWord s runs)[i])) := by
    intro i
    obtain ⟨b, hb⟩ := hb i
    have h2 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, !(runWord s runs)[i])) = .inl b := by
      rw [P490.next_ring, ite_eq_right (by simp), hb]; rfl
    refine P490.next_inj _ ?_
    rw [← a2, ← b2, h2]; exact h0 b
  have h2 : ∀ i, e (.inr (i, (runWord s runs)[i])) = f (.inr (i, (runWord s runs)[i])) := by
    intro i
    have h3 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := by
      rw [P490.next_ring, ite_eq_left rfl]
    refine P490.next_inj _ ?_
    rw [← a2, ← b2, h3]; exact h1 i
  refine Equiv.ext ?_
  rintro (a | ⟨i, b⟩)
  · exact h0 a
  · by_cases hw : b = (runWord s runs)[i]
    · rw [hw]; exact h2 i
    · rw [show b = !(runWord s runs)[i] by cases b <;> cases h : (runWord s runs)[i] <;> simp_all]; exact h1 i

/-- **The ring of a step.** -/
theorem face_rings (T : Twin x y) {z : PeelState (Mp x)} {w : PeelState (Mp y)} {e : PeelEvent (Mp x)} {f : PeelEvent (Mp y)}
    (hz : StR T.W z w) (he : IsPeelEvent x.2.1 z e) (hf : IsPeelEvent y.2.1 w f) (h : EvR T.W e f) :
    RingR T.W (facePanel x.2.1 z e) (facePanel y.2.1 w f) := by
  obtain ⟨⟨hd, hfr⟩, -, hl, hl', hi, hi'⟩ := hz
  obtain ⟨hs, hc, -, -, -, ⟨⟨ha, -⟩, -, -, -, -, -⟩⟩ := h
  have hF : ∀ s runs, e.step = .face s runs → EmbeddedFace x.2.1 z s runs e.child e.after.disk := fun s runs h => P1172.event_face he h
  have hG : ∀ s runs, f.step = .face s runs → EmbeddedFace y.2.1 w s runs f.child f.after.disk := fun s runs h => P1172.event_face hf h
  have h2F : 2 ≤ z.disk.filling.1 := by
    rw [valid_perimeter he.1]; exact Nat.le_add_left _ _
  clear he hf
  obtain ⟨⟨F, zd, za, zb⟩, zf⟩ := z
  obtain ⟨⟨F', wd, wa, wb⟩, wf⟩ := w
  obtain ⟨st, ins, ⟨C, cd, ca, cb⟩, ⟨⟨R, rd, ra, rb⟩, rf⟩⟩ := e
  obtain ⟨st', ins', ⟨C', cd', ca', cb'⟩, ⟨⟨R', rd', ra', rb'⟩, rf'⟩⟩ := f
  obtain ⟨q1, hd⟩ := hd
  obtain ⟨q2, hc⟩ := hc
  obtain ⟨q3, ha⟩ := ha
  dsimp only at q1 q2 q3 hs hfr hF hG hi hi' hl hl'
  subst q1 q2 q3 hs hfr
  replace hd : ∀ a, T.W.rel (zd a) (wd a) := hd
  replace hc : ∀ a, T.W.rel (cd a) (cd' a) := hc
  replace ha : ∀ a, T.W.rel (rd a) (rd' a) := ha
  cases st' with
  | bridge s j => exact .empty _
  | face s runs =>
    obtain ⟨p1, p2, p3, E, p4, p5, p6, -⟩ := hF s runs rfl
    obtain ⟨-, -, -, E', p4', p5', p6', -⟩ := hG s runs rfl
    have hx : ∃ e, FacePanelIdentification x.2.1 ⟨⟨F, zd, za, zb⟩, zf⟩ s runs ⟨C, cd, ca, cb⟩ ⟨R, rd, ra, rb⟩ e := ⟨E, p4, p5, p6⟩
    have hy : ∃ e, FacePanelIdentification y.2.1 ⟨⟨F, wd, wa, wb⟩, frameMap T.W.names zf⟩ s runs ⟨C, cd', ca', cb'⟩
      ⟨R, rd', ra', rb'⟩ e := ⟨E', p4', p5', p6'⟩
    have hb : FacePanelIdentification y.2.1 ⟨⟨F, wd, wa, wb⟩, frameMap T.W.names zf⟩ s runs ⟨C, cd', ca', cb'⟩
        ⟨R, rd', ra', rb'⟩ hx.choose := by
      obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := hx.choose_spec
      refine ⟨⟨a1, a2, a3, ?_⟩, fun a => ?_, fun a => ?_⟩
      · exact (T.W.number _ _ (hd _)).trans (congrArg T.W.names a4)
      · have h1 := hc a
        rw [show cd a = _ from a5 a] at h1
        exact T.right h1 (hd _)
      · have h1 := ha a
        rw [show rd a = _ from a6 a] at h1
        exact T.right h1 (hd _)
    have hq : runs.length ≤ R.1 := by
      have hF1 : R.1 + 2 = F.1 + runs.length := p3
      have h3F : 2 ≤ F.1 := h2F
      omega
    have hR : P490.RW C.2 R.2 (runWord s runs) := P490.run_RW C.2 R.2 s p1 p2.symm hq
    have hu : hy.choose = hx.choose := model_unique (z := ⟨⟨F, wd, wa, wb⟩, frameMap T.W.names zf⟩) hi' hR hy.choose_spec hb
    have e1 : facePanel x.2.1 ⟨⟨F, zd, za, zb⟩, zf⟩ ⟨.face s runs, ins, ⟨C, cd, ca, cb⟩, ⟨⟨R, rd, ra, rb⟩, rf⟩⟩ =
        ⟨(runWord s runs).length, runs.length, (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
            else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)),
          (fun i => crossedFlag (zd (hx.choose (.inr (i,(runWord s runs)[i]))))),
          (fun i => (faceBase C.2 R.2 (runWord s runs) i).map (fun b => sideNumber (zd (hx.choose b)))),
          (fun i => (runWord s runs)[i])⟩ := by
      unfold facePanel; exact dite_eq_left hx
    have e2 : facePanel y.2.1 ⟨⟨F, wd, wa, wb⟩, frameMap T.W.names zf⟩ ⟨.face s runs, ins', ⟨C, cd', ca', cb'⟩, ⟨⟨R, rd', ra', rb'⟩, rf'⟩⟩ =
        ⟨(runWord s runs).length, runs.length, (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
            else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)),
          (fun i => crossedFlag (wd (hx.choose (.inr (i,(runWord s runs)[i]))))),
          (fun i => (faceBase C.2 R.2 (runWord s runs) i).map (fun b => sideNumber (wd (hx.choose b)))),
          (fun i => (runWord s runs)[i])⟩ := by
      rw [← hu]
      unfold facePanel; exact dite_eq_left hy
    rw [e1, e2]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> intro i i' hii <;> obtain rfl : i' = i := Fin.ext hii
    · rfl
    · rfl
    · dsimp only
      rw [Option.map_map]
      congr 1; funext b
      exact T.W.number _ _ (hd _)
    · obtain ⟨u, hu⟩ := (hl.cross _).1 ((hx.choose_spec.1.2.2.1 (.inr (i', (runWord s runs)[i']))).1 trivial)
      obtain ⟨v, hv⟩ := (T.cross (hd (hx.choose (.inr (i', (runWord s runs)[i']))))).1 ⟨u, hu⟩
      refine ⟨u, v, ?_, ?_, ?_⟩
      · dsimp only at hu ⊢; rw [hu]; rfl
      · dsimp only at hv ⊢; rw [hv]; rfl
      · rw [← hu, ← hv]; exact hd _

end CriticalFK.P1972
