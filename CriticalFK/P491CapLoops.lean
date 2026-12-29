import CriticalFK.P491FlagLoops
import CriticalFK.S48DefsFinite

/-! Capping a disk adds precisely the seam interface. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open Equiv ST1 S03 P70 P84 S48

abbrev DiskLoops {k : ℕ} (D : Disk k) := LoopSet (dA D) (dP D) (diskCrossed D)

instance (cr : DiskDart pointDisk → Prop) : IsEmpty (LoopSet (dA pointDisk) (dP pointDisk) cr) :=
  ⟨fun x => Quot.inductionOn x (fun a => Fin.elim0 a.val)⟩

lemma cap_loop_equiv {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (hJ : J.Exact) :
    ∃ e : S09.SourceLoop (capSample J) ≃ Option (DiskLoops D.2),
      (∀ t a (ha : diskCrossed D.2 a), J.darts (.inl t) = .inl (.inl a) →
        e (comp (representative J.sample.1) t) = some (Quot.mk _ ⟨a, ha⟩)) ∧
      (∀ t i b, J.darts (.inl t) = .inr (i, b) →
        e (comp (representative J.sample.1) t) = none) := by
  obtain ⟨i₀, hi₀, hanchor⟩ := hJ.2.2.2.2
  obtain ⟨G, ga, gp, gw, gs, gb, gf, gn⟩ :=
    glue_exists (Nat.zero_lt_of_lt i₀.isLt) (I01.capWord D.1) D.2 pointDisk
  have hIso : Iso (tutteFlipPerm (representative J.sample.1))
      (tutteNextPerm (representative J.sample.1)) (linkSide (representative J.sample.1))
      G.flipP G.nextP (ringCrossed D.2 pointDisk) J.darts :=
    ⟨fun y => (hJ.2.1 y).trans (gf _).symm,
      fun y => (hJ.2.2.1 y).trans (gn _).symm,
      fun y => by simpa only [linkSide, eq_comm] using hJ.2.2.2.1 y⟩
  have hbase : ∀ i, ¬ ringCrossed D.2 pointDisk (.inl (G.base i)) :=
    fun i => base_uncrossed (gb i)
  have hInner : ∃ e : LoopSet G.a G.p (fun x => ringCrossed D.2 pointDisk (.inl x)) ≃ DiskLoops D.2,
      ∀ a (ha : diskCrossed D.2 a), e (Quot.mk _ ⟨.inl a, ha⟩) = Quot.mk _ ⟨a, ha⟩ := by
    rw [ga, gp]
    exact ⟨(loopSum (dA D.2) (dP D.2) (dA pointDisk) (dP pointDisk)
      (fun x => ringCrossed D.2 pointDisk (.inl x))).trans (Equiv.sumEmpty _ _),
      fun a ha => rfl⟩
  obtain ⟨eInner, hInner⟩ := hInner
  let e := (flagLoops (representative J.sample.1)).trans ((loopIso J.darts hIso).trans
    ((loopGlue G i₀ (ringCrossed D.2 pointDisk) (fun _ _ => trivial) hbase).trans
      (Equiv.optionCongr eInner)))
  refine ⟨e, ?_, ?_⟩
  · intro t a ha hta
    change Option.map eInner
      (loopGlue G i₀ (ringCrossed D.2 pointDisk) (fun _ _ => trivial) hbase
        (Quot.mk _ ⟨J.darts (.inl t), _⟩)) = _
    simp only [hta]
    change some (eInner (Quot.mk _ ⟨.inl a, ha⟩)) = _
    rw [hInner]
  · intro t i b ht
    change Option.map eInner
      (loopGlue G i₀ (ringCrossed D.2 pointDisk) (fun _ _ => trivial) hbase
        (Quot.mk _ ⟨J.darts (.inl t), _⟩)) = _
    simp only [ht]
    rfl

end CriticalFK.P491
