import CriticalFK.S10DefsPalm

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem sameWall_refl (W : Wall) : SameWall W W := ⟨rfl, rfl, rfl⟩

theorem sameWall_symm {W V : Wall} (h : SameWall W V) : SameWall V W :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem sameWall_trans {W V X : Wall} (h : SameWall W V) (g : SameWall V X) :
    SameWall W X := ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

theorem sameSystem_refl (S : WallSystem) : SameSystem S S :=
  ⟨fun W hW => ⟨W, hW, sameWall_refl W⟩, fun W hW => ⟨W, hW, sameWall_refl W⟩⟩

theorem sameSystem_symm {S T : WallSystem} (h : SameSystem S T) : SameSystem T S := by
  constructor
  · intro V hV
    obtain ⟨W, hW, hWV⟩ := h.2 V hV
    exact ⟨W, hW, sameWall_symm hWV⟩
  · intro W hW
    obtain ⟨V, hV, hWV⟩ := h.1 W hW
    exact ⟨V, hV, sameWall_symm hWV⟩

theorem sameSystem_trans {S T R : WallSystem} (h : SameSystem S T)
    (g : SameSystem T R) : SameSystem S R := by
  constructor
  · intro W hW
    obtain ⟨V, hV, hWV⟩ := h.1 W hW
    obtain ⟨X, hX, hVX⟩ := g.1 V hV
    exact ⟨X, hX, sameWall_trans hWV hVX⟩
  · intro X hX
    obtain ⟨V, hV, hVX⟩ := g.2 X hX
    obtain ⟨W, hW, hWV⟩ := h.2 V hV
    exact ⟨W, hW, sameWall_trans hWV hVX⟩

theorem sameWall_valid {W V : Wall} (h : SameWall W V) (hW : W.Valid) : V.Valid := by
  refine ⟨h.1 ▸ hW.1, ?_⟩
  have hn : W.left.Nonempty := connectedComponentIn_nonempty_iff.mpr hW.2
  rw [h.2.1] at hn
  exact connectedComponentIn_nonempty_iff.mp hn

theorem sameSystem_local {S T : WallSystem} (h : SameSystem S T) (U : Region) :
    SameLocalWalls U S T := by
  have forward : ∀ {S T : WallSystem}, SameSystem S T →
      ∀ a c left, LocalPortion U S a c left → LocalPortion U T a c left := by
    intro S T h a c left ha
    obtain ⟨ha, hU, W, hW, htrace, hc, hleft⟩ := ha
    obtain ⟨V, hV, hWV⟩ := h.1 W hW
    refine ⟨ha, hU, V, hV, hWV.1 ▸ htrace, hc.trans hWV.2.2, ?_⟩
    simpa only [← hWV.2.1] using hleft
  intro a c left
  exact ⟨forward h a c left, forward (sameSystem_symm h) a c left⟩

def UniqueLoops (T : WallSystem) : Prop :=
  ∀ n m W V, T n = some W → T m = some V → W.loop = V.loop → n = m

theorem sameSystem_consistent {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (h : SameSystem S T)
    {V W : Wall} (hV : Occurs T V) (hW : Occurs T W) (hloop : V.loop = W.loop) :
    SameWall V W := by
  obtain ⟨A, ⟨n, hn⟩, hAV⟩ := h.2 V hV
  obtain ⟨B, ⟨m, hm⟩, hBW⟩ := h.2 W hW
  have hnm := hS.2.1 n m A B hn hm (hAV.1.trans (hloop.trans hBW.1.symm))
  subst m
  have hAB : A = B := Option.some.inj (hn.symm.trans hm)
  subst B
  exact sameWall_trans (sameWall_symm hAV) hBW

/-- Validity is invariant under physical equivalence once multiplicity is fixed. -/
theorem validSystem_of_sameSystem {p : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (h : SameSystem S T) (hT : UniqueLoops T) :
    ValidSystem p T := by
  refine ⟨?_, hT, ?_, ?_⟩
  · intro V hV
    obtain ⟨W, hW, hWV⟩ := h.2 V hV
    obtain ⟨hv, hp, hlo, hhi⟩ := hS.1 W hW
    refine ⟨sameWall_valid hWV hv, ?_, hWV.2.2 ▸ hlo, hWV.2.2 ▸ hhi⟩
    simpa only [WallParity, ← hWV.2.2] using hp
  · intro ε hε
    have hfin := (hS.2.2.1 ε hε).biUnion (fun n _ =>
      (show Set.Subsingleton {m | ∃ W V, S n = some W ∧ T m = some V ∧
        W.loop = V.loop} from by
          intro m hm k hk
          obtain ⟨W, V, hn, hm, hWV⟩ := hm
          obtain ⟨W', V', hn', hk, hWV'⟩ := hk
          have hWW : W = W' := Option.some.inj (hn.symm.trans hn')
          exact hT m k V V' hm hk (hWV.symm.trans (hWW ▸ hWV'))).finite)
    apply hfin.subset
    rintro m ⟨V, hm, hdiam⟩
    obtain ⟨W, ⟨n, hn⟩, hWV⟩ := h.2 V ⟨m, hm⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr
      ⟨⟨W, hn, hWV.1.symm ▸ hdiam⟩, W, V, hn, hm, hWV.1⟩⟩
  · intro V W hV hW hne
    obtain ⟨A, hA, hAV⟩ := h.2 V hV
    obtain ⟨B, hB, hBW⟩ := h.2 W hW
    have hd := hS.2.2.2 A B hA hB (by simpa only [hAV.1, hBW.1] using hne)
    simpa only [hAV.1, hBW.1] using hd

end CriticalFK.P208
